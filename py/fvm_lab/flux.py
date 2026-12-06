"""Pluggable face-flux definitions for designing and testing FVM schemes.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

import numpy as np
from .quadrature import edge_rule


class FaceFlux:
    """Base protocol for face fluxes (easy to subclass for new schemes)."""

    name: str = "base"

    def interior_rows(
        self,
        *,
        Lam: np.ndarray,
        smag: float,
        ln: float,
        nK: np.ndarray,
        hK: float,
        hL: float,
        pts: np.ndarray,
        wts: np.ndarray,
        vK_rows: np.ndarray,
        gK_rows: np.ndarray,
        vL_rows: np.ndarray,
        gL_rows: np.ndarray,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return `(coefK, coefL)` for F_{K,sigma} evaluated on cell K.

        `pts` has shape (nq, 2), `wts` has shape (nq,) (sum=1).
        `vK_rows`: (nq, dim), `gK_rows`: (nq, 2, dim), etc.
        """
        raise NotImplementedError

    def boundary_row(
        self,
        *,
        Lam: np.ndarray,
        smag: float,
        ln: float,
        nK: np.ndarray,
        hK: float,
        pts: np.ndarray,
        wts: np.ndarray,
        vK_rows: np.ndarray,
        gK_rows: np.ndarray,
        ub_vals: np.ndarray,
    ) -> tuple[np.ndarray, float]:
        """Return `(coefK, rhs_contrib)` for boundary face on cell K."""
        raise NotImplementedError


class SIPGFlux(FaceFlux):
    """Single-valued SIPG-type flux with configurable edge quadrature and penalty."""

    def __init__(
        self,
        eta0: float = 10.0,
        h_sigma_mode: str = "max",
        edge_quad: int = 1,
    ):
        self.eta0 = float(eta0)
        self.h_sigma_mode = h_sigma_mode
        self.edge_quad = int(edge_quad)
        self.name = f"sipg(eta0={eta0:g},q={edge_quad},{h_sigma_mode})"

    def _h_sigma(self, hK: float, hL: float | None) -> float:
        if hL is None:
            return hK
        return min(hK, hL) if self.h_sigma_mode == "min" else max(hK, hL)

    def quad_points(self, p0: np.ndarray, p1: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        rule = edge_rule(self.edge_quad)
        pts = np.array([(1.0 - t) * p0 + t * p1 for t, _ in rule], dtype=float)
        wts = np.array([w for _, w in rule], dtype=float)
        return pts, wts

    def interior_rows(
        self,
        *,
        Lam,
        smag,
        ln,
        nK,
        hK,
        hL,
        pts,
        wts,
        vK_rows,
        gK_rows,
        vL_rows,
        gL_rows,
    ) -> tuple[np.ndarray, np.ndarray]:
        eta = self.eta0 * smag / self._h_sigma(hK, hL)
        n_Lam = nK @ Lam
        coefK = np.zeros(vK_rows.shape[1], dtype=float)
        coefL = np.zeros(vL_rows.shape[1], dtype=float)
        for q, w in enumerate(wts):
            flux_K = -0.5 * (n_Lam @ gK_rows[q]) + eta * vK_rows[q]
            flux_L = -0.5 * (n_Lam @ gL_rows[q]) - eta * vL_rows[q]
            coefK += ln * w * flux_K
            coefL += ln * w * flux_L
        return coefK, coefL

    def boundary_row(
        self,
        *,
        Lam,
        smag,
        ln,
        nK,
        hK,
        pts,
        wts,
        vK_rows,
        gK_rows,
        ub_vals,
    ) -> tuple[np.ndarray, float]:
        eta = self.eta0 * smag / self._h_sigma(hK, None)
        n_Lam = nK @ Lam
        coefK = np.zeros(vK_rows.shape[1], dtype=float)
        rhs = 0.0
        for q, w in enumerate(wts):
            coefK += ln * w * (-(n_Lam @ gK_rows[q]) + eta * vK_rows[q])
            rhs += ln * w * eta * float(ub_vals[q])
        return coefK, rhs


class OneSidedFlux(FaceFlux):
    """One-sided compact flux from `cim-fvm-design.md` §1.2 (for comparison/testing)."""

    def __init__(self, eta0_bnd: float = 10.0, edge_quad: int = 1):
        self.eta0_bnd = float(eta0_bnd)
        self.edge_quad = int(edge_quad)
        self.name = f"onesided(q={edge_quad})"

    def quad_points(self, p0: np.ndarray, p1: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        rule = edge_rule(self.edge_quad)
        pts = np.array([(1.0 - t) * p0 + t * p1 for t, _ in rule], dtype=float)
        wts = np.array([w for _, w in rule], dtype=float)
        return pts, wts

    def interior_rows(
        self,
        *,
        Lam,
        smag,
        ln,
        nK,
        hK,
        hL,
        pts,
        wts,
        vK_rows,
        gK_rows,
        vL_rows,
        gL_rows,
    ) -> tuple[np.ndarray, np.ndarray]:
        n_Lam = nK @ Lam
        coefK = np.zeros(vK_rows.shape[1], dtype=float)
        coefL = np.zeros(vL_rows.shape[1], dtype=float)
        for q, w in enumerate(wts):
            coefK += ln * w * (-(n_Lam @ gK_rows[q]))
        return coefK, coefL

    def boundary_row(
        self,
        *,
        Lam,
        smag,
        ln,
        nK,
        hK,
        pts,
        wts,
        vK_rows,
        gK_rows,
        ub_vals,
    ) -> tuple[np.ndarray, float]:
        eta = self.eta0_bnd * smag / hK
        n_Lam = nK @ Lam
        coefK = np.zeros(vK_rows.shape[1], dtype=float)
        rhs = 0.0
        for q, w in enumerate(wts):
            coefK += ln * w * (-(n_Lam @ gK_rows[q]) + eta * vK_rows[q])
            rhs += ln * w * eta * float(ub_vals[q])
        return coefK, rhs
