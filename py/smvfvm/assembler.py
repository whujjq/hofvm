"""Global assembly of the SPD system (Section 2.3, Eq. 19; Lemma 3.1).

``SPDAssembler`` uses the *Template Method* pattern: the loop skeleton
(per-cell matrix -> scatter into global sparse system -> source vector ->
Dirichlet elimination) is fixed, while the individual steps are overridable
hooks.  Concrete problems only supply the tensor samples ``lambda_sigma`` per
cell, so the residual evaluation stays untouched by logging / output concerns.
"""

from __future__ import annotations

from abc import ABC, abstractmethod

import numpy as np
import scipy.sparse as sp

from .energy import cell_vertex_matrix
from .mesh import Mesh
from .source import source_vector
from .tensors import DiffusionTensor


class SPDAssembler(ABC):
    """Assembles the symmetric positive definite system  A_int u_int = b_int.

    Subclasses provide :meth:`cell_tensors` -- how to sample  Lambda  at the
    ring-triangle centroids of each cell.
    """

    def __init__(self, mesh: Mesh):
        self.mesh = mesh

    # -- overridable hooks (Template Method steps) ---------------------------
    @abstractmethod
    def cell_tensors(self, cell) -> np.ndarray:
        """Return the (n, 2, 2) tensor samples  Lambda(x_{K,sigma})  for a cell."""
        raise NotImplementedError

    def source(self, f) -> np.ndarray:
        """Right-hand side  Q_nu(f)  (overridable for alternate quadratures)."""
        return source_vector(self.mesh, f)

    # -- fixed template ------------------------------------------------------
    def assemble(self, f, gD=None) -> tuple[sp.csr_matrix, np.ndarray, np.ndarray]:
        """Assemble global (A_int, b_int, interior_index_map).

        ``gD`` is a callable giving the Dirichlet boundary value at a point;
        when provided (non-homogeneous Dirichlet), the boundary contribution is
        lifted into the right-hand side  b_int -= A[interior, dirichlet] @ u_D.

        Returns
        -------
        A_int : csr_matrix
            The SPD principal submatrix on the interior vertices.
        b_int : ndarray
            The (Dirichlet-lifted) source vector on the interior vertices.
        interior : ndarray
            The global indices of the interior vertices (order of A_int's DOFs).
        """
        mesh = self.mesh
        nv = mesh.n_vertices
        rows = []
        cols = []
        vals = []

        for cell in mesh.cells:
            lam = self.cell_tensors(cell)
            B, _ = cell_vertex_matrix(cell, lam)
            vids = cell.vertex_ids
            n = cell.n
            for i in range(n):
                for j in range(n):
                    rows.append(vids[i])
                    cols.append(vids[j])
                    vals.append(B[i, j])

        A = sp.coo_matrix((vals, (rows, cols)), shape=(nv, nv)).tocsr()
        A = 0.5 * (A + A.T)  # exact symmetry

        b = self.source(f)

        interior = np.nonzero(mesh.interior)[0]
        b_int = b[interior]
        if gD is not None:
            dirichlet = np.nonzero(mesh.dirichlet)[0]
            u_D = np.array([gD(mesh.vertices[gv]) for gv in dirichlet])
            b_int = b_int - A[interior][:, dirichlet] @ u_D

        A_int = A[interior][:, interior].tocsr()

        return A_int, b_int, interior

    # -- full solution assembly (Dirichlet lifted into the result) -----------
    def solve_fields(self, gD, f, solver):
        """Assemble + solve, returning the full vertex-value vector."""
        A_int, b_int, interior = self.assemble(f, gD)
        u_int = solver.solve(A_int, b_int)
        u = np.zeros(self.mesh.n_vertices)
        u[interior] = u_int
        for gv in np.nonzero(self.mesh.dirichlet)[0]:
            u[gv] = gD(self.mesh.vertices[gv])
        return u


class ProblemAssembler(SPDAssembler):
    """Concrete assembler: samples the problem's tensor at each cell's ring-triangle
    centroids  x_{K,sigma}  (Eq. 3)."""

    def __init__(self, mesh: Mesh, tensor: DiffusionTensor):
        super().__init__(mesh)
        self.tensor = tensor

    def cell_tensors(self, cell) -> np.ndarray:
        return np.stack([self.tensor.at(cell.ctr[i]) for i in range(cell.n)])
