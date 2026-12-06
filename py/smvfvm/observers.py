"""Output / logging hooks (Observer pattern).

Observers subscribe to the convergence driver and receive (mesh_size, l2_error,
h1_error, ...) records, keeping logging, CSV output and field dumps out of the
residual evaluation path.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import Dict, List

import numpy as np


class ConvergenceObserver(ABC):
    """Receives one record per mesh level of a convergence study."""

    @abstractmethod
    def on_level(self, level: int, record: Dict[str, float]) -> None:
        raise NotImplementedError


class ConsoleObserver(ConvergenceObserver):
    """Prints a per-level table row."""

    def __init__(self):
        self.rows: List[Dict[str, float]] = []

    def on_level(self, level, record):
        self.rows.append(record)
        h = record["h"]
        l2 = record["l2"]
        h1 = record["h1"]
        print(f"  h = {h:.4e}   ||e||_0,h = {l2:12.6e}   |e|_1,h = {h1:12.6e}")


class CsvObserver(ConvergenceObserver):
    """Appends rows to a CSV file."""

    def __init__(self, path: str):
        import csv

        self.path = path
        self._csv = csv
        self._first = True

    def on_level(self, level, record):
        mode = "w" if self._first else "a"
        with open(self.path, mode, newline="") as fh:
            w = self._csv.DictWriter(fh, fieldnames=list(record.keys()))
            if self._first:
                w.writeheader()
                self._first = False
            w.writerow(record)


class ConvergenceTableObserver(ConvergenceObserver):
    """Accumulates records for a final convergence-rate summary."""

    def __init__(self):
        self.records: List[Dict[str, float]] = []

    def on_level(self, level, record):
        self.records.append(record)

    def rates(self, field: str) -> List[float]:
        """Estimated order of convergence between successive levels."""
        rates = []
        hs = [r["h"] for r in self.records]
        vals = [r[field] for r in self.records]
        for k in range(1, len(vals)):
            if vals[k - 1] <= 0 or vals[k] <= 0:
                rates.append(float("nan"))
                continue
            rates.append(np.log(vals[k] / vals[k - 1]) / np.log(hs[k] / hs[k - 1]))
        return rates


class Subject:
    """Minimal observable that fans a record out to all subscribers."""

    def __init__(self, observers: List[ConvergenceObserver] = None):
        self.observers = list(observers) if observers else []

    def attach(self, obs: ConvergenceObserver) -> None:
        self.observers.append(obs)

    def notify(self, level: int, record: Dict[str, float]) -> None:
        for obs in self.observers:
            obs.on_level(level, record)
