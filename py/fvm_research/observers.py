"""Raw per-level result records and CSV/JSON-lines observers."""

from __future__ import annotations

import csv
import json
from abc import ABC, abstractmethod
from dataclasses import dataclass, field, asdict
from pathlib import Path

from .contract import CONTRACT_ID


@dataclass
class ConvergenceRecord:
    spec_hash: str
    level: int
    h: float
    n_cells: int
    n_dofs: int
    n_moment_dofs: int
    solver_residual: float
    errors: dict = field(default_factory=dict)
    rates: dict = field(default_factory=dict)
    config: dict = field(default_factory=dict)
    extra: dict = field(default_factory=dict)
    contract_id: str = CONTRACT_ID

    def flat(self) -> dict:
        row = {
            "contract_id": self.contract_id,
            "spec_hash": self.spec_hash,
            "level": self.level,
            "h": self.h,
            "n_cells": self.n_cells,
            "n_dofs": self.n_dofs,
            "n_moment_dofs": self.n_moment_dofs,
            "solver_residual": self.solver_residual,
            "errors": json.dumps(self.errors, sort_keys=True),
            "rates": json.dumps(self.rates, sort_keys=True),
            "config": json.dumps(self.config, sort_keys=True),
            "extra": json.dumps(self.extra, sort_keys=True),
        }
        return row


class ResultObserver(ABC):
    @abstractmethod
    def observe(self, record: ConvergenceRecord) -> None:
        raise NotImplementedError


class CsvObserver(ResultObserver):
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._wrote_header = self.path.exists() and self.path.stat().st_size > 0

    def observe(self, record: ConvergenceRecord) -> None:
        row = record.flat()
        exists = self._wrote_header or (self.path.exists() and self.path.stat().st_size > 0)
        with self.path.open("a", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(row.keys()))
            if not exists:
                writer.writeheader()
            writer.writerow(row)
        self._wrote_header = True


class JsonLinesObserver(ResultObserver):
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)

    def observe(self, record: ConvergenceRecord) -> None:
        with self.path.open("a") as f:
            f.write(json.dumps(asdict(record), sort_keys=True) + "\n")
