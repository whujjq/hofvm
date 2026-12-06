"""Source-term quadrature (Eq. 20).

The right-hand side  Q_nu(f)  integrates  f  over the dual cell  D*_nu  with a
one-point (centroid) rule on the two triangles obtained by splitting
``D*_nu cap K`` along the median ``[x_nu, x_K]``::

    Q_{K,nu}(f) = (S_leaving / 2) f(c+) + (S_arriving / 2) f(c-)

where  c+-  are the centroids of those two half-dual triangles.
"""

from __future__ import annotations

import numpy as np

from .mesh import Mesh


def source_vector(mesh: Mesh, f) -> np.ndarray:
    """Assemble the global source vector  b_nu = Q_nu(f)  for all vertices.

    ``f`` is a callable  f(x) -> scalar  (the manufactured source term).
    """
    b = np.zeros(mesh.n_vertices)
    for cell in mesh.cells:
        n = cell.n
        xK = cell.barycenter
        for local in range(n):
            gv = cell.vertex_ids[local]
            x_i = cell.verts[local]

            # edge leaving x_i : local ; edge arriving : local-1
            leaving = local
            arriving = (local - 1) % n

            c_plus = (x_i + cell.mid[leaving] + xK) / 3.0
            c_minus = (x_i + xK + cell.mid[arriving]) / 3.0

            contrib = (
                0.5 * cell.S[leaving] * f(c_plus)
                + 0.5 * cell.S[arriving] * f(c_minus)
            )
            b[gv] += contrib
    return b
