"""SM-VFVM: a parameter-free symmetric positive definite vertex-centred finite
volume scheme for anisotropic diffusion on polygonal meshes.

Reimplementation of the scheme in:

    Tao Cheng, Jiming Wu, Xiaoping Zhang,
    "A parameter-free symmetric positive definite vertex-centred finite volume
     scheme for anisotropic diffusion on polygonal meshes and its error analysis".

Model problem (Eq. 1)::

    -div( Lambda(x) grad u ) = f   in Omega subset R^2
                            u = gD  on dOmega

Design notes
------------
The code follows the "math-first" design guidance: immutable mathematical
definitions (geometry, gradients, cell matrix) are kept separate from mutable
iteration state, and the core interfaces are "tensor in, tensor out" so the
discretisation is automatic-differentiation friendly.

Design patterns used (deliberately, not for their own sake):

* Composite  -- discrete gradient operators compose into G_{K,sigma}
                (gradients.py), mirroring the mathematical expression tree.
* Strategy   -- linear solvers (solvers.py) and mesh generators / problems
                (meshes.py, problems.py) are swappable.
* Builder    -- SolverConfig (config.py) accumulates bloated run options.
* Template
  Method     -- SPDAssembler.assemble (assembler.py) fixes the loop skeleton
                (per-cell matrix -> scatter -> boundary elimination) and lets
                subclasses override individual steps.
* Observer   -- observers.py hooks logging / field output / convergence tables
                without touching residual evaluation.
* Factory    -- mesh_factory / problem_factory switch backends by name.
"""

from . import tensors, geometry, mesh, gradients, energy, source, assembler
from . import solvers, observers, config, meshes, problems, driver

__version__ = "0.1.0"

__all__ = [
    "tensors",
    "geometry",
    "mesh",
    "gradients",
    "energy",
    "source",
    "assembler",
    "solvers",
    "observers",
    "config",
    "meshes",
    "problems",
    "driver",
]
