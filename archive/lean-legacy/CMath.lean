/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Planar
import CMath.Geometry.Polygon
import CMath.Geometry.PolygonN
import CMath.Geometry.PolygonCell
import CMath.Scheme.Gradients
import CMath.Mesh.ShapeRegular
import CMath.Scheme.CellMatrix
import CMath.Scheme.Kernel
import CMath.Scheme.Positive
import CMath.Mesh.Coercivity
import CMath.Mesh.EigenBound
import CMath.Stability.Lemma34
import CMath.Stability.DiscreteCoercivity
import CMath.Stability.Coercivity
import CMath.FiniteVolume.CellGeometry
import CMath.Consistency.ErrorEstimate
import CMath.Consistency.L2Duality
import CMath.Consistency.L2DualityFixed
import CMath.Consistency.BrambleHilbert
import CMath.Approximation.Polynomial
import CMath.Approximation.Interpolation
import CMath.Approximation.BrambleHilbert
import CMath.Approximation.DiscretePoincare
import CMath.Analysis.Sobolev.H1
import CMath.Analysis.Sobolev.H2
import CMath.Mesh.MeshFamily
import CMath.Approximation.PolynomialGeneral
import CMath.Approximation.BHGeneral
import CMath.Analysis.Bridge
import CMath.Superconvergence.SuperFinal
import CMath.Superconvergence.Residual
import CMath.Superconvergence.HUH2
import CMath.Superconvergence.SuperComplete
import CMath.Superconvergence.PairwiseCancel
import CMath.Superconvergence.GKDefect
import CMath.Superconvergence.SimplifiedSuper
import CMath.Superconvergence.SuperOrder
import CMath.Superconvergence.RBHSpecialized
import CMath.Global.Assembly
