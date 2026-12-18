/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicIncidenceDepth2
import HOFVM.PFRTTri.ReferenceWeakDirichletLoad

/-!
# Global boundary partition interface on the dyadic patches

The reference dyadic patch exposes two face incidence models:

* first level: faces `(a, e) : Fin 4 × Fin 3`, boundary given by
  `dyadicBoundary` (the six fixed faces of the face mate);
* depth two: faces `(c, e) : (Fin 2 → Fin 4) × Fin 3`, boundary given by
  `depth2Boundary` (the twelve fixed faces of the second-level mate).

This file puts a single explicit boundary-type interface on top of both
incidence models.  A boundary partition assigns to each reference edge a
`BoundaryCondition` (`dirichletWeak` or `neumannEssential`); a face is then
classified as `interior`, `dirichletWeak`, or `neumannEssential` according to
whether it lies in the incidence boundary and which edge condition it carries.
The four spec boundary partitions are represented through edge partitions:

* `allDirichletPartition` — Dirichlet everywhere;
* `allNeumannPartition` — Neumann everywhere;
* `specMixedPartition` — the spec-aligned mixed split of
  `ReferenceMixedSpecWeakDirichlet`, weak Dirichlet on edge `0` and essential
  Neumann on edges `1, 2`.

We prove the basic partition properties (boundary/interior disjoint, exhaustive
cover, Dirichlet/Neumann split of the boundary, and the six fixed first-level
faces / twelve fixed depth-two faces), and provide optional per-face
weak-Dirichlet load selectors and essential-Neumann face-moment embeddings.
No global KKT assembly is attempted here.
-/

namespace HOFVM.PFRTTri

open scoped BigOperators

/-! ## Boundary conditions and edge partitions -/

/-- A boundary condition carried by a boundary edge: weak Dirichlet or
essential Neumann. -/
inductive BoundaryCondition where
  | dirichletWeak
  | neumannEssential
  deriving DecidableEq, Repr

/-- Three-way classification of a dyadic face: interior, weak-Dirichlet
boundary face, or essential-Neumann boundary face. -/
inductive FaceCategory where
  | interior
  | dirichletWeak
  | neumannEssential
  deriving DecidableEq, Repr

/-- Coercion of a boundary condition to the corresponding face category. -/
def BoundaryCondition.toFaceCategory : BoundaryCondition → FaceCategory
  | .dirichletWeak => .dirichletWeak
  | .neumannEssential => .neumannEssential

/-- An edge boundary partition assigns a boundary condition to each of the
three reference edges. -/
abbrev EdgeBoundaryPartition := Fin 3 → BoundaryCondition

/-- The spec partition `dirichlet`: weak Dirichlet on every edge. -/
def allDirichletPartition : EdgeBoundaryPartition :=
  fun _ => .dirichletWeak

/-- The spec partition `neumann`: essential Neumann on every edge. -/
def allNeumannPartition : EdgeBoundaryPartition :=
  fun _ => .neumannEssential

/-- The spec-aligned mixed partition used in `ReferenceMixedSpecWeakDirichlet`:
edge `0` is weak Dirichlet, edges `1` and `2` are essential Neumann. -/
def specMixedPartition : EdgeBoundaryPartition :=
  fun e => if e = 0 then .dirichletWeak else .neumannEssential

@[simp] lemma allDirichletPartition_apply (e : Fin 3) :
    allDirichletPartition e = .dirichletWeak := rfl

@[simp] lemma allNeumannPartition_apply (e : Fin 3) :
    allNeumannPartition e = .neumannEssential := rfl

@[simp] lemma specMixedPartition_zero :
    specMixedPartition 0 = .dirichletWeak := by
  simp [specMixedPartition]

@[simp] lemma specMixedPartition_one :
    specMixedPartition 1 = .neumannEssential := by
  simp [specMixedPartition]

@[simp] lemma specMixedPartition_two :
    specMixedPartition 2 = .neumannEssential := by
  simp [specMixedPartition]

/-! ## First-level face classification -/

/-- First-level faces: child index `Fin 4` and local edge index `Fin 3`. -/
abbrev FirstLevelFace := Fin 4 × Fin 3

/-- Depth-two faces: parent/subchild word `Fin 2 → Fin 4` and edge index. -/
abbrev Depth2Face := (Fin 2 → Fin 4) × Fin 3

/-- The boundary type of a first-level face.  A face is classified by its
reference-edge condition iff it belongs to the incidence boundary
`dyadicBoundary`; all other faces are interior. -/
noncomputable def faceCategory (tag : EdgeBoundaryPartition) (x : FirstLevelFace) : FaceCategory :=
  if x ∈ dyadicBoundary then (tag x.2).toFaceCategory else .interior

@[simp] lemma faceCategory_eq_interior_iff (tag : EdgeBoundaryPartition)
    (x : FirstLevelFace) :
    faceCategory tag x = .interior ↔ x ∉ dyadicBoundary := by
  by_cases hx : x ∈ dyadicBoundary
  · cases h : tag x.2 <;>
      simp [faceCategory, hx, h, BoundaryCondition.toFaceCategory]
  · simp [faceCategory, hx]

@[simp] lemma faceCategory_eq_dirichletWeak_iff (tag : EdgeBoundaryPartition)
    (x : FirstLevelFace) :
    faceCategory tag x = .dirichletWeak ↔
      x ∈ dyadicBoundary ∧ tag x.2 = .dirichletWeak := by
  by_cases hx : x ∈ dyadicBoundary
  · cases h : tag x.2 <;>
      simp [faceCategory, hx, h, BoundaryCondition.toFaceCategory]
  · simp [faceCategory, hx]

@[simp] lemma faceCategory_eq_neumannEssential_iff (tag : EdgeBoundaryPartition)
    (x : FirstLevelFace) :
    faceCategory tag x = .neumannEssential ↔
      x ∈ dyadicBoundary ∧ tag x.2 = .neumannEssential := by
  by_cases hx : x ∈ dyadicBoundary
  · cases h : tag x.2 <;>
      simp [faceCategory, hx, h, BoundaryCondition.toFaceCategory]
  · simp [faceCategory, hx]

/-- First-level interior faces: all faces outside the incidence boundary. -/
noncomputable def interiorFaces : Finset FirstLevelFace :=
  Finset.univ \ dyadicBoundary

/-- First-level weak-Dirichlet boundary faces. -/
noncomputable def dirichletFaces (tag : EdgeBoundaryPartition) : Finset FirstLevelFace :=
  Finset.univ.filter (fun x => faceCategory tag x = .dirichletWeak)

/-- First-level essential-Neumann boundary faces. -/
noncomputable def neumannFaces (tag : EdgeBoundaryPartition) : Finset FirstLevelFace :=
  Finset.univ.filter (fun x => faceCategory tag x = .neumannEssential)

@[simp] lemma mem_interiorFaces_iff (x : FirstLevelFace) :
    x ∈ interiorFaces ↔ x ∉ dyadicBoundary := by
  simp [interiorFaces]

@[simp] lemma mem_dirichletFaces_iff (tag : EdgeBoundaryPartition) (x : FirstLevelFace) :
    x ∈ dirichletFaces tag ↔
      x ∈ dyadicBoundary ∧ tag x.2 = .dirichletWeak := by
  simp [dirichletFaces]

@[simp] lemma mem_neumannFaces_iff (tag : EdgeBoundaryPartition) (x : FirstLevelFace) :
    x ∈ neumannFaces tag ↔
      x ∈ dyadicBoundary ∧ tag x.2 = .neumannEssential := by
  simp [neumannFaces]

/-- Interior and boundary faces are disjoint. -/
theorem interiorFaces_disjoint_boundary :
    interiorFaces ∩ dyadicBoundary = ∅ := by
  ext x
  simp

/-- Interior and boundary faces cover all first-level faces. -/
theorem interiorFaces_union_boundary :
    interiorFaces ∪ dyadicBoundary = Finset.univ := by
  ext x
  by_cases hx : x ∈ dyadicBoundary <;> simp [hx]

/-- The boundary faces split into weak-Dirichlet and essential-Neumann faces. -/
theorem dirichletFaces_union_neumannFaces (tag : EdgeBoundaryPartition) :
    dirichletFaces tag ∪ neumannFaces tag = dyadicBoundary := by
  ext x
  by_cases hx : x ∈ dyadicBoundary
  · cases h : tag x.2 <;>
      simp [hx, h]
  · simp [hx]

/-- Weak-Dirichlet and essential-Neumann boundary faces are disjoint. -/
theorem dirichletFaces_inter_neumannFaces (tag : EdgeBoundaryPartition) :
    dirichletFaces tag ∩ neumannFaces tag = ∅ := by
  ext x
  by_cases hx : x ∈ dyadicBoundary
  · cases h : tag x.2 <;>
      simp [hx, h]
  · simp [hx]

/-- Interior faces are disjoint from weak-Dirichlet faces. -/
theorem interiorFaces_inter_dirichletFaces (tag : EdgeBoundaryPartition) :
    interiorFaces ∩ dirichletFaces tag = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  intro hx
  have h1 : x ∉ dyadicBoundary :=
    (mem_interiorFaces_iff x).mp hx.1
  have h2 : x ∈ dyadicBoundary ∧ tag x.2 = .dirichletWeak :=
    (mem_dirichletFaces_iff tag x).mp hx.2
  exact h1 h2.1

/-- Interior faces are disjoint from essential-Neumann faces. -/
theorem interiorFaces_inter_neumannFaces (tag : EdgeBoundaryPartition) :
    interiorFaces ∩ neumannFaces tag = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  intro hx
  have h1 : x ∉ dyadicBoundary :=
    (mem_interiorFaces_iff x).mp hx.1
  have h2 : x ∈ dyadicBoundary ∧ tag x.2 = .neumannEssential :=
    (mem_neumannFaces_iff tag x).mp hx.2
  exact h1 h2.1

/-- The three face categories form an exhaustive partition of all first-level
faces. -/
theorem interiorFaces_union_dirichletFaces_union_neumannFaces
    (tag : EdgeBoundaryPartition) :
    interiorFaces ∪ dirichletFaces tag ∪ neumannFaces tag = Finset.univ := by
  calc
    interiorFaces ∪ dirichletFaces tag ∪ neumannFaces tag
        = interiorFaces ∪ (dirichletFaces tag ∪ neumannFaces tag) := by
          rw [Finset.union_assoc]
    _ = interiorFaces ∪ dyadicBoundary := by
          rw [dirichletFaces_union_neumannFaces]
    _ = Finset.univ := interiorFaces_union_boundary

/-- The first-level boundary is exactly the six fixed faces of `faceMate`. -/
theorem firstLevelBoundary_eq_sixFixed :
    dyadicBoundary = {((0 : Fin 4), (0 : Fin 3)), (0, 2), (1, 0), (1, 1),
      (2, 1), (2, 2)} :=
  dyadicBoundary_eq

/-- The first-level boundary carries six faces. -/
theorem dyadicBoundary_card : dyadicBoundary.card = 6 := by
  rw [dyadicBoundary_eq]
  decide

/-- Exactly six of the twelve first-level faces are interior. -/
theorem interiorFaces_card : interiorFaces.card = 6 := by
  change (Finset.univ \ dyadicBoundary).card = 6
  rw [Finset.card_sdiff, Finset.card_univ]
  simp [dyadicBoundary_card, Fintype.card_prod, Fintype.card_fin]

/-! ## Depth-two face classification -/

/-- The boundary type of a depth-two face. -/
noncomputable def depth2FaceCategory (tag : EdgeBoundaryPartition) (x : Depth2Face) :
    FaceCategory :=
  if x ∈ depth2Boundary then (tag x.2).toFaceCategory else .interior

@[simp] lemma depth2FaceCategory_eq_interior_iff (tag : EdgeBoundaryPartition)
    (x : Depth2Face) :
    depth2FaceCategory tag x = .interior ↔ x ∉ depth2Boundary := by
  by_cases hx : x ∈ depth2Boundary
  · cases h : tag x.2 <;>
      simp [depth2FaceCategory, hx, h, BoundaryCondition.toFaceCategory]
  · simp [depth2FaceCategory, hx]

@[simp] lemma depth2FaceCategory_eq_dirichletWeak_iff (tag : EdgeBoundaryPartition)
    (x : Depth2Face) :
    depth2FaceCategory tag x = .dirichletWeak ↔
      x ∈ depth2Boundary ∧ tag x.2 = .dirichletWeak := by
  by_cases hx : x ∈ depth2Boundary
  · cases h : tag x.2 <;>
      simp [depth2FaceCategory, hx, h, BoundaryCondition.toFaceCategory]
  · simp [depth2FaceCategory, hx]

@[simp] lemma depth2FaceCategory_eq_neumannEssential_iff (tag : EdgeBoundaryPartition)
    (x : Depth2Face) :
    depth2FaceCategory tag x = .neumannEssential ↔
      x ∈ depth2Boundary ∧ tag x.2 = .neumannEssential := by
  by_cases hx : x ∈ depth2Boundary
  · cases h : tag x.2 <;>
      simp [depth2FaceCategory, hx, h, BoundaryCondition.toFaceCategory]
  · simp [depth2FaceCategory, hx]

/-- Depth-two interior faces. -/
noncomputable def depth2InteriorFaces : Finset Depth2Face :=
  Finset.univ \ depth2Boundary

/-- Depth-two weak-Dirichlet boundary faces. -/
noncomputable def depth2DirichletFaces (tag : EdgeBoundaryPartition) : Finset Depth2Face :=
  Finset.univ.filter (fun x => depth2FaceCategory tag x = .dirichletWeak)

/-- Depth-two essential-Neumann boundary faces. -/
noncomputable def depth2NeumannFaces (tag : EdgeBoundaryPartition) : Finset Depth2Face :=
  Finset.univ.filter (fun x => depth2FaceCategory tag x = .neumannEssential)

@[simp] lemma mem_depth2InteriorFaces_iff (x : Depth2Face) :
    x ∈ depth2InteriorFaces ↔ x ∉ depth2Boundary := by
  simp [depth2InteriorFaces]

@[simp] lemma mem_depth2DirichletFaces_iff (tag : EdgeBoundaryPartition) (x : Depth2Face) :
    x ∈ depth2DirichletFaces tag ↔
      x ∈ depth2Boundary ∧ tag x.2 = .dirichletWeak := by
  simp [depth2DirichletFaces]

@[simp] lemma mem_depth2NeumannFaces_iff (tag : EdgeBoundaryPartition) (x : Depth2Face) :
    x ∈ depth2NeumannFaces tag ↔
      x ∈ depth2Boundary ∧ tag x.2 = .neumannEssential := by
  simp [depth2NeumannFaces]

/-- Depth-two interior and boundary faces are disjoint. -/
theorem depth2InteriorFaces_disjoint_boundary :
    depth2InteriorFaces ∩ depth2Boundary = ∅ := by
  ext x
  simp

/-- Depth-two interior and boundary faces cover all depth-two faces. -/
theorem depth2InteriorFaces_union_boundary :
    depth2InteriorFaces ∪ depth2Boundary = Finset.univ := by
  ext x
  by_cases hx : x ∈ depth2Boundary <;> simp [hx]

/-- The depth-two boundary splits into weak-Dirichlet and essential-Neumann
faces. -/
theorem depth2DirichletFaces_union_neumannFaces (tag : EdgeBoundaryPartition) :
    depth2DirichletFaces tag ∪ depth2NeumannFaces tag = depth2Boundary := by
  ext x
  by_cases hx : x ∈ depth2Boundary
  · cases h : tag x.2 <;>
      simp [hx, h]
  · simp [hx]

/-- Depth-two weak-Dirichlet and essential-Neumann faces are disjoint. -/
theorem depth2DirichletFaces_inter_neumannFaces (tag : EdgeBoundaryPartition) :
    depth2DirichletFaces tag ∩ depth2NeumannFaces tag = ∅ := by
  ext x
  by_cases hx : x ∈ depth2Boundary
  · cases h : tag x.2 <;>
      simp [hx, h]
  · simp [hx]

/-- Interior depth-two faces are disjoint from weak-Dirichlet faces. -/
theorem depth2InteriorFaces_inter_dirichletFaces (tag : EdgeBoundaryPartition) :
    depth2InteriorFaces ∩ depth2DirichletFaces tag = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  intro hx
  have h1 : x ∉ depth2Boundary :=
    (mem_depth2InteriorFaces_iff x).mp hx.1
  have h2 : x ∈ depth2Boundary ∧ tag x.2 = .dirichletWeak :=
    (mem_depth2DirichletFaces_iff tag x).mp hx.2
  exact h1 h2.1

/-- Interior depth-two faces are disjoint from essential-Neumann faces. -/
theorem depth2InteriorFaces_inter_neumannFaces (tag : EdgeBoundaryPartition) :
    depth2InteriorFaces ∩ depth2NeumannFaces tag = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  intro hx
  have h1 : x ∉ depth2Boundary :=
    (mem_depth2InteriorFaces_iff x).mp hx.1
  have h2 : x ∈ depth2Boundary ∧ tag x.2 = .neumannEssential :=
    (mem_depth2NeumannFaces_iff tag x).mp hx.2
  exact h1 h2.1

/-- The three face categories form an exhaustive partition of all depth-two
faces. -/
theorem depth2InteriorFaces_union_dirichletFaces_union_neumannFaces
    (tag : EdgeBoundaryPartition) :
    depth2InteriorFaces ∪ depth2DirichletFaces tag ∪ depth2NeumannFaces tag
      = Finset.univ := by
  calc
    depth2InteriorFaces ∪ depth2DirichletFaces tag ∪ depth2NeumannFaces tag
        = depth2InteriorFaces ∪
            (depth2DirichletFaces tag ∪ depth2NeumannFaces tag) := by
          rw [Finset.union_assoc]
    _ = depth2InteriorFaces ∪ depth2Boundary := by
          rw [depth2DirichletFaces_union_neumannFaces]
    _ = Finset.univ := depth2InteriorFaces_union_boundary

/-- Depth-two boundary characterization: a depth-two face is a boundary face
iff both its parent face and its subchild face are first-level boundary
faces at the same local edge. -/
theorem depth2Boundary_eq_filter_components :
    depth2Boundary =
      Finset.univ.filter (fun x : Depth2Face =>
        (x.1 0, x.2) ∈ dyadicBoundary ∧ (x.1 1, x.2) ∈ dyadicBoundary) := by
  ext x
  rw [Finset.mem_filter, mem_depth2Boundary_iff_components]
  simp

/-- Depth-two boundary characterization in terms of the two boundary halves
along each reference edge. -/
theorem depth2Boundary_eq_filter_boundaryChildren :
    depth2Boundary =
      Finset.univ.filter (fun x : Depth2Face =>
        (x.1 0 = depth2EdgeFirstBoundary x.2 ∨
            x.1 0 = depth2EdgeSecondBoundary x.2) ∧
          (x.1 1 = depth2EdgeFirstBoundary x.2 ∨
            x.1 1 = depth2EdgeSecondBoundary x.2)) := by
  ext x
  rw [Finset.mem_filter, mem_depth2Boundary_iff_boundaryChildren]
  simp

/-- The depth-two boundary is exactly the twelve faces whose parent and
subchild both select one of the two boundary halves of the edge: four faces
for each of the three reference edges. -/
theorem depth2Boundary_eq_twelveFixed :
    depth2Boundary =
      {(depth2Cell 0 0, (0 : Fin 3)), (depth2Cell 0 1, 0),
        (depth2Cell 1 0, 0), (depth2Cell 1 1, 0),
        (depth2Cell 1 1, (1 : Fin 3)), (depth2Cell 1 2, 1),
        (depth2Cell 2 1, 1), (depth2Cell 2 2, 1),
        (depth2Cell 0 0, (2 : Fin 3)), (depth2Cell 0 2, 2),
        (depth2Cell 2 0, 2), (depth2Cell 2 2, 2)} := by
  ext x
  rw [mem_depth2Boundary_iff_boundaryChildren]
  rcases x with ⟨c, e⟩
  generalize hp : c 0 = p
  generalize hq : c 1 = q
  have hc : c = depth2Cell p q := by
    funext i
    fin_cases i <;> simp [depth2Cell, hp, hq]
  rw [hc]
  fin_cases e <;> fin_cases p <;> fin_cases q <;>
    simp [depth2Cell, depth2Cell_injective_pair, depth2EdgeFirstBoundary,
      depth2EdgeSecondBoundary]

/-- The depth-two boundary carries twelve faces. -/
theorem depth2Boundary_card : depth2Boundary.card = 12 := by
  rw [depth2Boundary_eq_twelveFixed]
  decide

/-- Exactly thirty-six of the forty-eight depth-two faces are interior. -/
theorem depth2InteriorFaces_card : depth2InteriorFaces.card = 36 := by
  change (Finset.univ \ depth2Boundary).card = 36
  rw [Finset.card_sdiff, Finset.card_univ]
  simp [depth2Boundary_card, Fintype.card_prod, Fintype.card_fin]

/-! ## Optional per-face boundary data selectors -/

/-- Embed the two face moments on reference edge `e` in the RT1 face-moment
rows `2e, 2e+1` of the eight reference moment rows. -/
def edgeMomentEmbeddingRT1 (e : Fin 3) (g : Fin 2 → ℝ) : Fin 8 → ℝ :=
  fun i =>
    if h : 2 * (e : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < 2 * (e : ℕ) + 2 then
      g ⟨(i : ℕ) - 2 * (e : ℕ), by omega⟩
    else 0

/-- Embed the three face moments on reference edge `e` in the RT2 face-moment
rows `3e, 3e+1, 3e+2` of the fifteen reference moment rows. -/
def edgeMomentEmbeddingRT2 (e : Fin 3) (g : Fin 3 → ℝ) : Fin 15 → ℝ :=
  fun i =>
    if h : 3 * (e : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < 3 * (e : ℕ) + 3 then
      g ⟨(i : ℕ) - 3 * (e : ℕ), by omega⟩
    else 0

/-- The essential-Neumann data vector of a classified first-level face: the
edge-moment embedding on essential-Neumann faces and zero elsewhere. -/
noncomputable def faceNeumannDataRT1 (tag : EdgeBoundaryPartition)
    (data : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace) : Fin 8 → ℝ :=
  if faceCategory tag x = .neumannEssential then
    edgeMomentEmbeddingRT1 x.2 (data x.2)
  else 0

/-- The essential-Neumann data vector of a classified depth-two face. -/
noncomputable def depth2FaceNeumannDataRT2 (tag : EdgeBoundaryPartition)
    (data : Fin 3 → Fin 3 → ℝ) (x : Depth2Face) : Fin 15 → ℝ :=
  if depth2FaceCategory tag x = .neumannEssential then
    edgeMomentEmbeddingRT2 x.2 (data x.2)
  else 0

/-- The weak-Dirichlet load selector on a classified first-level face. -/
noncomputable def faceWeakDirichletLoadRT1 (tag : EdgeBoundaryPartition)
    (g : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace) : Fin 8 → ℝ :=
  if faceCategory tag x = .dirichletWeak then
    weakDirichletLoadRT1 x.2 (g x.2)
  else 0

/-- The weak-Dirichlet load selector on a classified depth-two face. -/
noncomputable def depth2FaceWeakDirichletLoadRT1 (tag : EdgeBoundaryPartition)
    (g : Fin 3 → Fin 2 → ℝ) (x : Depth2Face) : Fin 8 → ℝ :=
  if depth2FaceCategory tag x = .dirichletWeak then
    weakDirichletLoadRT1 x.2 (g x.2)
  else 0

/-- The weak-Dirichlet load selector on a classified first-level face, for
RT2 data. -/
noncomputable def faceWeakDirichletLoadRT2 (tag : EdgeBoundaryPartition)
    (g : Fin 3 → Fin 3 → ℝ) (x : FirstLevelFace) : Fin 15 → ℝ :=
  if faceCategory tag x = .dirichletWeak then
    weakDirichletLoadRT2 x.2 (g x.2)
  else 0

/-- The weak-Dirichlet load selector on a classified depth-two face, for RT2
data. -/
noncomputable def depth2FaceWeakDirichletLoadRT2 (tag : EdgeBoundaryPartition)
    (g : Fin 3 → Fin 3 → ℝ) (x : Depth2Face) : Fin 15 → ℝ :=
  if depth2FaceCategory tag x = .dirichletWeak then
    weakDirichletLoadRT2 x.2 (g x.2)
  else 0

@[simp] lemma faceNeumannDataRT1_of_not_neumann (tag : EdgeBoundaryPartition)
    (data : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace)
    (hx : faceCategory tag x ≠ .neumannEssential) :
    faceNeumannDataRT1 tag data x = 0 := by
  simp [faceNeumannDataRT1, hx]

@[simp] lemma depth2FaceNeumannDataRT2_of_not_neumann (tag : EdgeBoundaryPartition)
    (data : Fin 3 → Fin 3 → ℝ) (x : Depth2Face)
    (hx : depth2FaceCategory tag x ≠ .neumannEssential) :
    depth2FaceNeumannDataRT2 tag data x = 0 := by
  simp [depth2FaceNeumannDataRT2, hx]

@[simp] lemma faceWeakDirichletLoadRT1_of_not_dirichlet (tag : EdgeBoundaryPartition)
    (g : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace)
    (hx : faceCategory tag x ≠ .dirichletWeak) :
    faceWeakDirichletLoadRT1 tag g x = 0 := by
  simp [faceWeakDirichletLoadRT1, hx]

@[simp] lemma depth2FaceWeakDirichletLoadRT1_of_not_dirichlet
    (tag : EdgeBoundaryPartition) (g : Fin 3 → Fin 2 → ℝ) (x : Depth2Face)
    (hx : depth2FaceCategory tag x ≠ .dirichletWeak) :
    depth2FaceWeakDirichletLoadRT1 tag g x = 0 := by
  simp [depth2FaceWeakDirichletLoadRT1, hx]

@[simp] lemma faceWeakDirichletLoadRT2_of_not_dirichlet (tag : EdgeBoundaryPartition)
    (g : Fin 3 → Fin 3 → ℝ) (x : FirstLevelFace)
    (hx : faceCategory tag x ≠ .dirichletWeak) :
    faceWeakDirichletLoadRT2 tag g x = 0 := by
  simp [faceWeakDirichletLoadRT2, hx]

@[simp] lemma depth2FaceWeakDirichletLoadRT2_of_not_dirichlet
    (tag : EdgeBoundaryPartition) (g : Fin 3 → Fin 3 → ℝ) (x : Depth2Face)
    (hx : depth2FaceCategory tag x ≠ .dirichletWeak) :
    depth2FaceWeakDirichletLoadRT2 tag g x = 0 := by
  simp [depth2FaceWeakDirichletLoadRT2, hx]

end HOFVM.PFRTTri

-- Standard axioms only.
#print axioms HOFVM.PFRTTri.faceCategory_eq_interior_iff
#print axioms HOFVM.PFRTTri.faceCategory_eq_dirichletWeak_iff
#print axioms HOFVM.PFRTTri.faceCategory_eq_neumannEssential_iff
#print axioms HOFVM.PFRTTri.interiorFaces_disjoint_boundary
#print axioms HOFVM.PFRTTri.interiorFaces_union_boundary
#print axioms HOFVM.PFRTTri.dirichletFaces_union_neumannFaces
#print axioms HOFVM.PFRTTri.dirichletFaces_inter_neumannFaces
#print axioms HOFVM.PFRTTri.interiorFaces_union_dirichletFaces_union_neumannFaces
#print axioms HOFVM.PFRTTri.firstLevelBoundary_eq_sixFixed
#print axioms HOFVM.PFRTTri.dyadicBoundary_card
#print axioms HOFVM.PFRTTri.interiorFaces_card
#print axioms HOFVM.PFRTTri.depth2FaceCategory_eq_interior_iff
#print axioms HOFVM.PFRTTri.depth2Boundary_eq_filter_components
#print axioms HOFVM.PFRTTri.depth2Boundary_eq_filter_boundaryChildren
#print axioms HOFVM.PFRTTri.depth2Boundary_eq_twelveFixed
#print axioms HOFVM.PFRTTri.depth2Boundary_card
#print axioms HOFVM.PFRTTri.depth2InteriorFaces_card
#print axioms HOFVM.PFRTTri.depth2InteriorFaces_union_dirichletFaces_union_neumannFaces
#print axioms HOFVM.PFRTTri.faceWeakDirichletLoadRT1_of_not_dirichlet
#print axioms HOFVM.PFRTTri.depth2FaceCategory_eq_dirichletWeak_iff
#print axioms HOFVM.PFRTTri.depth2FaceCategory_eq_neumannEssential_iff
#print axioms HOFVM.PFRTTri.depth2InteriorFaces_disjoint_boundary
#print axioms HOFVM.PFRTTri.depth2InteriorFaces_union_boundary
#print axioms HOFVM.PFRTTri.depth2DirichletFaces_union_neumannFaces
#print axioms HOFVM.PFRTTri.depth2DirichletFaces_inter_neumannFaces
#print axioms HOFVM.PFRTTri.depth2InteriorFaces_inter_dirichletFaces
#print axioms HOFVM.PFRTTri.depth2InteriorFaces_inter_neumannFaces
#print axioms HOFVM.PFRTTri.faceNeumannDataRT1_of_not_neumann
#print axioms HOFVM.PFRTTri.depth2FaceNeumannDataRT2_of_not_neumann
#print axioms HOFVM.PFRTTri.faceWeakDirichletLoadRT2_of_not_dirichlet
#print axioms HOFVM.PFRTTri.depth2FaceWeakDirichletLoadRT2_of_not_dirichlet
