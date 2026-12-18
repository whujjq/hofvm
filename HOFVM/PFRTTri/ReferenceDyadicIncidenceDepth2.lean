/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicIncidence

/-!
# Depth-two dyadic face incidence on the reference triangle

A depth-two cell is indexed by a word `c : Fin 2 → Fin 4`, where `p = c 0`
is the parent child of the reference triangle and `q = c 1` is the subchild
inside that parent cell.  Its cell map is
`dyadicChildMap p ∘ dyadicChildMap q`.

The existing `dyadicMap 2` composes the two entries in the opposite order:
`dyadicMap 2 ![q, p] = dyadicChildMap p ∘ dyadicChildMap q`.

The depth-two face mate pairs subfaces that are interior to their parent
using the first-level `faceMate`, and pairs the remaining subfaces across
interior first-level parent faces.  The only fixed faces are those whose
parent face and subchild face are both first-level boundary faces.
-/

namespace HOFVM.PFRTTri

open scoped BigOperators

/-- The depth-two cell with parent child `p` and subchild `q`. -/
def depth2Cell (p q : Fin 4) : Fin 2 → Fin 4 :=
  fun i => if i = 0 then p else q

@[simp] lemma depth2Cell_zero (p q : Fin 4) : depth2Cell p q 0 = p := by
  simp [depth2Cell]

@[simp] lemma depth2Cell_one (p q : Fin 4) : depth2Cell p q 1 = q := by
  simp [depth2Cell]

lemma depth2Cell_eta (c : Fin 2 → Fin 4) : depth2Cell (c 0) (c 1) = c := by
  funext i
  fin_cases i <;> simp [depth2Cell]

/-- The depth-two cell map, applying the subchild map first and the parent
map second. -/
noncomputable def depth2CellMap (c : Fin 2 → Fin 4) :
    (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  dyadicChildMap (c 0) ∘ dyadicChildMap (c 1)

lemma depth2CellMap_apply (c : Fin 2 → Fin 4) (x : Fin 2 → ℝ) :
    depth2CellMap c x = dyadicChildMap (c 0) (dyadicChildMap (c 1) x) := rfl

lemma depth2CellMap_eq_dyadicMap (c : Fin 2 → Fin 4) :
    depth2CellMap c =
      dyadicMap 2 (fun i : Fin 2 => if i = 0 then c 1 else c 0) := by
  funext x
  rw [depth2CellMap_apply]
  rw [dyadicMap_succ (n := 1), dyadicMap_succ (n := 0)]
  simp [dyadicMap_zero_apply, Fin.tail]

lemma depth2CellMap_injective (c : Fin 2 → Fin 4) :
    Function.Injective (depth2CellMap c) := by
  rw [depth2CellMap_eq_dyadicMap]
  exact dyadicMap_injective 2 _

/-- Depth-two faces are images of reference edges under the depth-two cell
map. -/
noncomputable def depth2Face (c : Fin 2 → Fin 4) (e : Fin 3) :
    Set (Fin 2 → ℝ) :=
  depth2CellMap c '' referenceEdge e

lemma depth2Face_eq_parent_image (c : Fin 2 → Fin 4) (e : Fin 3) :
    depth2Face c e =
      dyadicChildMap (c 0) '' dyadicChildFace (c 1) e := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma faceMate_snd (x : Fin 4 × Fin 3) : (faceMate x).2 = x.2 := by
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;> simp [faceMate]

/-- First-level face mate preserves the local edge index. -/
lemma faceMate_eq_iff_fst (a : Fin 4) (e : Fin 3) :
    faceMate (a, e) = ((faceMate (a, e)).1, e) := by
  rcases h : faceMate (a, e) with ⟨a', e'⟩
  have h2 : e' = e := by
    have := faceMate_snd (a, e)
    simp [h] at this
    exact this
  subst h2
  simp

lemma faceMate_eq_self_iff_fst (a : Fin 4) (e : Fin 3) :
    faceMate (a, e) = (a, e) ↔ (faceMate (a, e)).1 = a := by
  constructor
  · intro h
    rw [h]
  · intro h
    exact Prod.ext h (faceMate_snd (a, e))

/-- First-level face mate gives equal first-level face images. -/
lemma dyadicChildFace_eq_faceMate_fst (a : Fin 4) (e : Fin 3) :
    dyadicChildFace a e = dyadicChildFace (faceMate (a, e)).1 e := by
  fin_cases a <;> fin_cases e <;>
    simp [faceMate, dyadicChildFace_0_1_eq_3_1,
      dyadicChildFace_1_2_eq_3_2, dyadicChildFace_2_0_eq_3_0]

/-! ## The second-level face mate -/

/-- The corner first-level child whose face at local edge `e` is the
first-level interior face adjacent to the central child `3`. -/
def depth2EdgeCorner : Fin 3 → Fin 4
  | 0 => 2
  | 1 => 0
  | 2 => 1

/-- The first boundary half along the reference edge `e`. -/
def depth2EdgeFirstBoundary : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- The second boundary half along the reference edge `e`. -/
def depth2EdgeSecondBoundary : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 2

/-- The other boundary child along the reference edge `e`. -/
noncomputable def depth2BoundarySibling (e : Fin 3) (q : Fin 4) : Fin 4 :=
  if q = depth2EdgeFirstBoundary e then depth2EdgeSecondBoundary e
  else depth2EdgeFirstBoundary e

lemma depth2EdgeFirstBoundary_ne_second (e : Fin 3) :
    depth2EdgeFirstBoundary e ≠ depth2EdgeSecondBoundary e := by
  fin_cases e <;> decide

lemma faceMate_fst_eq_self_iff (e : Fin 3) (q : Fin 4) :
    (faceMate (q, e)).1 = q ↔
      q = depth2EdgeFirstBoundary e ∨ q = depth2EdgeSecondBoundary e := by
  fin_cases e <;> fin_cases q <;>
    simp [faceMate, depth2EdgeFirstBoundary, depth2EdgeSecondBoundary]

/-- The second-level mate of a depth-two face. -/
noncomputable def faceMate2 (x : (Fin 2 → Fin 4) × Fin 3) :
    (Fin 2 → Fin 4) × Fin 3 :=
  let p : Fin 4 := x.1 0
  let q : Fin 4 := x.1 1
  let e : Fin 3 := x.2
  if (faceMate (q, e)).1 ≠ q then
    (depth2Cell p (faceMate (q, e)).1, e)
  else if (faceMate (p, e)).1 ≠ p then
    (depth2Cell (faceMate (p, e)).1 (depth2BoundarySibling e q), e)
  else x

lemma faceMate2_snd (x : (Fin 2 → Fin 4) × Fin 3) :
    (faceMate2 x).2 = x.2 := by
  rcases x with ⟨c, e⟩
  dsimp [faceMate2]
  split
  · rfl
  · split <;> rfl

lemma depth2Cell_injective_pair {p q p' q' : Fin 4} :
    depth2Cell p q = depth2Cell p' q' ↔ p = p' ∧ q = q' := by
  constructor
  · intro h
    constructor
    · simpa [depth2Cell] using congrFun h 0
    · simpa [depth2Cell] using congrFun h 1
  · rintro ⟨rfl, rfl⟩
    rfl

lemma faceMate2_mate_cell (p q : Fin 4) (e : Fin 3) :
    faceMate2 (faceMate2 (depth2Cell p q, e)) = (depth2Cell p q, e) := by
  fin_cases p <;> fin_cases q <;> fin_cases e <;>
    simp [faceMate2, depth2Cell, faceMate,
      depth2BoundarySibling, depth2EdgeFirstBoundary, depth2EdgeSecondBoundary]

/-- The second-level face mate is an involution. -/
lemma faceMate2_mate (x : (Fin 2 → Fin 4) × Fin 3) :
    faceMate2 (faceMate2 x) = x := by
  rcases x with ⟨c, e⟩
  have h := faceMate2_mate_cell (c 0) (c 1) e
  rw [depth2Cell_eta c] at h
  exact h

noncomputable def depth2Boundary : Finset ((Fin 2 → Fin 4) × Fin 3) :=
  Finset.univ.filter (fun x => faceMate2 x = x)

lemma mem_depth2Boundary_iff (x : (Fin 2 → Fin 4) × Fin 3) :
    x ∈ depth2Boundary ↔ faceMate2 x = x := by
  simp [depth2Boundary]

lemma faceMate2_eq_self_iff_cell (p q : Fin 4) (e : Fin 3) :
    faceMate2 (depth2Cell p q, e) = (depth2Cell p q, e) ↔
      faceMate (p, e) = (p, e) ∧ faceMate (q, e) = (q, e) := by
  fin_cases p <;> fin_cases q <;> fin_cases e <;>
    simp [faceMate2, depth2Cell_injective_pair, depth2Cell, faceMate,
      depth2BoundarySibling, depth2EdgeFirstBoundary, depth2EdgeSecondBoundary]

lemma faceMate2_eq_self_iff (x : (Fin 2 → Fin 4) × Fin 3) :
    faceMate2 x = x ↔
      faceMate (x.1 0, x.2) = (x.1 0, x.2) ∧
        faceMate (x.1 1, x.2) = (x.1 1, x.2) := by
  rcases x with ⟨c, e⟩
  have h := faceMate2_eq_self_iff_cell (c 0) (c 1) e
  rw [depth2Cell_eta c] at h
  exact h

lemma mem_depth2Boundary_iff_components (x : (Fin 2 → Fin 4) × Fin 3) :
    x ∈ depth2Boundary ↔
      (x.1 0, x.2) ∈ dyadicBoundary ∧ (x.1 1, x.2) ∈ dyadicBoundary := by
  rw [mem_depth2Boundary_iff, faceMate2_eq_self_iff]
  rw [mem_dyadicBoundary_iff, mem_dyadicBoundary_iff]

lemma mem_depth2Boundary_iff_boundaryChildren (x : (Fin 2 → Fin 4) × Fin 3) :
    x ∈ depth2Boundary ↔
      (x.1 0 = depth2EdgeFirstBoundary x.2 ∨
          x.1 0 = depth2EdgeSecondBoundary x.2) ∧
        (x.1 1 = depth2EdgeFirstBoundary x.2 ∨
          x.1 1 = depth2EdgeSecondBoundary x.2) := by
  rw [mem_depth2Boundary_iff, faceMate2_eq_self_iff]
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · exact (faceMate_fst_eq_self_iff x.2 (x.1 0)).mp
        ((faceMate_eq_self_iff_fst (x.1 0) x.2).mp hp)
    · exact (faceMate_fst_eq_self_iff x.2 (x.1 1)).mp
        ((faceMate_eq_self_iff_fst (x.1 1) x.2).mp hq)
  · rintro ⟨hp, hq⟩
    constructor
    · exact (faceMate_eq_self_iff_fst (x.1 0) x.2).mpr
        ((faceMate_fst_eq_self_iff x.2 (x.1 0)).mpr hp)
    · exact (faceMate_eq_self_iff_fst (x.1 1) x.2).mpr
        ((faceMate_fst_eq_self_iff x.2 (x.1 1)).mpr hq)

/-! ## Edge parameterizations for the cross-parent faces -/

/-- An affine parameterization of the reference edge `e` by `t ∈ [0, 1]`:
edge `0` runs from `(0, 0)` to `(1, 0)`, edge `1` from `(1, 0)` to `(0, 1)`,
and edge `2` from `(0, 0)` to `(0, 1)`. -/
noncomputable def referenceEdgePoint (e : Fin 3) (t : ℝ) : Fin 2 → ℝ :=
  fun j =>
    if e = 0 then (if j = 0 then t else 0)
    else if e = 1 then (if j = 0 then 1 - t else t)
    else (if j = 0 then 0 else t)

lemma referenceEdgePoint_mem_referenceEdge (e : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    referenceEdgePoint e t ∈ referenceEdge e := by
  fin_cases e <;>
    simp [referenceEdgePoint, referenceEdge, referenceTriangleSetFin] at ht ⊢ <;>
    constructor <;> linarith [ht.1, ht.2]

lemma mem_referenceEdge_exists_point (e : Fin 3) {x : Fin 2 → ℝ}
    (hx : x ∈ referenceEdge e) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = referenceEdgePoint e t := by
  fin_cases e
  · change x ∈ referenceEdge 0 at hx
    change ∃ t ∈ Set.Icc (0 : ℝ) 1, x = referenceEdgePoint 0 t
    rw [mem_referenceEdge_zero] at hx
    rcases hx with ⟨hxT, hxline⟩
    rcases hxT with ⟨hx0, hx0le, hx1, hx1le⟩
    refine ⟨x 0, ⟨hx0, hx0le⟩, ?_⟩
    funext j
    fin_cases j <;> simp [referenceEdgePoint, hxline]
  · change x ∈ referenceEdge 1 at hx
    change ∃ t ∈ Set.Icc (0 : ℝ) 1, x = referenceEdgePoint 1 t
    rw [mem_referenceEdge_one] at hx
    rcases hx with ⟨hxT, hxline⟩
    rcases hxT with ⟨hx0, hx0le, hx1, hx1le⟩
    refine ⟨x 1, ⟨hx1, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp [referenceEdgePoint] <;> linarith
  · change x ∈ referenceEdge 2 at hx
    change ∃ t ∈ Set.Icc (0 : ℝ) 1, x = referenceEdgePoint 2 t
    rw [mem_referenceEdge_two] at hx
    rcases hx with ⟨hxT, hxline⟩
    rcases hxT with ⟨hx0, hx0le, hx1, hx1le⟩
    refine ⟨x 1, ⟨hx1, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp [referenceEdgePoint, hxline]

lemma dyadicChildMap_firstBoundary_edge (e : Fin 3) (t : ℝ) :
    dyadicChildMap (depth2EdgeFirstBoundary e) (referenceEdgePoint e t)
      = referenceEdgePoint e (t / 2) := by
  fin_cases e <;> funext j <;> fin_cases j <;>
    simp [depth2EdgeFirstBoundary, referenceEdgePoint, dyadicChildMap_zero,
      dyadicChildMap_one, triHalfMap_apply, triQMap_apply] <;> ring

lemma dyadicChildMap_secondBoundary_edge (e : Fin 3) (t : ℝ) :
    dyadicChildMap (depth2EdgeSecondBoundary e) (referenceEdgePoint e t)
      = referenceEdgePoint e ((1 + t) / 2) := by
  fin_cases e <;> funext j <;> fin_cases j <;>
    simp [depth2EdgeSecondBoundary, referenceEdgePoint, dyadicChildMap_one,
      dyadicChildMap_two, triQMap_apply, triRMap_apply] <;> ring

lemma dyadicChildMap_corner_edge (e : Fin 3) (t : ℝ) :
    dyadicChildMap (depth2EdgeCorner e) (referenceEdgePoint e t)
      = dyadicChildMap 3 (referenceEdgePoint e (1 - t)) := by
  fin_cases e <;> funext j <;> fin_cases j <;>
    simp [depth2EdgeCorner, referenceEdgePoint, dyadicChildMap_zero,
      dyadicChildMap_one, dyadicChildMap_two, dyadicChildMap_three,
      triHalfMap_apply, triQMap_apply, triRMap_apply, triMMap_apply] <;> ring

lemma dyadicChildMap_three_edge (e : Fin 3) (t : ℝ) :
    dyadicChildMap 3 (referenceEdgePoint e t)
      = dyadicChildMap (depth2EdgeCorner e) (referenceEdgePoint e (1 - t)) := by
  fin_cases e <;> funext j <;> fin_cases j <;>
    simp [depth2EdgeCorner, referenceEdgePoint, dyadicChildMap_zero,
      dyadicChildMap_one, dyadicChildMap_two, dyadicChildMap_three,
      triHalfMap_apply, triQMap_apply, triRMap_apply, triMMap_apply] <;> ring

noncomputable def edgeBoundaryParam (e : Fin 3) (q : Fin 4) (t : ℝ) : ℝ :=
  if q = depth2EdgeFirstBoundary e then t / 2 else (1 + t) / 2

lemma faceMate_boundarySibling_fixed (e : Fin 3) (q : Fin 4)
    (hq : (faceMate (q, e)).1 = q) :
    (faceMate (depth2BoundarySibling e q, e)).1 =
      depth2BoundarySibling e q := by
  rcases (faceMate_fst_eq_self_iff e q).mp hq with rfl | rfl
  · simp [depth2BoundarySibling]
    exact (faceMate_fst_eq_self_iff e (depth2EdgeSecondBoundary e)).mpr
      (Or.inr rfl)
  · have hne : depth2EdgeSecondBoundary e ≠ depth2EdgeFirstBoundary e :=
      (depth2EdgeFirstBoundary_ne_second e).symm
    simp [depth2BoundarySibling, hne]
    exact (faceMate_fst_eq_self_iff e (depth2EdgeFirstBoundary e)).mpr
      (Or.inl rfl)

lemma edgeBoundaryParam_sibling_rev (e : Fin 3) (q : Fin 4)
    (hq : (faceMate (q, e)).1 = q) (t : ℝ) :
    edgeBoundaryParam e (depth2BoundarySibling e q) (1 - t)
      = 1 - edgeBoundaryParam e q t := by
  rcases (faceMate_fst_eq_self_iff e q).mp hq with rfl | rfl
  · have hne : depth2EdgeSecondBoundary e ≠ depth2EdgeFirstBoundary e :=
      (depth2EdgeFirstBoundary_ne_second e).symm
    simp [depth2BoundarySibling, edgeBoundaryParam, hne]
    ring
  · have hne : depth2EdgeSecondBoundary e ≠ depth2EdgeFirstBoundary e :=
      (depth2EdgeFirstBoundary_ne_second e).symm
    simp [depth2BoundarySibling, edgeBoundaryParam, hne]
    ring

lemma dyadicChildMap_boundary_edge (e : Fin 3) (q : Fin 4)
    (hq : (faceMate (q, e)).1 = q) (t : ℝ) :
    dyadicChildMap q (referenceEdgePoint e t)
      = referenceEdgePoint e (edgeBoundaryParam e q t) := by
  rcases (faceMate_fst_eq_self_iff e q).mp hq with rfl | rfl
  · simp [edgeBoundaryParam]
    exact dyadicChildMap_firstBoundary_edge e t
  · have hne : depth2EdgeSecondBoundary e ≠ depth2EdgeFirstBoundary e :=
      (depth2EdgeFirstBoundary_ne_second e).symm
    simp [edgeBoundaryParam, hne]
    exact dyadicChildMap_secondBoundary_edge e t

lemma dyadicChildMap_parent_edge_rev (e : Fin 3) (p p' : Fin 4)
    (hp : (faceMate (p, e)).1 = p') (hpne : p' ≠ p) (s : ℝ) :
    dyadicChildMap p (referenceEdgePoint e s)
      = dyadicChildMap p' (referenceEdgePoint e (1 - s)) := by
  have hclass : (p = 3 ∧ p' = depth2EdgeCorner e) ∨
      (p = depth2EdgeCorner e ∧ p' = 3) := by
    fin_cases e <;> fin_cases p <;> fin_cases p' <;>
      simp [faceMate, depth2EdgeCorner] at hp hpne ⊢
  rcases hclass with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact dyadicChildMap_three_edge e s
  · exact dyadicChildMap_corner_edge e s

lemma depth2Face_cross_parent_point (e : Fin 3) (p p' q : Fin 4)
    (hp : (faceMate (p, e)).1 = p') (hpne : p' ≠ p)
    (hq : (faceMate (q, e)).1 = q) (t : ℝ) :
    dyadicChildMap p (dyadicChildMap q (referenceEdgePoint e t))
      = dyadicChildMap p'
          (dyadicChildMap (depth2BoundarySibling e q)
            (referenceEdgePoint e (1 - t))) := by
  have hq' : (faceMate (depth2BoundarySibling e q, e)).1 =
      depth2BoundarySibling e q :=
    faceMate_boundarySibling_fixed e q hq
  calc
    dyadicChildMap p (dyadicChildMap q (referenceEdgePoint e t))
        = dyadicChildMap p (referenceEdgePoint e (edgeBoundaryParam e q t)) := by
          rw [dyadicChildMap_boundary_edge e q hq t]
    _ = dyadicChildMap p' (referenceEdgePoint e
          (1 - edgeBoundaryParam e q t)) :=
          dyadicChildMap_parent_edge_rev e p p' hp hpne _
    _ = dyadicChildMap p' (referenceEdgePoint e
          (edgeBoundaryParam e (depth2BoundarySibling e q) (1 - t))) := by
          rw [edgeBoundaryParam_sibling_rev e q hq t]
    _ = dyadicChildMap p' (dyadicChildMap (depth2BoundarySibling e q)
          (referenceEdgePoint e (1 - t))) := by
          rw [dyadicChildMap_boundary_edge e (depth2BoundarySibling e q) hq' (1 - t)]

theorem depth2Face_cross_parent (e : Fin 3) (p p' q : Fin 4)
    (hp : (faceMate (p, e)).1 = p') (hpne : p' ≠ p)
    (hq : (faceMate (q, e)).1 = q) :
    depth2Face (depth2Cell p' (depth2BoundarySibling e q)) e
      = depth2Face (depth2Cell p q) e := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_referenceEdge_exists_point e hx with ⟨t, ht, rfl⟩
    refine ⟨referenceEdgePoint e (1 - t), ?_, ?_⟩
    · exact referenceEdgePoint_mem_referenceEdge e
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have hpt := depth2Face_cross_parent_point e p p' q hp hpne hq (1 - t)
      have hsim : (1 : ℝ) - (1 - t) = t := by ring
      simpa [depth2CellMap_apply, depth2Cell, hsim] using hpt
  · rintro ⟨x, hx, rfl⟩
    rcases mem_referenceEdge_exists_point e hx with ⟨t, ht, rfl⟩
    refine ⟨referenceEdgePoint e (1 - t), ?_, ?_⟩
    · exact referenceEdgePoint_mem_referenceEdge e
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have hpt := depth2Face_cross_parent_point e p p' q hp hpne hq t
      simpa [depth2CellMap_apply, depth2Cell] using hpt.symm

lemma depth2Face_eq_parent_of_faceMate (p q : Fin 4) (e : Fin 3) :
    depth2Face (depth2Cell p ((faceMate (q, e)).1)) e
      = depth2Face (depth2Cell p q) e := by
  have hface : dyadicChildFace q e =
      dyadicChildFace (faceMate (q, e)).1 e :=
    dyadicChildFace_eq_faceMate_fst q e
  rw [depth2Face_eq_parent_image, depth2Face_eq_parent_image]
  simp only [depth2Cell_zero, depth2Cell_one]
  rw [hface]

lemma faceMate2_of_interior (p q : Fin 4) (e : Fin 3)
    (hq : (faceMate (q, e)).1 ≠ q) :
    faceMate2 (depth2Cell p q, e) =
      (depth2Cell p (faceMate (q, e)).1, e) := by
  simp [faceMate2, depth2Cell, hq]

/-- Shared-face image equality for a subface interior to its parent cell. -/
theorem depth2Face_shared_of_interior (p q : Fin 4) (e : Fin 3)
    (_hq : (faceMate (q, e)).1 ≠ q) :
    depth2Face (depth2Cell p (faceMate (q, e)).1) e
      = depth2Face (depth2Cell p q) e :=
  depth2Face_eq_parent_of_faceMate p q e

lemma depth2Face_faceMate2_cell (p q : Fin 4) (e : Fin 3) :
    depth2Face (faceMate2 (depth2Cell p q, e)).1
        (faceMate2 (depth2Cell p q, e)).2
      = depth2Face (depth2Cell p q) e := by
  by_cases hq : (faceMate (q, e)).1 = q
  · by_cases hp : (faceMate (p, e)).1 = p
    · have hfix : faceMate2 (depth2Cell p q, e) = (depth2Cell p q, e) := by
        rw [faceMate2_eq_self_iff_cell]
        exact ⟨(faceMate_eq_self_iff_fst p e).mpr hp,
          (faceMate_eq_self_iff_fst q e).mpr hq⟩
      rw [hfix]
    · have hmate : faceMate2 (depth2Cell p q, e) =
          (depth2Cell (faceMate (p, e)).1
            (depth2BoundarySibling e q), e) := by
        simp [faceMate2, depth2Cell, hq, hp]
      rw [hmate]
      exact depth2Face_cross_parent e p (faceMate (p, e)).1 q
        rfl (fun h => hp h) hq
  · have hmate : faceMate2 (depth2Cell p q, e) =
        (depth2Cell p (faceMate (q, e)).1, e) := by
      simp [faceMate2, depth2Cell, hq]
    rw [hmate]
    exact depth2Face_eq_parent_of_faceMate p q e

theorem depth2Face_faceMate2 (x : (Fin 2 → Fin 4) × Fin 3) :
    depth2Face (faceMate2 x).1 (faceMate2 x).2 =
      depth2Face x.1 x.2 := by
  rcases x with ⟨c, e⟩
  have h := depth2Face_faceMate2_cell (c 0) (c 1) e
  rw [depth2Cell_eta c] at h
  exact h

end HOFVM.PFRTTri

-- Standard axioms only.
#print axioms HOFVM.PFRTTri.faceMate2_mate
#print axioms HOFVM.PFRTTri.mem_depth2Boundary_iff
#print axioms HOFVM.PFRTTri.mem_depth2Boundary_iff_components
#print axioms HOFVM.PFRTTri.mem_depth2Boundary_iff_boundaryChildren
#print axioms HOFVM.PFRTTri.depth2Face_eq_parent_of_faceMate
#print axioms HOFVM.PFRTTri.depth2Face_cross_parent
#print axioms HOFVM.PFRTTri.depth2Face_shared_of_interior
#print axioms HOFVM.PFRTTri.depth2Face_faceMate2
