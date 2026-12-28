import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kuhn Triangulation and Explicit Cup-Product Nonvanishing on `I^d`

Proves:
1. `cubeCoordCochain d i` vanishes on simplices in `cubeOpenFace d i`, so
   `cubeProdCochain d d id` is a relative family cocycle in
   `RelFamilyCochain (UnitCube d) (cubeOpenFace d) d`.
2. The sum over the Kuhn triangulation `∑ π, (δ ψ)(kuhnSimplex d π)` vanishes
   for every `ψ ∈ RelFamilyCochain (UnitCube d) (cubeClosedFace d) (d - 1)`.
3. Evaluating `cubeProdCochain d d id` and the cup product
   `(cubeProj2 n)* Φ_n ⌣ (cubeProj1 n)* Φ_n` on the Kuhn triangulation gives `1 ≠ 0`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
open CategoryTheory

/-! ### Simplex vertex helpers -/

/-- Vertex `r` of `StdSimplex d`. -/
def simplexVertex (d : ℕ) (r : Fin (d + 1)) : StdSimplex d :=
  ⟨fun k : Fin (d + 1) => if k = r then 1 else 0, by
    change ∑ k : Fin (d + 1), (if k = r then (1 : NNReal) else 0) = 1
    simp⟩

theorem toTop_map_apply_val {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (((SimplexCategory.toTop.map f) t).1 j : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), (t.1 i : ℝ) := by
  have h1 : ((SimplexCategory.toTop.map f) t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
    change (SimplexCategory.toTopMap f t).1 j = _
    simp [SimplexCategory.toTopMap]
    convert rfl
  rw [h1]
  push_cast
  rfl

theorem toTop_map_vertex {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (r : Fin (m + 1)) :
    (SimplexCategory.toTop.map f) (simplexVertex m r) =
      simplexVertex n (f.toOrderHom r) := by
  apply Subtype.ext; funext j
  let j' : Fin (n + 1) := j
  change ((SimplexCategory.toTop.map f) (simplexVertex m r)).1 j' =
    (simplexVertex n (f.toOrderHom r)).1 j'
  apply NNReal.coe_injective
  rw [toTop_map_apply_val]
  simp only [simplexVertex]
  rw [Finset.sum_filter]
  simp only [apply_ite (fun x : NNReal => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
  rw [Finset.sum_eq_single r]
  · by_cases h : f.toOrderHom r = j'
    · rw [if_pos h, if_pos h.symm]; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro i _ hir
    simp [hir]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem faceMap_apply_self_zero {k : ℕ} (r : Fin (k + 2)) (t : StdSimplex k) :
    ((faceMap r t).1 r : ℝ) = 0 := by
  have h := toTop_map_apply_val (SimplexCategory.δ (n := k) r) t r
  change (((SimplexCategory.toTop.map (SimplexCategory.δ (n := k) r)) t).1 r : ℝ) = 0
  rw [h]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter] at hi
  exfalso
  exact Fin.succAbove_ne r i hi.2

theorem faceMap_zero_pt : faceMap (0 : Fin 2) stdSimplexZeroPt = simplexVertex 1 1 := by
  have h0 : stdSimplexZeroPt = simplexVertex 0 0 := by
    apply Subtype.ext; funext i
    let i' : Fin 1 := i
    have hi : i' = 0 := Fin.ext (by omega)
    change stdSimplexZeroPt.1 i' = (simplexVertex 0 0).1 i'
    rw [hi]; rfl
  rw [h0]
  exact toTop_map_vertex (SimplexCategory.δ (n := 0) 0) 0

theorem faceMap_one_pt : faceMap (1 : Fin 2) stdSimplexZeroPt = simplexVertex 1 0 := by
  have h0 : stdSimplexZeroPt = simplexVertex 0 0 := by
    apply Subtype.ext; funext i
    let i' : Fin 1 := i
    have hi : i' = 0 := Fin.ext (by omega)
    change stdSimplexZeroPt.1 i' = (simplexVertex 0 0).1 i'
    rw [hi]; rfl
  rw [h0]
  exact toTop_map_vertex (SimplexCategory.δ (n := 0) 1) 0

/-! ### Vanishing of `cubeCoordCochain` on `cubeOpenFace` -/

/-- Segment `I → Δ¹` from vertex `1` (`s = 0`) to vertex `0` (`s = 1`). -/
def simplex1Seg : C(unitInterval, StdSimplex 1) where
  toFun s :=
    ⟨fun j : Fin 2 =>
      if j = 0 then ⟨(s : ℝ), s.2.1⟩ else ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩, by
      change ∑ j : Fin 2, (if j = 0 then (⟨(s : ℝ), s.2.1⟩ : NNReal)
        else ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩) = 1
      rw [Fin.sum_univ_two]
      apply NNReal.coe_injective
      simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    let j' : Fin 2 := j
    change Continuous (fun s : unitInterval =>
      if j' = 0 then (⟨(s : ℝ), s.2.1⟩ : NNReal) else ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩)
    by_cases hj : j' = 0
    · simp only [hj, ite_true]
      exact continuous_subtype_val.subtype_mk _
    · simp only [hj, ite_false]
      exact (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem simplex1Seg_zero : simplex1Seg 0 = simplexVertex 1 1 := by
  apply Subtype.ext; funext j
  let j' : Fin 2 := j
  change (simplex1Seg 0).1 j' = (simplexVertex 1 1).1 j'
  apply NNReal.coe_injective
  by_cases hj : j' = 0
  · rw [hj]; simp [simplex1Seg, simplexVertex]
  · have hj1 : j' = 1 := Fin.ext (by have := j'.isLt; have : j'.val ≠ 0 := fun h => hj (Fin.ext h); omega)
    rw [hj1]; simp [simplex1Seg, simplexVertex]

theorem simplex1Seg_one : simplex1Seg 1 = simplexVertex 1 0 := by
  apply Subtype.ext; funext j
  let j' : Fin 2 := j
  change (simplex1Seg 1).1 j' = (simplexVertex 1 0).1 j'
  apply NNReal.coe_injective
  by_cases hj : j' = 0
  · rw [hj]; simp [simplex1Seg, simplexVertex]
  · have hj1 : j' = 1 := Fin.ext (by have := j'.isLt; have : j'.val ≠ 0 := fun h => hj (Fin.ext h); omega)
    rw [hj1]; simp [simplex1Seg, simplexVertex]

theorem cubeCoordCochain_apply (d : ℕ) (i : Fin d) (σ : SingSimplex (UnitCube d) 1) :
    cubeCoordCochain d i σ =
      (if (σ (simplexVertex 1 1) i : ℝ) < 1 / 4 then 1 else 0) +
      (if (σ (simplexVertex 1 0) i : ℝ) < 1 / 4 then 1 else 0) := by
  change ∑ j : Fin 2, (if (σ (faceMap j stdSimplexZeroPt) i : ℝ) < 1 / 4 then (1 : ZMod 2) else 0) = _
  rw [Fin.sum_univ_two, faceMap_zero_pt, faceMap_one_pt]

theorem cubeCoordCochain_eq_zero_of_openFace (d : ℕ) (i : Fin d)
    (σ : SingSimplex (UnitCube d) 1) (hσ : Set.range σ ⊆ cubeOpenFace d i) :
    cubeCoordCochain d i σ = 0 := by
  rw [cubeCoordCochain_apply]
  let g : ℝ → ℝ := fun t => (σ (simplex1Seg (Set.projIcc (0 : ℝ) 1 zero_le_one t)) i : ℝ)
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp ((continuous_apply i).comp
      (σ.continuous.comp (simplex1Seg.continuous.comp continuous_projIcc)))
  have hg_mem : ∀ t : ℝ, g t < 1 / 4 ∨ 3 / 4 < g t :=
    fun t => hσ ⟨simplex1Seg (Set.projIcc (0 : ℝ) 1 zero_le_one t), rfl⟩
  have hg0 : g 0 = (σ (simplexVertex 1 1) i : ℝ) := by
    simp only [g, Set.projIcc_left]; exact congrArg (fun p => (σ p i : ℝ)) simplex1Seg_zero
  have hg1 : g 1 = (σ (simplexVertex 1 0) i : ℝ) := by
    simp only [g, Set.projIcc_right]; exact congrArg (fun p => (σ p i : ℝ)) simplex1Seg_one
  have hiff : (σ (simplexVertex 1 1) i : ℝ) < 1 / 4 ↔ (σ (simplexVertex 1 0) i : ℝ) < 1 / 4 := by
    rw [← hg0, ← hg1]
    constructor
    · intro h0
      by_contra h1
      have h1' : 3 / 4 < g 1 := (hg_mem 1).resolve_left h1
      have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
      rcases hg_mem c with hlt | hgt <;> linarith
    · intro h1
      by_contra h0
      have h0' : 3 / 4 < g 0 := (hg_mem 0).resolve_left h0
      have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn hmem
      rcases hg_mem c with hlt | hgt <;> linarith
  by_cases h : (σ (simplexVertex 1 1) i : ℝ) < 1 / 4
  · rw [if_pos h, if_pos (hiff.mp h)]
    exact CharTwo.add_self_eq_zero 1
  · rw [if_neg h, if_neg (mt hiff.mpr h), add_zero]

theorem cubeProdCochain_vanish_on_openFace (d : ℕ) :
    ∀ (p : ℕ) (f : Fin p → Fin d) (j : Fin p) (σ : SingSimplex (UnitCube d) p),
      Set.range σ ⊆ cubeOpenFace d (f j) → cubeProdCochain d p f σ = 0
  | 0, _, j, _, _ => Fin.elim0 j
  | p + 1, f, j, σ, hσ => by
      change cubeProdCochain d p (fun k => f k.castSucc) (σ.comp (frontFaceMap p 1)) *
        cubeCoordCochain d (f (Fin.last p)) (σ.comp (backFaceMap p 1)) = 0
      revert hσ
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro hσ
        have hback : Set.range (σ.comp (backFaceMap p 1)) ⊆ cubeOpenFace d (f (Fin.last p)) := by
          rintro _ ⟨t, rfl⟩; exact hσ ⟨backFaceMap p 1 t, rfl⟩
        rw [cubeCoordCochain_eq_zero_of_openFace d (f (Fin.last p)) _ hback, mul_zero]
      · intro hσ
        have hfront : Set.range (σ.comp (frontFaceMap p 1)) ⊆ cubeOpenFace d (f k.castSucc) := by
          rintro _ ⟨t, rfl⟩; exact hσ ⟨frontFaceMap p 1 t, rfl⟩
        rw [cubeProdCochain_vanish_on_openFace d p (fun m => f m.castSucc) k _ hfront, zero_mul]

/-- The fundamental relative family cocycle `Φ_d = ω_0 ⌣ … ⌣ ω_{d-1}` on `UnitCube d`. -/
noncomputable def cubeFundCocycle (d : ℕ) :
    LinearMap.ker (relFamilyCoboundary (UnitCube d) (cubeOpenFace d) d) :=
  ⟨⟨cubeProdCochain d d id, fun i σ hσ =>
    cubeProdCochain_vanish_on_openFace d d id i σ hσ⟩, by
    apply Subtype.ext
    exact coboundary_cubeProdCochain d d id⟩

/-! ### Kuhn triangulation of `UnitCube d` -/

/-- The Kuhn `d`-simplex in `UnitCube d` indexed by `π : Equiv.Perm (Fin d)`. -/
noncomputable def kuhnSimplex (d : ℕ) (π : Equiv.Perm (Fin d)) : SingSimplex (UnitCube d) d where
  toFun t i :=
    ⟨∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => (π.symm i).val < k.val), (t.1 k : ℝ),
      ⟨Finset.sum_nonneg fun k _ => NNReal.coe_nonneg (t.1 k), by
        have ht : ∑ k : Fin (d + 1), t.1 k = 1 := t.2
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => (π.symm i).val < k.val), (t.1 k : ℝ)
            ≤ ∑ k : Fin (d + 1), (t.1 k : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun k => NNReal.coe_nonneg (t.1 k)
          _ = ((∑ k : Fin (d + 1), t.1 k : NNReal) : ℝ) := by push_cast; rfl
          _ = 1 := by rw [ht]; norm_num⟩⟩
  continuous_toFun := by
    apply continuous_pi; intro i
    apply Continuous.subtype_mk
    exact continuous_finset_sum _ fun k _ =>
      NNReal.continuous_coe.comp ((continuous_apply k).comp continuous_subtype_val)

theorem kuhnSimplex_vertex_val (d : ℕ) (π : Equiv.Perm (Fin d))
    (r : Fin (d + 1)) (i : Fin d) :
    (kuhnSimplex d π (simplexVertex d r) i : ℝ) =
      if (π.symm i).val < r.val then 1 else 0 := by
  dsimp only [kuhnSimplex, ContinuousMap.coe_mk, simplexVertex]
  rw [Finset.sum_filter]
  simp only [apply_ite (fun x : NNReal => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkr; simp [hkr]
  · intro h; exact absurd (Finset.mem_univ r) h

/-! ### Boundary cancellation of the Kuhn triangulation mod 2 -/

private lemma sum_perm_eq_zero_of_swap_inv {d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (f : Equiv.Perm (Fin d) → ZMod 2)
    (hinv : ∀ π : Equiv.Perm (Fin d), f (π * Equiv.swap a b) = f π) :
    ∑ π : Equiv.Perm (Fin d), f π = 0 := by
  classical
  let τ : Equiv.Perm (Fin d) := Equiv.swap a b
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
  let Spos : Finset (Equiv.Perm (Fin d)) :=
    Finset.univ.filter (fun π => Equiv.Perm.sign π = 1)
  let Sneg : Finset (Equiv.Perm (Fin d)) :=
    Finset.univ.filter (fun π => Equiv.Perm.sign π = -1)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro π _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext π
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Int.units_eq_one_or (Equiv.Perm.sign π)
  rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ π ∈ Sneg, f π = ∑ π ∈ Spos, f π := by
    refine Finset.sum_bij (fun π _ => π * τ) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hπ.2, hτ_sign]; rfl
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * τ, ?_, by simp [τ, mul_assoc]⟩
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hπ.2, hτ_sign]; rfl
    · intro π _
      exact (hinv π).symm
  rw [hbij]
  exact CharTwo.add_self_eq_zero _

theorem kuhnSimplex_face_zero_in_closedFace (k : ℕ) (π : Equiv.Perm (Fin (k + 1))) :
    Set.range ((kuhnSimplex (k + 1) π).comp (faceMap (0 : Fin (k + 2)))) ⊆
      cubeClosedFace (k + 1) (π 0) := by
  rintro _ ⟨t, rfl⟩
  right
  change ∑ m ∈ Finset.univ.filter (fun m : Fin (k + 2) => (π.symm (π 0)).val < m.val),
      ((faceMap (0 : Fin (k + 2)) t).1 m : ℝ) = 1
  simp only [Equiv.symm_apply_apply, Fin.val_zero]
  have hzero : ((faceMap (0 : Fin (k + 2)) t).1 (0 : Fin (k + 2)) : ℝ) = 0 :=
    faceMap_apply_self_zero (0 : Fin (k + 2)) t
  have hsum : ∑ m : Fin (k + 2), ((faceMap (0 : Fin (k + 2)) t).1 m : ℝ) = 1 := by
    have h1 : ∑ m : Fin (k + 2), (faceMap (0 : Fin (k + 2)) t).1 m = 1 :=
      (faceMap (0 : Fin (k + 2)) t).2
    exact_mod_cast h1
  have hsplit : ∑ m : Fin (k + 2), ((faceMap (0 : Fin (k + 2)) t).1 m : ℝ) =
      ((faceMap (0 : Fin (k + 2)) t).1 (0 : Fin (k + 2)) : ℝ) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin (k + 2) => 0 < m.val),
          ((faceMap (0 : Fin (k + 2)) t).1 m : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin (k + 2) => m = 0)]
    rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton]
    congr 1
    apply Finset.sum_congr _ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hm => Nat.pos_of_ne_zero (fun h => hm (Fin.ext h)),
      fun hm h => by subst h; simp at hm⟩
  linarith

theorem kuhnSimplex_face_last_in_closedFace (k : ℕ) (π : Equiv.Perm (Fin (k + 1))) :
    Set.range ((kuhnSimplex (k + 1) π).comp (faceMap (Fin.last (k + 1)))) ⊆
      cubeClosedFace (k + 1) (π (Fin.last k)) := by
  rintro _ ⟨t, rfl⟩
  left
  change ∑ m ∈ Finset.univ.filter
      (fun m : Fin (k + 2) => (π.symm (π (Fin.last k))).val < m.val),
      ((faceMap (Fin.last (k + 1)) t).1 m : ℝ) = 0
  simp only [Equiv.symm_apply_apply, Fin.val_last]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_filter] at hm
  have hm_lt := m.isLt
  have hm_gt := hm.2
  have hm_eq : m = Fin.last (k + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
  subst hm_eq
  exact faceMap_apply_self_zero (Fin.last (k + 1)) t

theorem kuhnSimplex_face_interior_swap (k : ℕ) (π : Equiv.Perm (Fin (k + 1)))
    (r : Fin (k + 2)) (hr0 : 0 < r.val) (hr1 : r.val < k + 1) :
    let a : Fin (k + 1) := ⟨r.val - 1, by omega⟩
    let b : Fin (k + 1) := ⟨r.val, by omega⟩
    (kuhnSimplex (k + 1) (π * Equiv.swap a b)).comp (faceMap r) =
      (kuhnSimplex (k + 1) π).comp (faceMap r) := by
  intro a b
  ext t i
  change ∑ m ∈ Finset.univ.filter
      (fun m : Fin (k + 2) => ((π * Equiv.swap a b).symm i).val < m.val),
      ((faceMap r t).1 m : ℝ) =
    ∑ m ∈ Finset.univ.filter
      (fun m : Fin (k + 2) => (π.symm i).val < m.val),
      ((faceMap r t).1 m : ℝ)
  have hsymm : (π * Equiv.swap a b).symm i = Equiv.swap a b (π.symm i) := by
    simp [Equiv.Perm.mul_def]
  rw [hsymm]
  have hzero : ((faceMap r t).1 r : ℝ) = 0 := faceMap_apply_self_zero r t
  have hiff : ∀ m : Fin (k + 2), m ≠ r →
      ((Equiv.swap a b (π.symm i)).val < m.val ↔ (π.symm i).val < m.val) := by
    intro m hmr
    have hmr' : m.val ≠ r.val := fun h => hmr (Fin.ext h)
    by_cases ha : π.symm i = a
    · rw [ha, Equiv.swap_apply_left]
      change r.val < m.val ↔ r.val - 1 < m.val
      omega
    · by_cases hb : π.symm i = b
      · rw [hb, Equiv.swap_apply_right]
        change r.val - 1 < m.val ↔ r.val < m.val
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmr : m = r
  · subst hmr; simp [hzero]
  · simp [hiff m hmr]

theorem sum_kuhnSimplex_coboundary_eq_zero (k : ℕ)
    (ψ : RelFamilyCochain (UnitCube (k + 1)) (cubeClosedFace (k + 1)) k) :
    ∑ π : Equiv.Perm (Fin (k + 1)),
      coboundary (UnitCube (k + 1)) k ψ.1 (kuhnSimplex (k + 1) π) = 0 := by
  change ∑ π : Equiv.Perm (Fin (k + 1)),
    ∑ r : Fin (k + 2), ψ.1 ((kuhnSimplex (k + 1) π).comp (faceMap r)) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    subst hr_eq
    apply Finset.sum_eq_zero; intro π _
    exact ψ.2 (π 0) _ (kuhnSimplex_face_zero_in_closedFace k π)
  · by_cases hr1 : r.val = k + 1
    · have hr_eq : r = Fin.last (k + 1) := Fin.ext hr1
      subst hr_eq
      apply Finset.sum_eq_zero; intro π _
      exact ψ.2 (π (Fin.last k)) _ (kuhnSimplex_face_last_in_closedFace k π)
    · have hr0' : 0 < r.val := Nat.pos_of_ne_zero hr0
      have hr1' : r.val < k + 1 := by omega
      let a : Fin (k + 1) := ⟨r.val - 1, by omega⟩
      let b : Fin (k + 1) := ⟨r.val, by omega⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      refine sum_perm_eq_zero_of_swap_inv hab _ fun π => ?_
      rw [kuhnSimplex_face_interior_swap k π r hr0' hr1']

/-! ### Explicit evaluation of `cubeProdCochain` and cup products on `kuhnSimplex` -/

/-- Order-preserving inclusion `[p] → [d]` sending `j ↦ offset + j`. -/
def shiftSimplexHom (offset p d : ℕ) (h : offset + p ≤ d) :
    SimplexCategory.mk p ⟶ SimplexCategory.mk d :=
  SimplexCategory.mkHom ⟨fun j : Fin (p + 1) => ⟨offset + j.val, by omega⟩,
    fun _ _ hle => Nat.add_le_add_left hle offset⟩

noncomputable def shiftFaceMap (offset p d : ℕ) (h : offset + p ≤ d) :
    C(StdSimplex p, StdSimplex d) :=
  SimplexCategory.toTop.map (shiftSimplexHom offset p d h)

theorem shiftFaceMap_comp_front (offset p d : ℕ) (h : offset + (p + 1) ≤ d) :
    (shiftFaceMap offset (p + 1) d h).comp (frontFaceMap p 1) =
      shiftFaceMap offset p d (by omega) := by
  have hc : frontSimplexHom p 1 ≫ shiftSimplexHom offset (p + 1) d h =
      shiftSimplexHom offset p d (by omega) := by
    ext i; rfl
  apply ContinuousMap.ext; intro t
  change (SimplexCategory.toTop.map (frontSimplexHom p 1) ≫
      SimplexCategory.toTop.map (shiftSimplexHom offset (p + 1) d h)) t =
    SimplexCategory.toTop.map (shiftSimplexHom offset p d (by omega)) t
  rw [← Functor.map_comp, hc]

theorem shiftFaceMap_comp_back (offset p d : ℕ) (h : offset + (p + 1) ≤ d) :
    (shiftFaceMap offset (p + 1) d h).comp (backFaceMap p 1) =
      shiftFaceMap (offset + p) 1 d (by omega) := by
  have hc : backSimplexHom p 1 ≫ shiftSimplexHom offset (p + 1) d h =
      shiftSimplexHom (offset + p) 1 d (by omega) := by
    ext i
    simp [shiftSimplexHom, backSimplexHom, Nat.add_assoc]
  apply ContinuousMap.ext; intro t
  change (SimplexCategory.toTop.map (backSimplexHom p 1) ≫
      SimplexCategory.toTop.map (shiftSimplexHom offset (p + 1) d h)) t =
    SimplexCategory.toTop.map (shiftSimplexHom (offset + p) 1 d (by omega)) t
  rw [← Functor.map_comp, hc]

theorem cubeCoordCochain_kuhn_edge (d : ℕ) (π : Equiv.Perm (Fin d))
    (r : ℕ) (hr : r + 1 ≤ d) (i : Fin d) :
    cubeCoordCochain d i ((kuhnSimplex d π).comp (shiftFaceMap r 1 d hr)) =
      if π ⟨r, by omega⟩ = i then 1 else 0 := by
  rw [cubeCoordCochain_apply]
  have hv1 : shiftFaceMap r 1 d hr (simplexVertex 1 1) = simplexVertex d ⟨r + 1, by omega⟩ :=
    toTop_map_vertex (shiftSimplexHom r 1 d hr) 1
  have hv0 : shiftFaceMap r 1 d hr (simplexVertex 1 0) = simplexVertex d ⟨r, by omega⟩ :=
    toTop_map_vertex (shiftSimplexHom r 1 d hr) 0
  change (if (kuhnSimplex d π (shiftFaceMap r 1 d hr (simplexVertex 1 1)) i : ℝ) < 1 / 4 then 1 else 0) +
    (if (kuhnSimplex d π (shiftFaceMap r 1 d hr (simplexVertex 1 0)) i : ℝ) < 1 / 4 then 1 else 0) = _
  rw [hv1, hv0, kuhnSimplex_vertex_val, kuhnSimplex_vertex_val]
  by_cases h1 : (π.symm i).val < r
  · have h2 : (π.symm i).val < r + 1 := by omega
    have hne : π ⟨r, by omega⟩ ≠ i := by
      intro h; rw [← h, Equiv.symm_apply_apply] at h1; exact Nat.lt_irrefl r h1
    simp only [if_pos h2, if_pos h1, if_neg hne]
    norm_num
  · by_cases h2 : (π.symm i).val < r + 1
    · have hval : (π.symm i).val = r := by omega
      have heq : π.symm i = ⟨r, by omega⟩ := Fin.ext hval
      have heq' : π ⟨r, by omega⟩ = i := by rw [← heq, Equiv.apply_symm_apply]
      simp only [if_pos h2, if_neg h1, if_pos heq']
      norm_num
    · have hne : π ⟨r, by omega⟩ ≠ i := by
        intro h; rw [← h, Equiv.symm_apply_apply] at h2; exact h2 (Nat.lt_succ_self r)
      simp only [if_neg h2, if_neg h1, if_neg hne]
      rw [if_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact CharTwo.add_self_eq_zero 1

theorem cubeProdCochain_kuhn_shift (d : ℕ) (π : Equiv.Perm (Fin d)) :
    ∀ (p : ℕ) (offset : ℕ) (h : offset + p ≤ d) (f : Fin p → Fin d),
      cubeProdCochain d p f ((kuhnSimplex d π).comp (shiftFaceMap offset p d h)) =
        ∏ j : Fin p, (if π ⟨offset + j.val, by omega⟩ = f j then (1 : ZMod 2) else 0)
  | 0, _, _, _ => by simp [cubeProdCochain]
  | p + 1, offset, h, f => by
      change cubeProdCochain d p (fun j => f j.castSucc)
          (((kuhnSimplex d π).comp (shiftFaceMap offset (p + 1) d h)).comp (frontFaceMap p 1)) *
        cubeCoordCochain d (f (Fin.last p))
          (((kuhnSimplex d π).comp (shiftFaceMap offset (p + 1) d h)).comp (backFaceMap p 1)) = _
      rw [ContinuousMap.comp_assoc, shiftFaceMap_comp_front,
        ContinuousMap.comp_assoc, shiftFaceMap_comp_back,
        cubeProdCochain_kuhn_shift d π p offset (by omega) _,
        cubeCoordCochain_kuhn_edge d π (offset + p) (by omega) _,
        Fin.prod_univ_castSucc]
      rfl

theorem sum_kuhn_cubeProdCochain_id (d : ℕ) :
    ∑ π : Equiv.Perm (Fin d), cubeProdCochain d d id (kuhnSimplex d π) = 1 := by
  have hid : shiftFaceMap 0 d d (by omega) = ContinuousMap.id (StdSimplex d) := by
    have hc : shiftSimplexHom 0 d d (by omega) = 𝟙 (SimplexCategory.mk d) := by
      ext i; simp [shiftSimplexHom]
    unfold shiftFaceMap
    rw [hc, SimplexCategory.toTop.map_id]
    rfl
  have heval : ∀ π : Equiv.Perm (Fin d),
      cubeProdCochain d d id (kuhnSimplex d π) = if π = 1 then 1 else 0 := by
    intro π
    have h1 := cubeProdCochain_kuhn_shift d π d 0 (by omega) id
    rw [hid, ContinuousMap.comp_id] at h1
    rw [h1]
    simp only [id_eq]
    by_cases hπ : π = 1
    · subst hπ
      rw [if_pos rfl]
      apply Finset.prod_eq_one; intro j _
      have hj : (⟨0 + j.val, by omega⟩ : Fin d) = j := Fin.ext (zero_add j.val)
      rw [hj]; simp
    · rw [if_neg hπ]
      have hex : ∃ j : Fin d, π j ≠ j := by
        by_contra hall; push_neg at hall
        exact hπ (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hj' : (⟨0 + j.val, by omega⟩ : Fin d) = j := Fin.ext (zero_add j.val)
      rw [hj', if_neg hj]
  simp_rw [heval]
  simp

/-- Pullback of `cubeProdCochain n n id` along `cubeProj1` or `cubeProj2` is itself a `cubeProdCochain`. -/
theorem pullback_cubeCoordCochain_proj1 (n : ℕ) (i : Fin n) :
    cochainPullback (cubeProj1 n) 1 (cubeCoordCochain n i) =
      cubeCoordCochain (n + n) (Fin.castAdd n i) := by
  ext σ
  rfl

theorem pullback_cubeCoordCochain_proj2 (n : ℕ) (i : Fin n) :
    cochainPullback (cubeProj2 n) 1 (cubeCoordCochain n i) =
      cubeCoordCochain (n + n) (Fin.natAdd n i) := by
  ext σ
  rfl

theorem pullback_cubeProdCochain_proj1 (n : ℕ) :
    ∀ (p : ℕ) (f : Fin p → Fin n),
      cochainPullback (cubeProj1 n) p (cubeProdCochain n p f) =
        cubeProdCochain (n + n) p (fun j => Fin.castAdd n (f j))
  | 0, _ => by ext σ; rfl
  | p + 1, f => by
      ext σ
      change cubeProdCochain n p (fun j => f j.castSucc)
            (((cubeProj1 n).comp σ).comp (frontFaceMap p 1)) *
          cubeCoordCochain n (f (Fin.last p))
            (((cubeProj1 n).comp σ).comp (backFaceMap p 1)) =
        cubeProdCochain (n + n) p (fun j => Fin.castAdd n (f j.castSucc))
            (σ.comp (frontFaceMap p 1)) *
          cubeCoordCochain (n + n) (Fin.castAdd n (f (Fin.last p)))
            (σ.comp (backFaceMap p 1))
      have h1 := congrFun (pullback_cubeProdCochain_proj1 n p (fun j => f j.castSucc))
        (σ.comp (frontFaceMap p 1))
      have h2 := congrFun (pullback_cubeCoordCochain_proj1 n (f (Fin.last p)))
        (σ.comp (backFaceMap p 1))
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      exact congrArg₂ (· * ·) h1 h2

theorem pullback_cubeProdCochain_proj2 (n : ℕ) :
    ∀ (p : ℕ) (f : Fin p → Fin n),
      cochainPullback (cubeProj2 n) p (cubeProdCochain n p f) =
        cubeProdCochain (n + n) p (fun j => Fin.natAdd n (f j))
  | 0, _ => by ext σ; rfl
  | p + 1, f => by
      ext σ
      change cubeProdCochain n p (fun j => f j.castSucc)
            (((cubeProj2 n).comp σ).comp (frontFaceMap p 1)) *
          cubeCoordCochain n (f (Fin.last p))
            (((cubeProj2 n).comp σ).comp (backFaceMap p 1)) =
        cubeProdCochain (n + n) p (fun j => Fin.natAdd n (f j.castSucc))
            (σ.comp (frontFaceMap p 1)) *
          cubeCoordCochain (n + n) (Fin.natAdd n (f (Fin.last p)))
            (σ.comp (backFaceMap p 1))
      have h1 := congrFun (pullback_cubeProdCochain_proj2 n p (fun j => f j.castSucc))
        (σ.comp (frontFaceMap p 1))
      have h2 := congrFun (pullback_cubeCoordCochain_proj2 n (f (Fin.last p)))
        (σ.comp (backFaceMap p 1))
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      exact congrArg₂ (· * ·) h1 h2

/-- The half-swap involution on `Fin (n + n)` exchanging the first and second halves. -/
def halfSwapPerm (n : ℕ) : Equiv.Perm (Fin (n + n)) where
  toFun i := if h : i.val < n then ⟨n + i.val, by omega⟩ else ⟨i.val - n, by omega⟩
  invFun i := if h : i.val < n then ⟨n + i.val, by omega⟩ else ⟨i.val - n, by omega⟩
  left_inv i := by
    by_cases h : i.val < n
    · simp only [dif_pos h, dif_neg (show ¬ n + i.val < n by omega)]
      apply Fin.ext; dsimp; omega
    · simp only [dif_neg h, dif_pos (show i.val - n < n by omega)]
      apply Fin.ext; dsimp; omega
  right_inv i := by
    by_cases h : i.val < n
    · simp only [dif_pos h, dif_neg (show ¬ n + i.val < n by omega)]
      apply Fin.ext; dsimp; omega
    · simp only [dif_neg h, dif_pos (show i.val - n < n by omega)]
      apply Fin.ext; dsimp; omega

theorem sum_kuhn_cup_proj2_proj1 (n : ℕ) :
    ∑ π : Equiv.Perm (Fin (n + n)),
      cupCochain n n
        (cochainPullback (cubeProj2 n) n (cubeProdCochain n n id))
        (cochainPullback (cubeProj1 n) n (cubeProdCochain n n id))
        (kuhnSimplex (n + n) π) = 1 := by
  have hfront : frontFaceMap n n = shiftFaceMap 0 n (n + n) (by omega) := by
    have hc : frontSimplexHom n n = shiftSimplexHom 0 n (n + n) (by omega) := by
      ext i; simp [frontSimplexHom, shiftSimplexHom]
    unfold frontFaceMap shiftFaceMap; rw [hc]
  have hback : backFaceMap n n = shiftFaceMap n n (n + n) (by omega) := by
    have hc : backSimplexHom n n = shiftSimplexHom n n (n + n) (by omega) := by
      ext i; simp [backSimplexHom, shiftSimplexHom]
    unfold backFaceMap shiftFaceMap; rw [hc]
  have heval : ∀ π : Equiv.Perm (Fin (n + n)),
      cupCochain n n
        (cochainPullback (cubeProj2 n) n (cubeProdCochain n n id))
        (cochainPullback (cubeProj1 n) n (cubeProdCochain n n id))
        (kuhnSimplex (n + n) π) = if π = halfSwapPerm n then 1 else 0 := by
    intro π
    change cochainPullback (cubeProj2 n) n (cubeProdCochain n n id)
          ((kuhnSimplex (n + n) π).comp (frontFaceMap n n)) *
        cochainPullback (cubeProj1 n) n (cubeProdCochain n n id)
          ((kuhnSimplex (n + n) π).comp (backFaceMap n n)) = _
    rw [pullback_cubeProdCochain_proj2, pullback_cubeProdCochain_proj1, hfront, hback,
      cubeProdCochain_kuhn_shift (n + n) π n 0 (by omega) _,
      cubeProdCochain_kuhn_shift (n + n) π n n (by omega) _]
    simp only [id_eq]
    by_cases hπ : π = halfSwapPerm n
    · subst hπ
      rw [if_pos rfl]
      have hp1 : ∏ j : Fin n,
          (if halfSwapPerm n ⟨0 + j.val, by omega⟩ = Fin.natAdd n j then (1 : ZMod 2) else 0) = 1 := by
        apply Finset.prod_eq_one; intro j _
        rw [if_pos]
        apply Fin.ext
        simp [halfSwapPerm, j.isLt, Nat.add_comm]
      have hp2 : ∏ j : Fin n,
          (if halfSwapPerm n ⟨n + j.val, by omega⟩ = Fin.castAdd n j then (1 : ZMod 2) else 0) = 1 := by
        apply Finset.prod_eq_one; intro j _
        rw [if_pos]
        apply Fin.ext
        simp [halfSwapPerm]
      rw [hp1, hp2, mul_one]
    · rw [if_neg hπ]
      have hex : ∃ i : Fin (n + n), π i ≠ halfSwapPerm n i := by
        by_contra hall; push_neg at hall
        exact hπ (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      by_cases hilt : i.val < n
      · let j : Fin n := ⟨i.val, hilt⟩
        have hzero : ∏ k : Fin n,
            (if π ⟨0 + k.val, by omega⟩ = Fin.natAdd n k then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have h1 : (⟨0 + j.val, by omega⟩ : Fin (n + n)) = i := Fin.ext (by simp [j])
          have h2 : Fin.natAdd n j = halfSwapPerm n i := by
            apply Fin.ext; simp [halfSwapPerm, j, hilt, Nat.add_comm]
          rw [h1, h2, if_neg hi]
        rw [hzero, zero_mul]
      · let j : Fin n := ⟨i.val - n, by omega⟩
        have hzero : ∏ k : Fin n,
            (if π ⟨n + k.val, by omega⟩ = Fin.castAdd n k then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have h1 : (⟨n + j.val, by omega⟩ : Fin (n + n)) = i := Fin.ext (by dsimp [j]; omega)
          have h2 : Fin.castAdd n j = halfSwapPerm n i := by
            apply Fin.ext; simp [halfSwapPerm, j, hilt]
          rw [h1, h2, if_neg hi]
        rw [hzero, mul_zero]
  simp_rw [heval]
  simp

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup
