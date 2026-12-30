import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PrismContract

/-!
# Simplex Boundary and Radial Retraction

Provides `simplexBoundary`, `PairCompress`, `faceMap`/`faceUnmap` coordinate lemmas,
`minCoord`, the radial retraction `radialRetract : I × Δ^{k+1} → ({0} × Δ^{k+1}) ∪ (I × ∂Δ^{k+1})`,
and the simplicial face-commutation helper `face_face_comm_aux`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology

noncomputable section

/-- Boundary of `StdSimplex (k + 1)`: points where at least one barycentric coordinate vanishes. -/
def simplexBoundary (k : ℕ) : Set (StdSimplex (k + 1)) :=
  {u | ∃ i : Fin (k + 2), u.1 i = 0}

/-- Pair compression property up to dimension `N`. -/
structure PairCompress (Z : Type) [TopologicalSpace Z] (A : Set Z) (N : ℕ) : Prop where
  compress_zero : ∀ z : Z, ∃ γ : C(unitInterval, Z), γ 0 = z ∧ γ 1 ∈ A
  compress_succ : ∀ (k : ℕ), k + 1 ≤ N →
    ∀ (σ : SingSimplex Z (k + 1)),
      (∀ u ∈ simplexBoundary k, σ u ∈ A) →
      ∃ H : C(unitInterval × StdSimplex (k + 1), Z),
        (∀ u, H (0, u) = σ u) ∧
        (∀ u, H (1, u) ∈ A) ∧
        (∀ t u, u ∈ simplexBoundary k → H (t, u) = σ u)

lemma faceMap_apply_coord {k : ℕ} (i : Fin (k + 2)) (v : StdSimplex k) (j : Fin (k + 2)) :
    (faceMap i v).1 j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => i.succAbove a = j), v.1 a := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) v).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

lemma faceMap_apply_self {k : ℕ} (i : Fin (k + 2)) (v : StdSimplex k) :
    (faceMap i v).1 i = 0 := by
  rw [faceMap_apply_coord]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_filter] at ha
  exact absurd ha.2 (Fin.succAbove_ne i a)

lemma faceMap_apply_succAbove {k : ℕ} (i : Fin (k + 2)) (v : StdSimplex k)
    (a : Fin (k + 1)) :
    (faceMap i v).1 (i.succAbove a) = v.1 a := by
  rw [faceMap_apply_coord]
  have hf : Finset.univ.filter (fun b : Fin (k + 1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.succAbove_right_injective h, fun h => h ▸ rfl⟩
  rw [hf, Finset.sum_singleton]

lemma faceMap_mem_boundary {k : ℕ} (i : Fin (k + 2)) (v : StdSimplex k) :
    faceMap i v ∈ simplexBoundary k :=
  ⟨i, faceMap_apply_self i v⟩

lemma faceMap_injective {k : ℕ} (i : Fin (k + 2)) :
    Function.Injective (faceMap i : StdSimplex k → StdSimplex (k + 1)) := by
  intro v₁ v₂ h
  apply Subtype.ext; funext a
  have := congrArg (fun u : StdSimplex (k + 1) => u.1 (i.succAbove a)) h
  simpa [faceMap_apply_succAbove] using this

def faceUnmap {k : ℕ} (i : Fin (k + 2)) (u : StdSimplex (k + 1)) (hu : u.1 i = 0) :
    StdSimplex k :=
  ⟨fun a => u.1 (i.succAbove a), by
    have hsum := Fin.sum_univ_succAbove (fun j => u.1 j) i
    rw [hu, zero_add] at hsum
    exact hsum.symm.trans u.2⟩

lemma faceMap_faceUnmap {k : ℕ} (i : Fin (k + 2)) (u : StdSimplex (k + 1))
    (hu : u.1 i = 0) :
    faceMap i (faceUnmap i u hu) = u := by
  apply Subtype.ext; funext j
  by_cases hj : j = i
  · subst hj; rw [faceMap_apply_self, hu]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
    exact faceMap_apply_succAbove i _ a

lemma faceUnmap_faceMap {k : ℕ} (i : Fin (k + 2)) (v : StdSimplex k) :
    faceUnmap i (faceMap i v) (faceMap_apply_self i v) = v :=
  faceMap_injective i (faceMap_faceUnmap i _ _)

lemma continuous_faceUnmap {k : ℕ} (i : Fin (k + 2)) :
    Continuous (fun p : {u : StdSimplex (k + 1) // u.1 i = 0} => faceUnmap i p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a => ?_
  exact (continuous_apply (i.succAbove a)).comp (continuous_subtype_val.comp continuous_subtype_val)

def minCoord {k : ℕ} (u : StdSimplex (k + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 2) => (u.1 i : ℝ))

lemma minCoord_le {k : ℕ} (u : StdSimplex (k + 1)) (i : Fin (k + 2)) :
    minCoord u ≤ (u.1 i : ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma minCoord_nonneg {k : ℕ} (u : StdSimplex (k + 1)) : 0 ≤ minCoord u := by
  unfold minCoord
  rw [Finset.le_inf'_iff]
  exact fun i _ => NNReal.coe_nonneg (u.1 i)

lemma exists_eq_minCoord {k : ℕ} (u : StdSimplex (k + 1)) :
    ∃ i : Fin (k + 2), (u.1 i : ℝ) = minCoord u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (k + 2) => (u.1 i : ℝ))
  exact ⟨i, hi.symm⟩

lemma minCoord_mul_le_one {k : ℕ} (u : StdSimplex (k + 1)) :
    ((k + 2 : ℕ) : ℝ) * minCoord u ≤ 1 := by
  have h1 : ∑ _i : Fin (k + 2), minCoord u ≤ ∑ i : Fin (k + 2), (u.1 i : ℝ) :=
    Finset.sum_le_sum fun i _ => minCoord_le u i
  have h2 : (∑ i : Fin (k + 2), (u.1 i : ℝ)) = 1 := by exact_mod_cast u.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  linarith

lemma minCoord_le_half {k : ℕ} (u : StdSimplex (k + 1)) : minCoord u ≤ 1 / 2 := by
  have h := minCoord_mul_le_one u
  have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hm : 0 ≤ minCoord u := minCoord_nonneg u
  nlinarith

lemma minCoord_eq_zero_iff {k : ℕ} (u : StdSimplex (k + 1)) :
    minCoord u = 0 ↔ u ∈ simplexBoundary k := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minCoord u
    exact ⟨i, by exact_mod_cast hi.trans h⟩
  · rintro ⟨i, hi⟩
    have h1 : minCoord u ≤ 0 := by simpa [hi] using minCoord_le u i
    linarith [minCoord_nonneg u]

lemma continuous_minCoord (k : ℕ) : Continuous (minCoord (k := k)) := by
  unfold minCoord
  have h : ∀ (s : Finset (Fin (k + 2))) (hs : s.Nonempty),
      Continuous (fun u : StdSimplex (k + 1) => s.inf' hs (fun i => (u.1 i : ℝ))) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (s := s) (hs := hs)
      (p := fun s hs => Continuous (fun u : StdSimplex (k + 1) => s.inf' hs (fun i => (u.1 i : ℝ))))
      ?_ ?_
    · intro i
      simp only [Finset.inf'_singleton]
      exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
    · intro i s hi hs ih
      have heq : (fun u : StdSimplex (k + 1) =>
          (s.cons i hi).inf' ⟨i, Finset.mem_cons_self i s⟩ (fun j => (u.1 j : ℝ))) =
          fun u => min (u.1 i : ℝ) (s.inf' hs (fun j => (u.1 j : ℝ))) := by
        funext u; exact Finset.inf'_cons (H := hs) (f := fun j => (u.1 j : ℝ))
      rw [heq]
      exact (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)).min ih
  exact h Finset.univ Finset.univ_nonempty

/-! ### Radial retraction of `I × Δ^{k+1}` onto `({0} × Δ^{k+1}) ∪ (I × ∂Δ^{k+1})` -/

private def retractLam {k : ℕ} (p : unitInterval × StdSimplex (k + 1)) : ℝ :=
  max (1 - (p.1 : ℝ) / 2) (1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2)

private lemma retractLam_ge_half {k : ℕ} (p : unitInterval × StdSimplex (k + 1)) :
    (1 : ℝ) / 2 ≤ retractLam p :=
  le_trans (by linarith [p.1.2.2]) (le_max_left _ _)

private lemma retractLam_pos {k : ℕ} (p : unitInterval × StdSimplex (k + 1)) :
    0 < retractLam p :=
  lt_of_lt_of_le (by norm_num) (retractLam_ge_half p)

private lemma retractLam_le_one {k : ℕ} (p : unitInterval × StdSimplex (k + 1)) :
    retractLam p ≤ 1 := by
  have ht : 0 ≤ (p.1 : ℝ) := p.1.2.1
  have hm : 0 ≤ minCoord p.2 := minCoord_nonneg p.2
  have hk : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
  exact max_le (by linarith) (by nlinarith)

private lemma continuous_retractLam (k : ℕ) : Continuous (retractLam (k := k)) :=
  (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
    (continuous_const.sub (continuous_const.mul ((continuous_minCoord k).comp continuous_snd)))

def radialRetract {k : ℕ} :
    C(unitInterval × StdSimplex (k + 1), unitInterval × StdSimplex (k + 1)) where
  toFun p :=
    (⟨2 - (2 - (p.1 : ℝ)) / retractLam p, by
      have hlam : 0 < retractLam p := retractLam_pos p
      have h1 : 1 - (p.1 : ℝ) / 2 ≤ retractLam p := le_max_left _ _
      have h2 : retractLam p ≤ 1 := retractLam_le_one p
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      constructor
      · rw [sub_nonneg, div_le_iff₀ hlam]; linarith
      · have hge : 2 - (p.1 : ℝ) ≤ (2 - (p.1 : ℝ)) / retractLam p := by
          rw [le_div_iff₀ hlam]; nlinarith
        linarith⟩,
    ⟨fun i => ⟨(1 : ℝ) / ((k + 2 : ℕ) : ℝ) +
        ((p.2.1 i : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) / retractLam p, by
      have hlam : 0 < retractLam p := retractLam_pos p
      have hk : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hm : 1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2 ≤ retractLam p := le_max_right _ _
      have hi : minCoord p.2 ≤ (p.2.1 i : ℝ) := minCoord_le p.2 i
      have hmul : 1 - ((k + 2 : ℕ) : ℝ) * (p.2.1 i : ℝ) ≤ retractLam p := by nlinarith
      rw [← mul_le_mul_iff_of_pos_right hlam]
      have : (1 / ((k + 2 : ℕ) : ℝ) + ((p.2.1 i : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) / retractLam p) *
          retractLam p = retractLam p / ((k + 2 : ℕ) : ℝ) + (p.2.1 i : ℝ) -
          1 / ((k + 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hlam, ne_of_gt hk]; ring
      rw [zero_mul, this, ← mul_le_mul_iff_of_pos_right hk]
      have h3 : (retractLam p / ((k + 2 : ℕ) : ℝ) + (p.2.1 i : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) *
          ((k + 2 : ℕ) : ℝ) = retractLam p + ((k + 2 : ℕ) : ℝ) * (p.2.1 i : ℝ) - 1 := by
        field_simp [ne_of_gt hk]; ring
      rw [zero_mul, h3]; linarith⟩, by
      apply NNReal.coe_injective
      rw [NNReal.coe_sum, NNReal.coe_one]
      change (∑ i : Fin (k + 2),
        ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) +
          ((p.2.1 i : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) / retractLam p)) = 1
      have hsum : (∑ i : Fin (k + 2), (p.2.1 i : ℝ)) = 1 := by exact_mod_cast p.2.2
      have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib, hsum]
      rw [mul_one_div_cancel hk, sub_self, zero_div, add_zero]⟩)
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.sub ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).div
        (continuous_retractLam k) (fun p => ne_of_gt (retractLam_pos p)))
    · refine Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _
      exact continuous_const.add (((NNReal.continuous_coe.comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).sub
        continuous_const).div (continuous_retractLam k) (fun p => ne_of_gt (retractLam_pos p)))

lemma radialRetract_mem_J {k : ℕ} (p : unitInterval × StdSimplex (k + 1)) :
    (radialRetract p).1 = 0 ∨ (radialRetract p).2 ∈ simplexBoundary k := by
  by_cases h : 1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2 ≤ 1 - (p.1 : ℝ) / 2
  · left
    apply Subtype.ext
    have hlam : retractLam p = 1 - (p.1 : ℝ) / 2 := max_eq_left h
    change 2 - (2 - (p.1 : ℝ)) / retractLam p = 0
    have h2t : (2 - (p.1 : ℝ)) ≠ 0 := by linarith [p.1.2.2]
    have hdiv : (2 - (p.1 : ℝ)) / (1 - (p.1 : ℝ) / 2) = 2 := by
      rw [div_eq_iff (by linarith [p.1.2.2])]; ring
    rw [hlam, hdiv, sub_self]
  · right
    have hlam : retractLam p = 1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2 :=
      max_eq_right (le_of_not_ge h)
    obtain ⟨i, hi⟩ := exists_eq_minCoord p.2
    refine ⟨i, ?_⟩
    apply NNReal.coe_injective
    change 1 / ((k + 2 : ℕ) : ℝ) + ((p.2.1 i : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) / retractLam p = 0
    have hpos' : 1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2 ≠ 0 := by
      rw [← hlam]; exact ne_of_gt (retractLam_pos p)
    have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hi, hlam]
    have hnum : minCoord p.2 - 1 / ((k + 2 : ℕ) : ℝ) =
        -(1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2) / ((k + 2 : ℕ) : ℝ) := by
      field_simp [hk]; ring
    rw [hnum, div_div, mul_comm ((k + 2 : ℕ) : ℝ) (1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2),
      ← div_div, neg_div, div_self hpos', neg_div, add_neg_cancel]

lemma radialRetract_eq_self {k : ℕ} (p : unitInterval × StdSimplex (k + 1))
    (hp : p.1 = 0 ∨ p.2 ∈ simplexBoundary k) :
    radialRetract p = p := by
  have hlam : retractLam p = 1 := by
    apply le_antisymm (retractLam_le_one p)
    rcases hp with h0 | hb
    · have : 1 - (p.1 : ℝ) / 2 = 1 := by simp [h0]
      exact this ▸ le_max_left _ _
    · have hm : minCoord p.2 = 0 := (minCoord_eq_zero_iff p.2).mpr hb
      have : 1 - ((k + 2 : ℕ) : ℝ) * minCoord p.2 = 1 := by simp [hm]
      exact this ▸ le_max_right _ _
  ext
  · change 2 - (2 - (p.1 : ℝ)) / retractLam p = (p.1 : ℝ)
    rw [hlam, div_one]; ring
  · rename_i i
    change 1 / ((k + 2 : ℕ) : ℝ) + ((p.2.1 i : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) / retractLam p =
      (p.2.1 i : ℝ)
    rw [hlam, div_one]; ring

lemma face_face_comm_aux {m : ℕ} {i j : Fin (m + 3)} (hij : i.1 < j.1) :
    ∃ (i' j' : Fin (m + 2)),
      (faceMap i).comp (faceMap j') = (faceMap j).comp (faceMap i') ∧
      i.succAbove j' = j ∧ j.succAbove i' = i := by
  let j' : Fin (m + 2) := j.pred (by intro h0; rw [h0] at hij; simp at hij)
  let i' : Fin (m + 2) := ⟨i.1, by omega⟩
  refine ⟨i', j', ?_, ?_, ?_⟩
  · have hcomp : SimplexCategory.δ j' ≫ SimplexCategory.δ i =
        SimplexCategory.δ i' ≫ SimplexCategory.δ j := by
      ext a
      have hsucc : ∀ {r : ℕ} (x : Fin (r + 2)) (y : Fin (r + 1)),
          (x.succAbove y : ℕ) = if y.1 < x.1 then y.1 else y.1 + 1 := fun x y => by
        by_cases h : y.1 < x.1
        · rw [Fin.succAbove_of_castSucc_lt x y h, if_pos h]; rfl
        · rw [Fin.succAbove_of_le_castSucc x y (Nat.le_of_not_lt h), if_neg h]; rfl
      change (i.succAbove (j'.succAbove a) : ℕ) = (j.succAbove (i'.succAbove a) : ℕ)
      simp only [hsucc, i', j', Fin.coe_pred]
      split_ifs <;> omega
    refine ContinuousMap.ext fun t => ?_
    have hmap := congrArg (fun f => SimplexCategory.toTop.map f t) hcomp
    simpa only [Functor.map_comp, TopCat.coe_comp, Function.comp_apply, faceMap,
      ContinuousMap.comp_apply] using hmap
  · apply Fin.ext
    rw [Fin.succAbove_of_le_castSucc i j' (by
      show i.1 ≤ (j'.castSucc : ℕ); simp [j']; omega)]
    simp [j']
  · apply Fin.ext
    rw [Fin.succAbove_of_castSucc_lt j i' (by simp [i']; exact hij)]
    rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
