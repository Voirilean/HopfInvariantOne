import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle

/-!
# Alexander–Whitney Cross-Product Pairing on `ezShuffle`

Proves exact orthogonality of the Alexander–Whitney cross product on normalized cocycles against
the mod 2 Eilenberg–Zilber shuffle map `ezShuffle`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZPairing

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle

/-- The canonical "all-false-then-all-true" `(p, q)`-shuffle. -/
def canonShuffle (p q : ℕ) : Shuffle p q :=
  ⟨fun i => decide (p ≤ i.1), by
    have hset : Finset.univ.filter (fun i : Fin (p + q) => decide (p ≤ i.1) = false) =
        Finset.univ.filter (fun i : Fin (p + q) => i.1 < p) := by
      ext i; simp [Nat.not_le]
    rw [hset]
    have hbij : (Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)).card = (Finset.range p).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]⟩

lemma front_comp_canonShuffle (p q : ℕ) :
    frontSimplexHom p q ≫ shufHomX (canonShuffle p q) = 𝟙 (SimplexCategory.mk p) := by
  apply SimplexCategory.Hom.ext; ext i
  have hi : i.1 < p + 1 := i.2
  change shufCount (canonShuffle p q).1 false ⟨i.1, by omega⟩ = i.1
  have hset : Finset.univ.filter (fun j : Fin (p + q) => j.1 < i.1 ∧ (canonShuffle p q).1 j = false) =
      Finset.univ.filter (fun j : Fin (p + q) => j.1 < i.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonShuffle, decide_eq_false_iff_not,
      not_le, and_iff_left_iff_imp]
    intro hlt; omega
  rw [shufCount, hset]
  have hbij : (Finset.univ.filter (fun j : Fin (p + q) => j.1 < i.1)).card = (Finset.range i.1).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  rw [hbij, Finset.card_range]

lemma back_comp_canonShuffle (p q : ℕ) :
    backSimplexHom p q ≫ shufHomY (canonShuffle p q) = 𝟙 (SimplexCategory.mk q) := by
  apply SimplexCategory.Hom.ext; ext j
  have hj : j.1 < q + 1 := j.2
  change shufCount (canonShuffle p q).1 true ⟨p + j.1, by omega⟩ = j.1
  have hset : Finset.univ.filter (fun i : Fin (p + q) => i.1 < p + j.1 ∧ (canonShuffle p q).1 i = true) =
      Finset.univ.filter (fun i : Fin (p + q) => p ≤ i.1 ∧ i.1 < p + j.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonShuffle, decide_eq_true_eq]
    tauto
  rw [shufCount, hset]
  have hbij : (Finset.univ.filter (fun i : Fin (p + q) => p ≤ i.1 ∧ i.1 < p + j.1)).card =
      (Finset.range j.1).card := by
    refine Finset.card_bij (fun i _ => i.1 - p) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp only
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      change i₁.1 - p = i₂.1 - p at h
      exact Fin.ext (by omega)
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨p + k, by omega⟩, by simp; omega, by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

lemma exists_true_lt_of_ne_canon {p q : ℕ} (π : Shuffle p q) (hne : π ≠ canonShuffle p q) :
    ∃ k : Fin (p + q), k.1 < p ∧ π.1 k = true := by
  by_contra hall
  push_neg at hall
  have hlt : ∀ k : Fin (p + q), k.1 < p → π.1 k = false := by
    intro k hk
    cases h : π.1 k with
    | false => rfl
    | true => exact absurd h (hall k hk)
  have hsub : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) ⊆
      Finset.univ.filter (fun k : Fin (p + q) => π.1 k = false) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hlt k hk
  have hcard : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < p)).card = p := by
    have hbij : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < p)).card = (Finset.range p).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  have heq : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) =
      Finset.univ.filter (fun k : Fin (p + q) => π.1 k = false) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [π.2, hcard])
  apply hne
  apply Subtype.ext; ext k
  change π.1 k = decide (p ≤ k.1)
  by_cases hk : k.1 < p
  · rw [hlt k hk]; simp [Nat.not_le.mpr hk]
  · have hmem : k ∉ Finset.univ.filter (fun j : Fin (p + q) => π.1 j = false) := by
      rw [← heq]; simp [hk]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h : π.1 k with
    | false => exact absurd h hmem
    | true => simp [Nat.le_of_not_lt hk]

private lemma factor_through_sigma_eq {n m : ℕ}
    (f : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (j : Fin (n + 1))
    (hj : f.toOrderHom j.castSucc = f.toOrderHom j.succ) :
    SimplexCategory.σ j ≫ (SimplexCategory.δ j.castSucc ≫ f) = f := by
  apply SimplexCategory.Hom.ext; ext i
  change (f.toOrderHom (j.castSucc.succAbove (j.predAbove i))).1 = (f.toOrderHom i).1
  by_cases hi : i = j.castSucc
  · subst hi
    have h1 : j.castSucc.succAbove (j.predAbove j.castSucc) = j.succ := by
      apply Fin.ext
      simp [Fin.predAbove, Fin.succAbove]
    rw [h1, hj]
  · have h1 : j.castSucc.succAbove (j.predAbove i) = i := by
      apply Fin.ext
      by_cases hlt : i < j.castSucc
      · have hlt' : i.1 < j.1 := hlt
        have hp : (j.predAbove i).1 = i.1 := by
          simp only [Fin.predAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc]
          split_ifs <;> simp <;> omega
        simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hp, hlt']
      · have hgt : j.1 < i.1 := by
          have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
          have hle : j.1 ≤ i.1 := not_lt.mp hlt
          omega
        have hnotlt2 : ¬ (i.1 < j.1 + 1) → (j.predAbove i).1 = i.1 - 1 := by
          intro h
          simp only [Fin.predAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc]
          split_ifs <;> simp <;> omega
        by_cases heq : i.1 = j.1 + 1
        · have hi' : i = j.succ := Fin.ext heq
          subst hi'
          simp [Fin.predAbove, Fin.succAbove]
        · have hp : (j.predAbove i).1 = i.1 - 1 := hnotlt2 (by omega)
          simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc, hp]
          split_ifs with h
          · omega
          · simp [Fin.val_succ]; omega
    rw [h1]

/-- Cross-product cochain evaluation on `ezShuffle` for normalized cocycles. -/
theorem evalCochain_crossProd_ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p' q' : ℕ} (hpq : p' + q' = p + q)
    (φ : SingCochain X p')
    (hφ : ∀ (m : ℕ) (α : SimplexCategory.mk p' ⟶ SimplexCategory.mk m) (σ : SingSimplex X m),
      m < p' → φ (σ.comp (SimplexCategory.toTop.map α)) = 0)
    (ψ : SingCochain Y q')
    (hψ : ∀ (m : ℕ) (α : SimplexCategory.mk q' ⟶ SimplexCategory.mk m) (τ : SingSimplex Y m),
      m < q' → ψ (τ.comp (SimplexCategory.toTop.map α)) = 0)
    (c₁ : SingChain X p) (c₂ : SingChain Y q) :
    evalCochain (p + q)
      (cochainCast hpq (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ)
        (cochainPullback ContinuousMap.snd q' ψ)))
      (ezShuffle p q c₁ c₂) =
    if h : p' = p then
      evalCochain p (cochainCast h φ) c₁ * evalCochain q (cochainCast (by omega : q' = q) ψ) c₂
    else 0 := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
    split_ifs <;> ring
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb =>
      simp only [map_add, ha, hb]
      split_ifs <;> ring
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by
        ext s; by_cases h : σ = s <;> simp [h]
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by
        ext s; by_cases h : τ = s <;> simp [h]
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, ezShuffle_single_single, map_sum]
      have hterm :
          (∑ π : Shuffle p q,
            evalCochain (p + q)
              (cochainCast hpq (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ)
                (cochainPullback ContinuousMap.snd q' ψ)))
              (Finsupp.single (shufSimplex π σ τ) 1)) =
          if h : p' = p then
            (cochainCast h φ) σ * (cochainCast (by omega : q' = q) ψ) τ
          else 0 := by
        by_cases hp : p' = p
        · rcases hp with rfl
          have hq : q' = q := by omega
          rcases hq with rfl
          simp only [↓reduceDIte, cochainCast, LinearEquiv.refl_apply, evalCochain_single]
          rw [Finset.sum_eq_single (canonShuffle p' q')]
          · simp only [cupCochain, LinearMap.coe_mk, AddHom.coe_mk, cochainPullback, shufSimplex]
            have hL :
                (ContinuousMap.fst.comp
                  (((σ.comp (SimplexCategory.toTop.map (shufHomX (canonShuffle p' q')))).prodMk
                    (τ.comp (SimplexCategory.toTop.map (shufHomY (canonShuffle p' q'))))).comp
                    (frontFaceMap p' q'))) = σ := by
              ext t
              have hcomp :
                  SimplexCategory.toTop.map (frontSimplexHom p' q') ≫
                    SimplexCategory.toTop.map (shufHomX (canonShuffle p' q')) = 𝟙 _ := by
                rw [← SimplexCategory.toTop.map_comp, front_comp_canonShuffle,
                  SimplexCategory.toTop.map_id]
              change σ ((SimplexCategory.toTop.map (frontSimplexHom p' q') ≫
                SimplexCategory.toTop.map (shufHomX (canonShuffle p' q'))) t) = σ t
              rw [hcomp]; rfl
            have hR :
                (ContinuousMap.snd.comp
                  (((σ.comp (SimplexCategory.toTop.map (shufHomX (canonShuffle p' q')))).prodMk
                    (τ.comp (SimplexCategory.toTop.map (shufHomY (canonShuffle p' q'))))).comp
                    (backFaceMap p' q'))) = τ := by
              ext t
              have hcomp :
                  SimplexCategory.toTop.map (backSimplexHom p' q') ≫
                    SimplexCategory.toTop.map (shufHomY (canonShuffle p' q')) = 𝟙 _ := by
                rw [← SimplexCategory.toTop.map_comp, back_comp_canonShuffle,
                  SimplexCategory.toTop.map_id]
              change τ ((SimplexCategory.toTop.map (backSimplexHom p' q') ≫
                SimplexCategory.toTop.map (shufHomY (canonShuffle p' q'))) t) = τ t
              rw [hcomp]; rfl
            rw [hL, hR]
          · intro π _ hne
            obtain ⟨k, hkp, hkt⟩ := exists_true_lt_of_ne_canon π hne
            simp only [cupCochain, LinearMap.coe_mk, AddHom.coe_mk, cochainPullback, shufSimplex]
            have hcomp :
                (ContinuousMap.fst.comp
                  (((σ.comp (SimplexCategory.toTop.map (shufHomX π))).prodMk
                    (τ.comp (SimplexCategory.toTop.map (shufHomY π)))).comp
                    (frontFaceMap p' q'))) =
                σ.comp (SimplexCategory.toTop.map (frontSimplexHom p' q' ≫ shufHomX π)) := by
              ext t
              change σ ((SimplexCategory.toTop.map (shufHomX π))
                ((SimplexCategory.toTop.map (frontSimplexHom p' q')) t)) =
                σ ((SimplexCategory.toTop.map (frontSimplexHom p' q' ≫ shufHomX π)) t)
              rw [SimplexCategory.toTop.map_comp]; rfl
            rw [hcomp]
            cases p' with
            | zero => omega
            | succ p0 =>
              let j : Fin (p0 + 1) := ⟨k.1, by omega⟩
              have hj : (frontSimplexHom (p0 + 1) q' ≫ shufHomX π).toOrderHom j.castSucc =
                  (frontSimplexHom (p0 + 1) q' ≫ shufHomX π).toOrderHom j.succ := by
                apply Fin.ext
                change shufCount π.1 false ⟨k.1, by omega⟩ = shufCount π.1 false ⟨k.1 + 1, by omega⟩
                have := shufCount_succ π.1 false k
                simp only [hkt, Bool.true_eq_false, ↓reduceIte, add_zero] at this
                exact this.symm
              rw [← factor_through_sigma_eq (frontSimplexHom (p0 + 1) q' ≫ shufHomX π) j hj,
                SimplexCategory.toTop.map_comp]
              have hdeg :
                  φ (σ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j) ≫
                    SimplexCategory.toTop.map (SimplexCategory.δ j.castSucc ≫
                      (frontSimplexHom (p0 + 1) q' ≫ shufHomX π)))) = 0 := by
                change φ (σ.comp ((SimplexCategory.toTop.map (SimplexCategory.δ j.castSucc ≫
                    (frontSimplexHom (p0 + 1) q' ≫ shufHomX π))).comp
                  (SimplexCategory.toTop.map (SimplexCategory.σ j)))) = 0
                rw [← ContinuousMap.comp_assoc]
                exact hφ p0 (SimplexCategory.σ j) _ (Nat.lt_succ_self p0)
              rw [hdeg, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hp, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro π _
          rw [evalCochain_single, cochainCast_apply]
          simp only [cupCochain, LinearMap.coe_mk, AddHom.coe_mk, cochainPullback, shufSimplex]
          by_cases hgt : p < p'
          · have hL :
                (ContinuousMap.fst.comp
                  ((((σ.comp (SimplexCategory.toTop.map (shufHomX π))).prodMk
                    (τ.comp (SimplexCategory.toTop.map (shufHomY π)))).comp
                    (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hpq)))).comp
                    (frontFaceMap p' q'))) =
                σ.comp (SimplexCategory.toTop.map
                  (frontSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hpq) ≫ shufHomX π)) := by
              ext t
              change σ ((SimplexCategory.toTop.map (shufHomX π))
                ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hpq)))
                  ((SimplexCategory.toTop.map (frontSimplexHom p' q')) t))) =
                σ ((SimplexCategory.toTop.map
                  (frontSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hpq) ≫ shufHomX π)) t)
              rw [SimplexCategory.toTop.map_comp, SimplexCategory.toTop.map_comp]; rfl
            rw [hL, hφ p _ σ hgt, zero_mul]
          · have hqgt : q < q' := by omega
            have hR :
                (ContinuousMap.snd.comp
                  ((((σ.comp (SimplexCategory.toTop.map (shufHomX π))).prodMk
                    (τ.comp (SimplexCategory.toTop.map (shufHomY π)))).comp
                    (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hpq)))).comp
                    (backFaceMap p' q'))) =
                τ.comp (SimplexCategory.toTop.map
                  (backSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hpq) ≫ shufHomY π)) := by
              ext t
              change τ ((SimplexCategory.toTop.map (shufHomY π))
                ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hpq)))
                  ((SimplexCategory.toTop.map (backSimplexHom p' q')) t))) =
                τ ((SimplexCategory.toTop.map
                  (backSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hpq) ≫ shufHomY π)) t)
              rw [SimplexCategory.toTop.map_comp, SimplexCategory.toTop.map_comp]; rfl
            rw [hR, hψ q _ τ hqgt, mul_zero]
      rw [hterm]
      split_ifs <;> simp [smul_eq_mul] <;> ring

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZPairing
