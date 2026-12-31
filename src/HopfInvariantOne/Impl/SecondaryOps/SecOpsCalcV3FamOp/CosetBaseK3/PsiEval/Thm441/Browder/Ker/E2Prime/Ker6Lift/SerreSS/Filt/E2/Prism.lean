import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

/-!
# Simplicial Prism Fiber-Constancy for `emPathPullbackProj φ`

Proves that any `m`-cochain `w ∈ skelFilt (emPathPullbackProj φ) m m` whose coboundary vanishes on
`(m + 1)`-simplices with degenerate base projection is constant on fibers of `emPathPullbackProj φ`,
and hence factors through `emPathPullbackProj φ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

private def stepHom (m r : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.mkHom
    ⟨fun j => if j.1 < r then 0 else 1, fun a b hab => by
      change (if a.1 < r then (0 : Fin 2) else 1) ≤ (if b.1 < r then 0 else 1)
      by_cases ha : a.1 < r
      · by_cases hb : b.1 < r <;> simp [ha, hb]
      · have hb : ¬ b.1 < r := fun hb => ha (lt_of_le_of_lt hab hb)
        simp [ha, hb]⟩

private lemma stepHom_zero (m : ℕ) : stepHom m 0 = const1Hom m := by
  apply SimplexCategory.Hom.ext; ext j; simp [stepHom, const1Hom]

private lemma stepHom_top (m : ℕ) : stepHom m (m + 1) = const0Hom m := by
  apply SimplexCategory.Hom.ext; ext j
  have hj : j.1 < m + 1 := j.2
  simp [stepHom, const0Hom, hj]

private lemma delta_castSucc_comp_shufI (m : ℕ) (k : Fin (m + 1)) :
    SimplexCategory.δ k.castSucc ≫ shufI m k = stepHom m k.1 := by
  apply SimplexCategory.Hom.ext; ext j
  change (if (k.castSucc.succAbove j).1 ≤ k.1 then (0 : Fin 2) else 1).1 =
    (if j.1 < k.1 then (0 : Fin 2) else 1).1
  by_cases hj : j.1 < k.1
  · have hlt : j.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hj
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos hj, if_pos (by simp; omega)]
  · have hle : k.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr (Nat.le_of_not_lt hj)
    rw [Fin.succAbove_of_le_castSucc _ _ hle, if_neg hj, if_neg (by simp; omega)]

private lemma delta_succ_comp_shufI (m : ℕ) (k : Fin (m + 1)) :
    SimplexCategory.δ k.succ ≫ shufI m k = stepHom m (k.1 + 1) := by
  apply SimplexCategory.Hom.ext; ext j
  change (if (k.succ.succAbove j).1 ≤ k.1 then (0 : Fin 2) else 1).1 =
    (if j.1 < k.1 + 1 then (0 : Fin 2) else 1).1
  by_cases hj : j.1 < k.1 + 1
  · have hlt : j.castSucc < k.succ := by show j.1 < k.1 + 1; exact hj
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos hj, if_pos (by simp; omega)]
  · have hle : k.succ ≤ j.castSucc := by show k.1 + 1 ≤ j.1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, if_neg hj, if_neg (by simp; omega)]

private lemma telescoping_sum_zmod2 (f : ℕ → ZMod 2) :
    ∀ r : ℕ, ∑ k : Fin r, (f k.1 + f (k.1 + 1)) = f 0 + f r
  | 0 => by simp [CharTwo.add_self_eq_zero]
  | r + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [telescoping_sum_zmod2 f r]
    have : f 0 + f r + (f r + f (r + 1)) = f 0 + (f r + f r) + f (r + 1) := by ring
    rw [this, CharTwo.add_self_eq_zero, add_zero]

private def prismB {m d : ℕ} (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathSimpSet 1).obj d :=
  ⟨fun β => if ∀ i : Fin 2, ε.toOrderHom (β.toOrderHom i) = 1 then b.1 (β ≫ α) else 0,
   fun β hβ => by
     dsimp only
     rw [b.2 (β ≫ α) (fun hinj => hβ (Function.Injective.of_comp hinj))]
     split_ifs <;> rfl⟩

private lemma map_prismB {m d d' : ℕ} (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (f : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) :
    (emPathSimpSet 1).map f (prismB b α ε) = prismB b (f ≫ α) (f ≫ ε) := by
  apply Subtype.ext; funext β
  change (if ∀ i : Fin 2, ε.toOrderHom ((β ≫ f).toOrderHom i) = 1
      then b.1 ((β ≫ f) ≫ α) else 0) =
    (if ∀ i : Fin 2, (f ≫ ε).toOrderHom (β.toOrderHom i) = 1
      then b.1 (β ≫ (f ≫ α)) else 0)
  simp only [Category.assoc]; rfl

private def prismPath {m d : ℕ}
    (σ₁ : (emPathSimpSet 2).obj m) (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathSimpSet 2).obj d :=
  addEMCochain ((emPathSimpSet 2).map α σ₁)
    ((emPathFiberIncl 2).toFun d ((emPathProj 1).toFun d (prismB b α ε)))

private lemma map_prismPath {m d d' : ℕ}
    (σ₁ : (emPathSimpSet 2).obj m) (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (f : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) :
    (emPathSimpSet 2).map f (prismPath σ₁ b α ε) = prismPath σ₁ b (f ≫ α) (f ≫ ε) := by
  apply Subtype.ext; funext γ
  have hB : (emPathProj 1).toFun d' (prismB b (f ≫ α) (f ≫ ε)) =
      (emSimpSet 2).map f ((emPathProj 1).toFun d (prismB b α ε)) := by
    rw [← map_prismB, (emPathProj 1).naturality]
  change σ₁.1 ((γ ≫ f) ≫ α) + ((emPathProj 1).toFun d (prismB b α ε)).1 (γ ≫ f) =
    σ₁.1 (γ ≫ (f ≫ α)) + ((emPathProj 1).toFun d' (prismB b (f ≫ α) (f ≫ ε))).1 γ
  rw [hB, Category.assoc]; rfl

private lemma proj_prismPath {m d : ℕ}
    (σ₁ : (emPathSimpSet 2).obj m) (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathProj 2).toFun d (prismPath σ₁ b α ε) =
      (emSimpSet 3).map α ((emPathProj 2).toFun m σ₁) := by
  apply Subtype.ext; funext γ
  have hcoc := ((emPathProj 1).toFun d (prismB b α ε)).2.2 γ
  change ∑ i : Fin 4,
      (σ₁.1 ((SimplexCategory.δ i ≫ γ) ≫ α) +
        ((emPathProj 1).toFun d (prismB b α ε)).1 (SimplexCategory.δ i ≫ γ)) =
    ∑ i : Fin 4, σ₁.1 (SimplexCategory.δ i ≫ (γ ≫ α))
  rw [Finset.sum_add_distrib, hcoc, add_zero]
  simp only [Category.assoc]

private lemma prismPath_const0 {m : ℕ}
    (σ₁ : (emPathSimpSet 2).obj m) (b : (emPathSimpSet 1).obj m) :
    prismPath σ₁ b (𝟙 _) (const0Hom m) = σ₁ := by
  apply Subtype.ext; funext γ
  have hzero : prismB b (𝟙 _) (const0Hom m) = zeroEMCochain 1 m := by
    apply Subtype.ext; funext β
    have hnot : ¬ ∀ i : Fin 2, (const0Hom m).toOrderHom (β.toOrderHom i) = 1 := by
      intro h; have := h 0; change (0 : Fin 2) = 1 at this; exact zero_ne_one this
    change (if ∀ i : Fin 2, (const0Hom m).toOrderHom (β.toOrderHom i) = 1
      then b.1 (β ≫ 𝟙 _) else 0) = 0
    rw [if_neg hnot]
  change σ₁.1 (γ ≫ 𝟙 _) + ((emPathProj 1).toFun m (prismB b (𝟙 _) (const0Hom m))).1 γ = σ₁.1 γ
  rw [hzero, Category.comp_id]
  have hproj0 : ((emPathProj 1).toFun m (zeroEMCochain 1 m)).1 γ = 0 := by
    change ∑ _ : Fin 3, (0 : ZMod 2) = 0; simp
  rw [hproj0, add_zero]

private lemma emPathProj_coneSec (n k : ℕ) (σ : (emSimpSet (n + 1)).obj k) :
    (emPathProj n).toFun k (coneSec n k σ) = σ :=
  pathProj_coneSec n k σ

private lemma prismPath_const1 {m : ℕ}
    (σ₁ σ₂ : (emPathSimpSet 2).obj m) (c : (emSimpSet 2).obj m)
    (hc : ∀ γ, c.1 γ = σ₁.1 γ + σ₂.1 γ) :
    prismPath σ₁ (coneSec 1 m c) (𝟙 _) (const1Hom m) = σ₂ := by
  apply Subtype.ext; funext γ
  have hB : prismB (coneSec 1 m c) (𝟙 _) (const1Hom m) = coneSec 1 m c := by
    apply Subtype.ext; funext β
    change (if ∀ _ : Fin 2, (1 : Fin 2) = 1 then (coneSec 1 m c).1 (β ≫ 𝟙 _) else 0) = _
    simp
  change σ₁.1 (γ ≫ 𝟙 _) + ((emPathProj 1).toFun m (prismB (coneSec 1 m c) (𝟙 _) (const1Hom m))).1 γ =
    σ₂.1 γ
  rw [hB, Category.comp_id, emPathProj_coneSec 1 m c, hc γ]
  have : σ₁.1 γ + (σ₁.1 γ + σ₂.1 γ) = (σ₁.1 γ + σ₁.1 γ) + σ₂.1 γ := by ring
  rw [this, CharTwo.add_self_eq_zero, zero_add]

/-- Pointwise section of `emPathPullbackProj φ` using `coneSec`. -/
def pullbackConeSec (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ)
    (τ : (emSimpSet 2).obj m) : (emPathPullbackSimp φ).obj m :=
  ⟨(τ, coneSec 2 m (φ.toFun m τ)), (emPathProj_coneSec 2 m (φ.toFun m τ)).symm⟩

lemma emPathPullbackProj_pullbackConeSec (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ)
    (τ : (emSimpSet 2).obj m) :
    (emPathPullbackProj φ).toFun m (pullbackConeSec φ m τ) = τ := rfl

private def pullbackPrism (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) {m d : ℕ}
    (σ₁ : (emPathPullbackSimp φ).obj m) (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathPullbackSimp φ).obj d :=
  ⟨((emSimpSet 2).map α σ₁.1.1, prismPath σ₁.1.2 b α ε), by
    rw [proj_prismPath, ← σ₁.2, φ.naturality]⟩

private lemma map_pullbackPrism (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) {m d d' : ℕ}
    (σ₁ : (emPathPullbackSimp φ).obj m) (b : (emPathSimpSet 1).obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (f : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) :
    (emPathPullbackSimp φ).map f (pullbackPrism φ σ₁ b α ε) =
      pullbackPrism φ σ₁ b (f ≫ α) (f ≫ ε) := by
  apply Subtype.ext; apply Prod.ext
  · exact (emSimpSet 2).map_comp f α σ₁.1.1
  · exact map_prismPath σ₁.1.2 b α ε f

/-- Any `m`-cochain `w ∈ skelFilt (emPathPullbackProj φ) m m` whose coboundary vanishes on
`(m + 1)`-simplices with degenerate base projection is constant on fibers of `emPathPullbackProj φ`. -/
lemma pullback_prism_fiber_const (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ)
    (w : SimpCochain (emPathPullbackSimp φ) m)
    (hw_filt : w ∈ skelFilt (emPathPullbackProj φ) m m)
    (hdw_deg : ∀ τ : (emPathPullbackSimp φ).obj (m + 1),
      IsDegenerate (emSimpSet 2) ((emPathPullbackProj φ).toFun (m + 1) τ) →
      simpCoboundary (emPathPullbackSimp φ) m w τ = 0)
    (σ₁ σ₂ : (emPathPullbackSimp φ).obj m)
    (hproj : (emPathPullbackProj φ).toFun m σ₁ = (emPathPullbackProj φ).toFun m σ₂) :
    w σ₁ = w σ₂ := by
  let c : (emSimpSet 2).obj m :=
    ⟨fun γ => σ₁.1.2.1 γ + σ₂.1.2.1 γ,
     fun γ hγ => by dsimp only; rw [σ₁.1.2.2 γ hγ, σ₂.1.2.2 γ hγ, add_zero],
     fun γ => by
       rw [Finset.sum_add_distrib]
       have hp : (emPathProj 2).toFun m σ₁.1.2 = (emPathProj 2).toFun m σ₂.1.2 := by
         rw [← σ₁.2, ← σ₂.2]; exact congrArg (φ.toFun m) hproj
       have heq := congrFun (congrArg Subtype.val hp) γ
       change ((emPathProj 2).toFun m σ₁.1.2).1 γ + ((emPathProj 2).toFun m σ₂.1.2).1 γ = 0
       rw [heq]; exact CharTwo.add_self_eq_zero _⟩
  let b : (emPathSimpSet 1).obj m := coneSec 1 m c
  have hsum_zero :
      ∑ k : Fin (m + 1), ∑ i : Fin (m + 2),
        w (pullbackPrism φ σ₁ b (SimplexCategory.δ i ≫ SimplexCategory.σ k)
            (SimplexCategory.δ i ≫ shufI m k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hdeg : IsDegenerate (emSimpSet 2)
        ((emPathPullbackProj φ).toFun (m + 1)
          (pullbackPrism φ σ₁ b (SimplexCategory.σ k) (shufI m k))) :=
      ⟨m, SimplexCategory.σ k, σ₁.1.1, Nat.lt_succ_self m, rfl⟩
    have hk := hdw_deg _ hdeg
    change ∑ i : Fin (m + 2),
      w ((emPathPullbackSimp φ).map (SimplexCategory.δ i)
        (pullbackPrism φ σ₁ b (SimplexCategory.σ k) (shufI m k))) = 0 at hk
    simpa only [map_pullbackPrism] using hk
  have hside : ∀ (k : Fin (m + 1)) (i : Fin (m + 2)),
      i ≠ k.castSucc → i ≠ k.succ →
      w (pullbackPrism φ σ₁ b (SimplexCategory.δ i ≫ SimplexCategory.σ k)
          (SimplexCategory.δ i ≫ shufI m k)) = 0 := by
    intro k i hi1 hi2
    cases m with
    | zero =>
      exfalso
      fin_cases k; fin_cases i
      · exact hi1 rfl
      · exact hi2 rfl
    | succ m' =>
      apply hw_filt
      have hnotinj : ¬ Function.Injective (SimplexCategory.δ i ≫ SimplexCategory.σ k).toOrderHom := by
        intro hinj
        have h1 : k.castSucc ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi1.symm
        have h2 : k.succ ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi2.symm
        rcases h1 with ⟨a₁, ha₁⟩; rcases h2 with ⟨a₂, ha₂⟩
        have hEq : a₁ = a₂ := hinj (by
          change k.predAbove (i.succAbove a₁) = k.predAbove (i.succAbove a₂)
          rw [ha₁, ha₂, Fin.predAbove_of_le_castSucc k k.castSucc le_rfl,
            Fin.predAbove_of_castSucc_lt k k.succ (Fin.castSucc_lt_succ k)]
          simp)
        subst hEq
        exact Fin.ne_of_lt (Fin.castSucc_lt_succ k) (ha₁.symm.trans ha₂)
      obtain ⟨p, β, hfac⟩ := factor_through_sigma (SimplexCategory.δ i ≫ SimplexCategory.σ k) hnotinj
      refine ⟨m', SimplexCategory.σ p, (emSimpSet 2).map β σ₁.1.1, le_rfl, ?_⟩
      change (emSimpSet 2).map (SimplexCategory.σ p) ((emSimpSet 2).map β σ₁.1.1) =
        (emSimpSet 2).map (SimplexCategory.δ i ≫ SimplexCategory.σ k) σ₁.1.1
      rw [← (emSimpSet 2).map_comp, hfac]
  have hreduce :
      (∑ k : Fin (m + 1), ∑ i : Fin (m + 2),
        w (pullbackPrism φ σ₁ b (SimplexCategory.δ i ≫ SimplexCategory.σ k)
            (SimplexCategory.δ i ≫ shufI m k))) =
      ∑ k : Fin (m + 1),
        (w (pullbackPrism φ σ₁ b (𝟙 _) (stepHom m k.1)) +
         w (pullbackPrism φ σ₁ b (𝟙 _) (stepHom m (k.1 + 1)))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_subset (s₁ := {k.castSucc, k.succ}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (Fin.castSucc_lt_succ k).ne,
          delta_castSucc_comp_sigma k, delta_succ_comp_sigma k,
          delta_castSucc_comp_shufI m k, delta_succ_comp_shufI m k]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hside k i hi.1 hi.2
  have h0 : pullbackPrism φ σ₁ b (𝟙 _) (const0Hom m) = σ₁ := by
    apply Subtype.ext; apply Prod.ext
    · exact (emSimpSet 2).map_id σ₁.1.1
    · exact prismPath_const0 σ₁.1.2 b
  have h1 : pullbackPrism φ σ₁ b (𝟙 _) (const1Hom m) = σ₂ := by
    apply Subtype.ext; apply Prod.ext
    · exact ((emSimpSet 2).map_id σ₁.1.1).trans hproj
    · exact prismPath_const1 σ₁.1.2 σ₂.1.2 c (fun _ => rfl)
  rw [hreduce, telescoping_sum_zmod2 (fun r => w (pullbackPrism φ σ₁ b (𝟙 _) (stepHom m r))) (m + 1),
      stepHom_zero, stepHom_top, h0, h1] at hsum_zero
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hsum_zero
  exact hsum_zero.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2
