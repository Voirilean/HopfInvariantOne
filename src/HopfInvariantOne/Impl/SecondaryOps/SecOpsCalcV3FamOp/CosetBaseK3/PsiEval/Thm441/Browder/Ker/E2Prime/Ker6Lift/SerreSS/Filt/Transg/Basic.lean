import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.SimpCupI
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.FundSq

/-!
# Explicit Simplicial Transgression Witnesses for `emPathPullbackDGA φ`

Proves `EMPathPullbackTransgressions` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_TRANSG`) by
constructing explicit simplicial cochains `x₂`, `x₃ = x₂ ⌣₁ x₂`, and
`x₄ = x₂ ⌣ x₂ + y₃ ⌣₁ x₂` in `emPathPullbackDGA φ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.Basic

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SteenrodSquares.CupI
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.SimpCupI
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.FundSq

noncomputable section

private lemma simpCupI_mem_skelFilt_left {E B : SimpSet} (p : SimpMap E B)
    (f i a b : ℕ) (u : SimpCochain E a) (v : SimpCochain E b)
    (hu : u ∈ skelFilt p f a) :
    simpCupI E i a b u v ∈ skelFilt p f (a + b - i) := by
  cases f with
  | zero => trivial
  | succ f' =>
    intro σ ⟨k, α, τ', hk, hτ⟩
    change simpCupICochain E i a b u v σ = 0
    unfold simpCupICochain
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hs hA hB
    · have hu0 : u (E.map (simpFaceOfSubset (cupIFirstSet i (a + b - i) s) hA) σ) = 0 :=
        hu _ ⟨k, simpFaceOfSubset (cupIFirstSet i (a + b - i) s) hA ≫ α, τ', hk, by
          rw [B.map_comp, hτ, ← p.naturality]⟩
      rw [hu0, zero_mul]
    all_goals rfl

private lemma simpCupI_mem_skelFilt_right {E B : SimpSet} (p : SimpMap E B)
    (f i a b : ℕ) (u : SimpCochain E a) (v : SimpCochain E b)
    (hv : v ∈ skelFilt p f b) :
    simpCupI E i a b u v ∈ skelFilt p f (a + b - i) := by
  cases f with
  | zero => trivial
  | succ f' =>
    intro σ ⟨k, α, τ', hk, hτ⟩
    change simpCupICochain E i a b u v σ = 0
    unfold simpCupICochain
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hs hA hB
    · have hv0 : v (E.map (simpFaceOfSubset (cupISecondSet i (a + b - i) s) hB) σ) = 0 :=
        hv _ ⟨k, simpFaceOfSubset (cupISecondSet i (a + b - i) s) hB ≫ α, τ', hk, by
          rw [B.map_comp, hτ, ← p.naturality]⟩
      rw [hv0, mul_zero]
    all_goals rfl

private lemma skelFilt_antitone_le {E B : SimpSet} (p : SimpMap E B) {f₁ f₂ : ℕ}
    (h : f₁ ≤ f₂) (m : ℕ) : skelFilt p f₂ m ≤ skelFilt p f₁ m := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ((simpSkelFiltDGA p).filt_antitone k m) ih

private lemma emFundSimpCocycle_norm (n : ℕ) :
    (emFundSimpCocycle n).1 ∈ NormSimpCochain (emSimpSet n) n := by
  intro x ⟨k, α, y, hk, hα⟩
  change x.1 (𝟙 (SimplexCategory.mk n)) = 0
  rw [← hα]
  change y.1 (𝟙 (SimplexCategory.mk n) ≫ α) = 0
  rw [Category.id_comp]
  apply y.2.1 α
  intro hinj
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hle
  omega

private lemma pullback_norm {S T : SimpSet} (f : SimpMap S T) (n : ℕ)
    (c : SimpCochain T n) (hc : c ∈ NormSimpCochain T n) :
    simpCochainPullback f n c ∈ NormSimpCochain S n := by
  intro x ⟨k, α, y, hk, hα⟩
  change c (f.toFun n x) = 0
  rw [← hα, f.naturality]
  exact hc _ ⟨k, α, f.toFun k y, hk, rfl⟩

private lemma exists_adj_eq_of_lt_five {k : ℕ}
    (α : SimplexCategory.mk 5 ⟶ SimplexCategory.mk k) (hk : k < 5) :
    ∃ j : Fin 5, α.toOrderHom j.castSucc = α.toOrderHom j.succ := by
  by_contra hno
  push_neg at hno
  have hinj : Function.Injective α.toOrderHom :=
    (Fin.strictMono_iff_lt_succ.mpr fun j =>
      lt_of_le_of_ne (α.toOrderHom.monotone (Fin.castSucc_le_succ j)) (hno j)).injective
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hle
  omega

private lemma emFund3_vanish_of_pair_mem {k : ℕ} (τ : (emSimpSet 3).obj k)
    (α : SimplexCategory.mk 5 ⟶ SimplexCategory.mk k) (j : Fin 5)
    (hj : α.toOrderHom j.castSucc = α.toOrderHom j.succ)
    (A : Finset (Fin 6)) (hA : A.card = 4)
    (h1 : j.castSucc ∈ A) (h2 : j.succ ∈ A) :
    (emFundSimpCocycle 3).1
      ((emSimpSet 3).map (simpFaceOfSubset A hA) ((emSimpSet 3).map α τ)) = 0 := by
  change τ.1 ((𝟙 (SimplexCategory.mk 3) ≫ simpFaceOfSubset A hA) ≫ α) = 0
  rw [Category.id_comp]
  apply τ.2.1 (simpFaceOfSubset A hA ≫ α)
  intro hinj
  let e : Fin 4 ↪o Fin 6 := Finset.orderEmbOfFin A hA
  have hrng : Set.range e = (A : Set (Fin 6)) := Finset.range_orderEmbOfFin A hA
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin 4, e a₁ = j.castSucc := by
    have : j.castSucc ∈ Set.range e := by rw [hrng]; exact h1
    exact this
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : Fin 4, e a₂ = j.succ := by
    have : j.succ ∈ Set.range e := by rw [hrng]; exact h2
    exact this
  have haeq : a₁ = a₂ := hinj (by
    change α.toOrderHom (e a₁) = α.toOrderHom (e a₂)
    rw [ha₁, ha₂, hj])
  subst haeq
  exact Fin.ne_of_lt (Fin.castSucc_lt_succ j) (ha₁.symm.trans ha₂)

private lemma emFundSimpCocycle3_cupI_one_norm :
    simpCupI (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1 ∈
      NormSimpCochain (emSimpSet 3) 5 := by
  intro σ ⟨k, α, τ, hk, hα⟩
  rw [← hα]
  obtain ⟨j, hj⟩ := exists_adj_eq_of_lt_five α hk
  change simpCupICochain (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1
      ((emSimpSet 3).map α τ) = 0
  unfold simpCupICochain
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hs hA hB
  · by_cases hcase : j.1 + 1 ≤ (s 0).1 ∨ (s 1).1 ≤ j.1
    · have h1 : j.castSucc ∈ cupIFirstSet 1 5 s := by
        simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hcase with hle | hge
        · left; change j.1 ≤ (s 0).1; omega
        · right; right; exact ⟨by decide, by change (s (Fin.last 1)).1 ≤ j.1; exact hge⟩
      have h2 : j.succ ∈ cupIFirstSet 1 5 s := by
        simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hcase with hle | hge
        · left; change j.1 + 1 ≤ (s 0).1; exact hle
        · right; right; exact ⟨by decide, by change (s 1).1 ≤ j.1 + 1; omega⟩
      rw [emFund3_vanish_of_pair_mem τ α j hj _ hA h1 h2, zero_mul]
    · push_neg at hcase
      have h1 : j.castSucc ∈ cupISecondSet 1 5 s := by
        simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
        left; exact ⟨0, by decide, by change (s 0).1 ≤ j.1; omega, by change j.1 ≤ (s 1).1; omega⟩
      have h2 : j.succ ∈ cupISecondSet 1 5 s := by
        simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
        left; exact ⟨0, by decide, by change (s 0).1 ≤ j.1 + 1; omega, by change j.1 + 1 ≤ (s 1).1; omega⟩
      rw [emFund3_vanish_of_pair_mem τ α j hj _ hB h1 h2, mul_zero]
  all_goals rfl

private def tautPathCochain (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    SimpCochain (emPathPullbackSimp φ) 2 :=
  fun p => p.1.2.1 (𝟙 (SimplexCategory.mk 2))

private def baseZ3 (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    LinearMap.ker (normSimpCoboundary (emSimpSet 2) 3) :=
  ⟨⟨simpCochainPullback φ 3 (emFundSimpCocycle 3).1,
    pullback_norm φ 3 _ (emFundSimpCocycle_norm 3)⟩,
   Subtype.ext (by
     change simpCoboundary (emSimpSet 2) 3 (simpCochainPullback φ 3 (emFundSimpCocycle 3).1) = 0
     rw [simpCoboundary_pullback, (emFundSimpCocycle 3).2, map_zero])⟩

private def baseZ5 (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    LinearMap.ker (normSimpCoboundary (emSimpSet 2) 5) :=
  ⟨⟨simpCochainPullback φ 5
      (simpCupI (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1),
    pullback_norm φ 5 _ emFundSimpCocycle3_cupI_one_norm⟩,
   Subtype.ext (by
     change simpCoboundary (emSimpSet 2) 5
       (simpCochainPullback φ 5
         (simpCupI (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1)) = 0
     rw [simpCoboundary_pullback]
     have hcoc := simpCupI_one_self_cocycle (emSimpSet 3) 2
       (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).2
     change simpCoboundary (emSimpSet 3) 5
       (simpCupI (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1) = 0 at hcoc
     rw [hcoc, map_zero])⟩

private lemma d_tautPathCochain (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    simpCoboundary (emPathPullbackSimp φ) 2 (tautPathCochain φ) =
      (pullbackBaseZ2 φ 3 (baseZ3 φ)).1 := by
  ext p
  change (∑ i : Fin 4, p.1.2.1 (𝟙 (SimplexCategory.mk 2) ≫ SimplexCategory.δ i)) =
    (φ.toFun 3 p.1.1).1 (𝟙 (SimplexCategory.mk 3))
  rw [p.2]
  change (∑ i : Fin 4, p.1.2.1 (𝟙 (SimplexCategory.mk 2) ≫ SimplexCategory.δ i)) =
    ∑ i : Fin 4, p.1.2.1 (SimplexCategory.δ i ≫ 𝟙 (SimplexCategory.mk 3))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.id_comp, Category.comp_id]

private lemma pullback_tautPathCochain_fiber (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 2 (tautPathCochain φ) =
      (emFundSimpCocycle 2).1 := by
  ext c; rfl

private lemma pullback_baseY3_fiber (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 3 (pullbackBaseZ2 φ 3 (baseZ3 φ)).1 = 0 := by
  ext c
  change (φ.toFun 3 (zeroEMSimplex 2 3)).1 (𝟙 (SimplexCategory.mk 3)) = 0
  rw [hφ0 3]; rfl

/-- Main theorem for `M10M_BROWDER_KER_E2PRIME_KER6_FILT_TRANSG`. -/
theorem emPathPullbackTransgressions : EMPathPullbackTransgressions := by
  intro S hS ι φ hφ0 W hW
  let E := emPathPullbackSimp φ
  let p := emPathPullbackProj φ
  let A := emPathPullbackDGA φ
  let x₂ := tautPathCochain φ
  let y₃ := pullbackBaseZ2 φ 3 (baseZ3 φ)
  let y₅ := pullbackBaseZ2 φ 5 (baseZ5 φ)
  have hdx₂ : simpCoboundary E 2 x₂ = y₃.1 := d_tautPathCochain φ
  have hdy₃ : simpCoboundary E 3 y₃.1 = 0 := by
    rw [← hdx₂]
    exact LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary E 2) x₂
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `FiltD2Zero` on `Sq^1 (ι₂)` via `x₃ = x₂ ⌣₁ x₂`
    have hdx₃_eq : simpCoboundary E 3 (simpCupI E 1 2 2 x₂ x₂) =
        simpCupI E 1 3 2 y₃.1 x₂ + simpCupI E 1 2 3 x₂ y₃.1 := by
      have h := simpCupI_coboundary_one E 2 2 (by omega) x₂ x₂
      change simpCoboundary E 3 (simpCupI E 1 2 2 x₂ x₂) =
        simpCupI E 1 3 2 (simpCoboundary E 2 x₂) x₂ +
        simpCupI E 1 2 3 x₂ (simpCoboundary E 2 x₂) +
        simpCup E 2 2 x₂ x₂ + simpCup E 2 2 x₂ x₂ at h
      rw [h, hdx₂]
      ext σ; simp only [Pi.add_apply]
      have h0 : simpCup E 2 2 x₂ x₂ σ + simpCup E 2 2 x₂ x₂ σ = 0 := CharTwo.add_self_eq_zero _
      calc _ = (simpCupI E 1 3 2 y₃.1 x₂ σ + simpCupI E 1 2 3 x₂ y₃.1 σ) +
            (simpCup E 2 2 x₂ x₂ σ + simpCup E 2 2 x₂ x₂ σ) := by ring
        _ = _ := by rw [h0, add_zero]
    have hdx₃_filt3 : simpCoboundary E 3 (simpCupI E 1 2 2 x₂ x₂) ∈ skelFilt p 3 4 := by
      rw [hdx₃_eq]
      exact Submodule.add_mem _
        (simpCupI_mem_skelFilt_left p 3 1 3 2 y₃.1 x₂ y₃.2.1)
        (simpCupI_mem_skelFilt_right p 3 1 2 3 x₂ y₃.1 y₃.2.1)
    let x₃ : filtZ A 2 0 3 :=
      ⟨simpCupI E 1 2 2 x₂ x₂, trivial, skelFilt_antitone_le p (by omega) 4 hdx₃_filt3⟩
    refine ⟨x₃, ?_, hdx₃_filt3⟩
    apply hW.2 3 (S.sq 1 2 (ι.ι 2)) x₃
    have hsq1 := geomRealUnitCohom_sq_one_fund S hS ι 1
    change geomRealUnitCohom (emSimpSet 2) 3 (S.sq 1 2 (ι.ι 2)) = _ at hsq1
    rw [hsq1]
    apply congrArg (simpToCohomologyClass (emSimpSet 2) 3)
    apply Subtype.ext
    change simpCupI (emSimpSet 2) 1 2 2 (emFundSimpCocycle 2).1 (emFundSimpCocycle 2).1 =
      simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 3 (simpCupI E 1 2 2 x₂ x₂)
    have hpb : simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 3 (simpCupI E 1 2 2 x₂ x₂) =
        simpCupI (emSimpSet 2) 1 2 2
          (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 2 x₂)
          (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 2 x₂) :=
      simpCupI_pullback (emPathPullbackFiberIncl φ hφ0) 1 2 2 x₂ x₂
    rw [hpb, pullback_tautPathCochain_fiber φ hφ0]
  · -- Part 2: `FiltTransgresses` for `ι₂ ↦ φ*(ι₃)` via `(x₂, y₃)`
    let x₂Z : filtZ A 2 0 2 :=
      ⟨x₂, trivial, by
        change simpCoboundary E 2 x₂ ∈ skelFilt p 2 3
        rw [hdx₂]; exact skelFilt_antitone_le p (by omega) 3 y₃.2.1⟩
    refine ⟨x₂Z, y₃, ?_, ?_, hdx₂⟩
    · apply hW.2 2 (ι.ι 2) x₂Z
      rw [ι.hι 2]
      apply congrArg (simpToCohomologyClass (emSimpSet 2) 2)
      apply Subtype.ext
      exact (pullback_tautPathCochain_fiber φ hφ0).symm
    · apply hW.1 3 (cohomologyMap (geomRealMap φ) 3 (ι.ι 3)) (baseZ3 φ)
      rw [geomRealUnitCohom_natural, ι.hι 3]
      rfl
  · -- Part 3: `FiltTransgresses` for `ι₂² ↦ φ*(Sq² ι₃)` via `(x₂ ⌣ x₂ + y₃ ⌣₁ x₂, y₅)`
    let x₄_raw : SimpCochain E 4 := simpCup E 2 2 x₂ x₂ + simpCupI E 1 3 2 y₃.1 x₂
    have hdx₄ : simpCoboundary E 4 x₄_raw = y₅.1 := by
      have hd_cup := A.d_mul 2 2 x₂ x₂
      change simpCoboundary E 4 (simpCup E 2 2 x₂ x₂) =
        simpCup E 3 2 (simpCoboundary E 2 x₂) x₂ +
        simpCup E 2 3 x₂ (simpCoboundary E 2 x₂) at hd_cup
      have hd_cup1 := simpCupI_coboundary_one E 3 2 (by omega) y₃.1 x₂
      change simpCoboundary E 4 (simpCupI E 1 3 2 y₃.1 x₂) =
        simpCupI E 1 4 2 (simpCoboundary E 3 y₃.1) x₂ +
        simpCupI E 1 3 3 y₃.1 (simpCoboundary E 2 x₂) +
        simpCup E 3 2 y₃.1 x₂ + simpCup E 2 3 x₂ y₃.1 at hd_cup1
      rw [hdy₃, map_zero, LinearMap.zero_apply, zero_add, hdx₂] at hd_cup1
      rw [hdx₂] at hd_cup
      have hy5_eq : simpCupI E 1 3 3 y₃.1 y₃.1 = y₅.1 := by
        change simpCupI E 1 3 3
            (simpCochainPullback p 3 (simpCochainPullback φ 3 (emFundSimpCocycle 3).1))
            (simpCochainPullback p 3 (simpCochainPullback φ 3 (emFundSimpCocycle 3).1)) =
          simpCochainPullback p 5 (simpCochainPullback φ 5
            (simpCupI (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1))
        have hφ5 : simpCochainPullback φ 5
            (simpCupI (emSimpSet 3) 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1) =
            simpCupI (emSimpSet 2) 1 3 3
              (simpCochainPullback φ 3 (emFundSimpCocycle 3).1)
              (simpCochainPullback φ 3 (emFundSimpCocycle 3).1) :=
          simpCupI_pullback φ 1 3 3 (emFundSimpCocycle 3).1 (emFundSimpCocycle 3).1
        have hp5 : simpCochainPullback p 5
            (simpCupI (emSimpSet 2) 1 3 3
              (simpCochainPullback φ 3 (emFundSimpCocycle 3).1)
              (simpCochainPullback φ 3 (emFundSimpCocycle 3).1)) =
            simpCupI E 1 3 3
              (simpCochainPullback p 3 (simpCochainPullback φ 3 (emFundSimpCocycle 3).1))
              (simpCochainPullback p 3 (simpCochainPullback φ 3 (emFundSimpCocycle 3).1)) :=
          simpCupI_pullback p 1 3 3 _ _
        rw [hφ5, hp5]
      dsimp only [x₄_raw]
      rw [map_add, hd_cup, hd_cup1, hy5_eq]
      ext σ; simp only [Pi.add_apply]
      have h1 : simpCup E 3 2 y₃.1 x₂ σ + simpCup E 3 2 y₃.1 x₂ σ = 0 := CharTwo.add_self_eq_zero _
      have h2 : simpCup E 2 3 x₂ y₃.1 σ + simpCup E 2 3 x₂ y₃.1 σ = 0 := CharTwo.add_self_eq_zero _
      calc _ = y₅.1 σ + (simpCup E 3 2 y₃.1 x₂ σ + simpCup E 3 2 y₃.1 x₂ σ) +
            (simpCup E 2 3 x₂ y₃.1 σ + simpCup E 2 3 x₂ y₃.1 σ) := by ring
        _ = y₅.1 σ := by rw [h1, h2, add_zero, add_zero]
    let x₄Z : filtZ A 2 0 4 :=
      ⟨x₄_raw, trivial, by
        change simpCoboundary E 4 x₄_raw ∈ skelFilt p 2 5
        rw [hdx₄]; exact skelFilt_antitone_le p (by omega) 5 y₅.2.1⟩
    refine ⟨x₄Z, y₅, ?_, ?_, hdx₄⟩
    · apply hW.2 4 (cupProduct 2 2 (ι.ι 2) (ι.ι 2)) x₄Z
      rw [geomRealUnitCohom_cup_self_fund2 ι]
      apply congrArg (simpToCohomologyClass (emSimpSet 2) 4)
      apply Subtype.ext
      change simpCup (emSimpSet 2) 2 2 (emFundSimpCocycle 2).1 (emFundSimpCocycle 2).1 =
        simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 4
          (simpCup E 2 2 x₂ x₂ + simpCupI E 1 3 2 y₃.1 x₂)
      rw [map_add,
        show simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 4 (simpCupI E 1 3 2 y₃.1 x₂) =
            simpCupI (emSimpSet 2) 1 3 2
              (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 3 y₃.1)
              (simpCochainPullback (emPathPullbackFiberIncl φ hφ0) 2 x₂) from
          simpCupI_pullback (emPathPullbackFiberIncl φ hφ0) 1 3 2 y₃.1 x₂,
        pullback_baseY3_fiber φ hφ0, map_zero, LinearMap.zero_apply, add_zero]
      ext c
      rfl
    · apply hW.1 5 (cohomologyMap (geomRealMap φ) 5 (S.sq 2 3 (ι.ι 3))) (baseZ5 φ)
      rw [geomRealUnitCohom_natural]
      have hsq2 := geomRealUnitCohom_sq_one_fund S hS ι 2
      change geomRealUnitCohom (emSimpSet 3) 5 (S.sq 2 3 (ι.ι 3)) = _ at hsq2
      rw [hsq2]
      rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.Basic
