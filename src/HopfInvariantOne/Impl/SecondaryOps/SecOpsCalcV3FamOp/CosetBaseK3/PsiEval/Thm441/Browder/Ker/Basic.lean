import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Basic

/-!
# Reduction of `PsiLoopFiberKerSpan` to `PsiLoopProdSplit`, `PsiLoopProdKunneth`, `PsiLoopE2PrimeProps`

Combines the CW product splitting `Φ : |Sing(ΩE'_2)| × Y_{4,5} → ΩE_3`, the Künneth decomposition
in degrees `2, 4, 6`, the cohomology computation of `ΩE'_2`, and the direct connectivity/transgression
calculation of `H^4(Y_{4,5}; ℤ₂) ≅ ℤ₂ · e_4` to show that
`ker((Ωi_3)^* : H^6(ΩE_3; ℤ₂) → H^6(ΩF_3; ℤ₂))` is spanned by `u_2^3` and `u_2 ∪ x_4`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

private lemma cohomologyMap_cohomologyOne_local {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

private lemma cohomologyMap_cup_local {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q) :
    cohomologyMap f (p + q) (cupProduct p q x y) =
      cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y) :=
  HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural f p q x y

private lemma cohomologyMap_cup24 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : SingCohomology Y 2) (y : SingCohomology Y 4) :
    cohomologyMap f 6 (cupProduct 2 4 x y) =
      cupProduct 2 4 (cohomologyMap f 2 x) (cohomologyMap f 4 y) :=
  cohomologyMap_cup_local f 2 4 x y

private lemma cohomologyMap_cupPowEven_local {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (y : SingCohomology Y 2) :
    ∀ t : ℕ, cohomologyMap f (2 * t) (cupPowEven y t) = cupPowEven (cohomologyMap f 2 y) t
  | 0 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cast_apply, cohomologyMap_cohomologyOne_local]
  | t + 1 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cast_apply, cohomologyMap_cup_local, cohomologyMap_cupPowEven_local f y t]

private lemma psiLoopY45_cohom_span
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (b : SingCohomology (psiLoopY45 S σ ι ψ) 4) :
    ∃ c : ZMod 2, b = c • psiLoopY45Class4 S σ ι ψ := by
  let b₆ : emSpace 6 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1
  let b₇ : emSpace 7 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2
  have hK6 : IsNConnected 5 (emSpace 6) := isNConnected_emSpace 6 (by decide)
  have hL6 : IsNConnected 4 (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) b₆) :=
    isNConnected_loopSpace (by decide) hK6 b₆
  have hY4 : IsNConnected 3 (psiLoopY4 S σ ι ψ) :=
    isNConnected_loopSpace (by decide) hL6 (loopBasepoint b₆)
  have hK7 : IsNConnected 6 (emSpace 7) := isNConnected_emSpace 7 (by decide)
  have hL7 : IsNConnected 5 (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 7) b₇) :=
    isNConnected_loopSpace (by decide) hK7 b₇
  have hY5 : IsNConnected 4 (psiLoopY5 S σ ι ψ) :=
    isNConnected_loopSpace (by decide) hL7 (loopBasepoint b₇)
  have hY5_3 : IsNConnected 3 (psiLoopY5 S σ ι ψ) := isNConnected_mono (by decide) hY5
  have hsplit : ProdCohomSplit
      (loopBasepoint (loopBasepoint b₆) : psiLoopY4 S σ ι ψ)
      (loopBasepoint (loopBasepoint b₇) : psiLoopY5 S σ ι ψ) 4 :=
    prodCohomSplit_of_isNConnected (n := 3) (by decide) hY4 hY5_3 _ _ (q := 4)
      (by decide) (by decide)
  have hsubY5 : Subsingleton (SingCohomology (psiLoopY5 S σ ι ψ) 4) :=
    connectedCohomologyVanishing 4 (psiLoopY5 S σ ι ψ) hY5 4 (by decide) (by decide)
  have hb_eq : b = cohomologyMap ContinuousMap.fst 4
      (cohomologyMap (prodInl (loopBasepoint (loopBasepoint b₇) : psiLoopY5 S σ ι ψ)) 4 b) := by
    have h := hsplit b
    have h0 : cohomologyMap (prodInr (loopBasepoint (loopBasepoint b₆) : psiLoopY4 S σ ι ψ)) 4 b = 0 :=
      Subsingleton.elim _ _
    rw [h0, map_zero, add_zero] at h
    exact h
  have hbij5 : Function.Bijective (evalSuspLoop S σ b₆ 5 (by decide)) :=
    evalSuspLoop_bijective S σ hS hσ 5 (by decide) hK6 b₆ (q := 5) (by decide) (by decide)
  have hbij4 : Function.Bijective (evalSuspLoop S σ (loopBasepoint b₆) 4 (by decide)) :=
    evalSuspLoop_bijective S σ hS hσ 4 (by decide) hL6 (loopBasepoint b₆) (q := 4)
      (by decide) (by decide)
  obtain ⟨y5, hy5⟩ := hbij4.2
    (cohomologyMap (prodInl (loopBasepoint (loopBasepoint b₇) : psiLoopY5 S σ ι ψ)) 4 b)
  obtain ⟨y6, hy6⟩ := hbij5.2 y5
  rcases emSpace_cohomology_eq_zero_or_fund ι 6 (by decide) y6 with hzero | hfund
  · refine ⟨0, ?_⟩
    rw [zero_smul, hb_eq, ← hy5, ← hy6, hzero, map_zero, map_zero, map_zero]
  · refine ⟨1, ?_⟩
    rw [one_smul, hb_eq, ← hy5, ← hy6, hfund]
    rfl

private lemma psiLoopFiberKerSpan_abstract
    {E2' F2' X Y Z : Type}
    [TopologicalSpace E2'] [TopologicalSpace F2']
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (Φ : C(X × Y, Z)) (counit : C(X, E2')) (j₂ : C(F2', E2'))
    (x₀ : X) (y₀ : Y)
    (uZ : SingCohomology Z 2) (uE : SingCohomology E2' 2)
    (x₄ : SingCohomology Z 4) (eY : SingCohomology Y 4)
    (w : SingCohomology Z 6)
    (hΦ_inj6 : Function.Injective (cohomologyMap Φ 6))
    (hcounit_bij : ∀ q : ℕ, Function.Bijective (cohomologyMap counit q))
    (hΦ_u2_inl : cohomologyMap (Φ.comp (prodInl y₀)) 2 uZ = cohomologyMap counit 2 uE)
    (hΦ_u2_inr : cohomologyMap (Φ.comp (prodInr x₀)) 2 uZ = 0)
    (hΦ_x4_inr : cohomologyMap (Φ.comp (prodInr x₀)) 4 x₄ = eY)
    (hΦ_w_inr : cohomologyMap (Φ.comp (prodInr x₀)) 6 w = 0)
    (hΦ_w_fiber : ∀ c : SingCohomology E2' 6,
      cohomologyMap counit 6 c = cohomologyMap (Φ.comp (prodInl y₀)) 6 w →
      cohomologyMap j₂ 6 c = 0)
    (hsplit2 : ProdCohomSplit x₀ y₀ 2)
    (hsplit4 : ProdCohomSplit x₀ y₀ 4)
    (hkun6 : ∀ z : SingCohomology (X × Y) 6,
      ∃ (a : SingCohomology X 2) (b : SingCohomology Y 4),
        z = cohomologyMap ContinuousMap.fst 6 (cohomologyMap (prodInl y₀) 6 z) +
            cohomologyMap ContinuousMap.snd 6 (cohomologyMap (prodInr x₀) 6 z) +
            cupProduct 2 4
              (cohomologyMap ContinuousMap.fst 2 a)
              (cohomologyMap ContinuousMap.snd 4 b))
    (hY4_span : ∀ b : SingCohomology Y 4, ∃ c : ZMod 2, b = c • eY)
    (huE_fiber : cohomologyMap j₂ 2 uE = 0)
    (hE2_span : ∀ x : SingCohomology E2' 2, ∃ c : ZMod 2, x = c • uE)
    (hE6_ker : ∀ c : SingCohomology E2' 6,
      cohomologyMap j₂ 6 c = 0 →
      ∃ a : ZMod 2,
        c = a • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven uE 3)) :
    ∃ c₁ c₂ : ZMod 2,
      w = c₁ • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven uZ 3) +
          c₂ • cupProduct 2 4 uZ x₄ := by
  have hΦu2 : cohomologyMap Φ 2 uZ =
      cohomologyMap ContinuousMap.fst 2 (cohomologyMap counit 2 uE) := by
    have h := hsplit2 (cohomologyMap Φ 2 uZ)
    rw [← cohomologyMap_comp_apply Φ (prodInl y₀) 2 uZ,
      ← cohomologyMap_comp_apply Φ (prodInr x₀) 2 uZ, hΦ_u2_inl, hΦ_u2_inr,
      map_zero, add_zero] at h
    exact h
  have hΦx4 : cohomologyMap Φ 4 x₄ =
      cohomologyMap ContinuousMap.fst 4 (cohomologyMap (Φ.comp (prodInl y₀)) 4 x₄) +
      cohomologyMap ContinuousMap.snd 4 eY := by
    have h := hsplit4 (cohomologyMap Φ 4 x₄)
    rw [← cohomologyMap_comp_apply Φ (prodInl y₀) 4 x₄,
      ← cohomologyMap_comp_apply Φ (prodInr x₀) 4 x₄, hΦ_x4_inr] at h
    exact h
  obtain ⟨a, b, hΦw⟩ := hkun6 (cohomologyMap Φ 6 w)
  rw [← cohomologyMap_comp_apply Φ (prodInl y₀) 6 w,
    ← cohomologyMap_comp_apply Φ (prodInr x₀) 6 w, hΦ_w_inr,
    map_zero, add_zero] at hΦw
  obtain ⟨aE, haE⟩ := (hcounit_bij 2).2 a
  obtain ⟨la, hla⟩ := hE2_span aE
  obtain ⟨lb, hlb⟩ := hY4_span b
  have ha_eq : a = la • cohomologyMap counit 2 uE := by
    rw [← haE, hla, map_smul]
  let c₂ : ZMod 2 := la * lb
  have hcross : cupProduct 2 4
      (cohomologyMap ContinuousMap.fst 2 a)
      (cohomologyMap ContinuousMap.snd 4 b) =
      c₂ • cupProduct 2 4
        (cohomologyMap ContinuousMap.fst 2 (cohomologyMap counit 2 uE))
        (cohomologyMap ContinuousMap.snd 4 eY) := by
    rw [ha_eq, hlb, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_smul]
  obtain ⟨cw, hcw⟩ := (hcounit_bij 6).2 (cohomologyMap (Φ.comp (prodInl y₀)) 6 w)
  obtain ⟨cx4, hcx4⟩ := (hcounit_bij 4).2 (cohomologyMap (Φ.comp (prodInl y₀)) 4 x₄)
  let cDiff : SingCohomology E2' 6 := cw - c₂ • cupProduct 2 4 uE cx4
  have hcDiff_ker : cohomologyMap j₂ 6 cDiff = 0 := by
    dsimp only [cDiff]
    rw [map_sub, map_smul, hΦ_w_fiber cw hcw, cohomologyMap_cup24, huE_fiber,
      cupProduct_zero_left, smul_zero, sub_self]
  obtain ⟨c₁, hc₁⟩ := hE6_ker cDiff hcDiff_ker
  have hcw_eq : cw = c₁ • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven uE 3) +
      c₂ • cupProduct 2 4 uE cx4 := by
    have h : cw = cDiff + c₂ • cupProduct 2 4 uE cx4 := by
      dsimp only [cDiff]; abel
    rw [h, hc₁]
  refine ⟨c₁, c₂, hΦ_inj6 ?_⟩
  have hΦ_u3 : cohomologyMap Φ 6
      (cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven uZ 3)) =
      cohomologyMap ContinuousMap.fst 6
        (cohomologyMap counit 6
          (cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven uE 3))) := by
    rw [cohomologyMap_cast_apply, cohomologyMap_cupPowEven_local, hΦu2,
      ← cohomologyMap_cupPowEven_local, ← cohomologyMap_cast_apply,
      ← cohomologyMap_cupPowEven_local, ← cohomologyMap_cast_apply]
  have hΦ_u2x4 : cohomologyMap Φ 6 (cupProduct 2 4 uZ x₄) =
      cohomologyMap ContinuousMap.fst 6
        (cohomologyMap counit 6 (cupProduct 2 4 uE cx4)) +
      cupProduct 2 4
        (cohomologyMap ContinuousMap.fst 2 (cohomologyMap counit 2 uE))
        (cohomologyMap ContinuousMap.snd 4 eY) := by
    rw [cohomologyMap_cup24, hΦu2, hΦx4, map_add, ← cohomologyMap_cup24,
      ← hcx4, ← cohomologyMap_cup24]
  rw [map_add, map_smul, map_smul, hΦ_u3, hΦ_u2x4, hΦw, hcross, ← hcw, hcw_eq,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_add]
  abel

theorem psiLoopFiberKerSpan : PsiLoopFiberKerSpan := by
  intro S σ hS hσ ι ψ ext w hw
  obtain ⟨x₀, Φ, hΦ_bij, hΦ_u2_inl, hΦ_u2_inr, hΦ_x4_inr, hΦ_inr_fiber, hΦ_inl_fiber⟩ :=
    Split.Basic.psiLoopProdSplit S σ hS hσ ι ψ
  obtain ⟨hsplit2, hsplit4, hkun6⟩ :=
    Kunneth.Basic.psiLoopProdKunneth S σ hS hσ ι ψ x₀
  obtain ⟨huE_fiber, hE2_span, hE6_ker⟩ :=
    E2Prime.Basic.psiLoopE2PrimeProps S σ hS hσ ι ψ
  exact psiLoopFiberKerSpan_abstract Φ (geomRealCounit (psiLoopE2Prime S σ ι ψ))
    (psiLoopE2PrimeIncl S σ ι ψ) x₀ (psiLoopY45Base S σ ι ψ)
    (psiLoopU2 S σ ι ψ) (psiLoopU2Prime S σ ι ψ) ext.x₄ (psiLoopY45Class4 S σ ι ψ) w
    (hΦ_bij 6).1 (counit_cohomology_bijective (psiLoopE2Prime S σ ι ψ))
    hΦ_u2_inl hΦ_u2_inr (hΦ_x4_inr ext) (hΦ_inr_fiber 6 w hw)
    (fun c hc => hΦ_inl_fiber 6 w c hw hc)
    hsplit2 hsplit4 hkun6 (psiLoopY45_cohom_span S σ hS hσ ι ψ)
    huE_fiber hE2_span hE6_ker

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Basic
