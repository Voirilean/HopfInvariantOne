import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.ConeTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.SuspFlip
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.ConeProd
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.CharMap
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.RelCrossCup

/-!
# Non-Vanishing of the Relative Cup Product in `LoopP2 Y y₀`

Proves `LoopP2RelCupNonzero` (`M10M_BROWDER_X4_NONPRIM_P2_CUP`) by pulling back the relative cup
product `relCupToSumSucc 2 2 α₁ α₂` along the characteristic map
`loopP2CharMap : (Cone(ΩY) × Cone(ΩY); coneBase × Cone, Cone × coneBase) → (P₂(ΩY); U₁, U₂)`,
identifying the two axial factors with nonzero normalized relative classes on `(Cone(ΩY), coneBase)`
via `coneToSusp`, and applying `RelCrossCup.relCupToSumSucc_cross_ne_zero`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.ConeProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.CharMap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.RelCrossCup

noncomputable section

/-! ### Loop multiplication unit homotopies -/

private def loopMulR (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(LoopSpace Y y₀, LoopSpace Y y₀) :=
  (loopMul Y y₀).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (loopBasepoint y₀)))

private def loopMulL (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(LoopSpace Y y₀, LoopSpace Y y₀) :=
  (loopMul Y y₀).comp
    ((ContinuousMap.const _ (loopBasepoint y₀)).prodMk (ContinuousMap.id _))

private def loopMulR_htpy (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy (ContinuousMap.id (LoopSpace Y y₀)) (loopMulR Y y₀) := by
  let reparam : unitInterval × unitInterval → unitInterval := fun p =>
    ⟨min ((1 + (p.1 : ℝ)) * (p.2 : ℝ)) 1,
      le_min (mul_nonneg (by linarith [p.1.2.1]) p.2.2.1) zero_le_one,
      min_le_right _ _⟩
  have hrep : Continuous reparam :=
    Continuous.subtype_mk
      (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).min continuous_const) _
  let F : C((unitInterval × LoopSpace Y y₀) × unitInterval, Y) :=
    ⟨fun q => q.1.2.1 (reparam (q.1.1, q.2)),
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
          (hrep.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))⟩
  exact
    { toFun := fun p =>
        ⟨ContinuousMap.curry F p,
         by
           change p.2.1 (reparam (p.1, 0)) = y₀
           have h0 : reparam (p.1, 0) = 0 := by
             apply Subtype.ext; change min ((1 + (p.1 : ℝ)) * 0) 1 = 0; norm_num
           rw [h0, p.2.2.1],
         by
           change p.2.1 (reparam (p.1, 1)) = y₀
           have h1 : reparam (p.1, 1) = 1 := by
             apply Subtype.ext; change min ((1 + (p.1 : ℝ)) * 1) 1 = 1
             exact min_eq_right (by linarith [p.1.2.1])
           rw [h1, p.2.2.2]⟩
      continuous_toFun := Continuous.subtype_mk (ContinuousMap.curry F).continuous _
      map_zero_left := fun γ => by
        apply Subtype.ext; ext t
        change γ.1 (reparam (0, t)) = γ.1 t
        congr 1; apply Subtype.ext
        change min ((1 + (0 : ℝ)) * (t : ℝ)) 1 = (t : ℝ)
        rw [add_zero, one_mul, min_eq_left t.2.2]
      map_one_left := fun γ => by
        apply Subtype.ext; ext t
        change γ.1 (reparam (1, t)) =
          (if (t : ℝ) ≤ 1 / 2 then γ.1 (unitHalfLeft t) else (loopBasepoint y₀).1 (unitHalfRight t))
        split_ifs with h
        · congr 1; apply Subtype.ext
          change min ((1 + (1 : ℝ)) * (t : ℝ)) 1 = min (2 * (t : ℝ)) 1
          norm_num
        · have h1 : reparam (1, t) = 1 := by
            apply Subtype.ext; change min ((1 + (1 : ℝ)) * (t : ℝ)) 1 = 1
            exact min_eq_right (by linarith)
          rw [h1, γ.2.2]; rfl }

private def loopMulL_htpy (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy (ContinuousMap.id (LoopSpace Y y₀)) (loopMulL Y y₀) := by
  let reparam : unitInterval × unitInterval → unitInterval := fun p =>
    ⟨max ((1 + (p.1 : ℝ)) * (p.2 : ℝ) - (p.1 : ℝ)) 0,
      le_max_right _ _,
      max_le (by
        have h1 := p.1.2.1; have h2 := p.2.2.2
        nlinarith) zero_le_one⟩
  have hrep : Continuous reparam :=
    Continuous.subtype_mk
      ((((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_subtype_val.comp continuous_fst)).max continuous_const) _
  let F : C((unitInterval × LoopSpace Y y₀) × unitInterval, Y) :=
    ⟨fun q => q.1.2.1 (reparam (q.1.1, q.2)),
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
          (hrep.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))⟩
  exact
    { toFun := fun p =>
        ⟨ContinuousMap.curry F p,
         by
           change p.2.1 (reparam (p.1, 0)) = y₀
           have h0 : reparam (p.1, 0) = 0 := by
             apply Subtype.ext; change max ((1 + (p.1 : ℝ)) * 0 - (p.1 : ℝ)) 0 = 0
             exact max_eq_right (by linarith [p.1.2.1])
           rw [h0, p.2.2.1],
         by
           change p.2.1 (reparam (p.1, 1)) = y₀
           have h1 : reparam (p.1, 1) = 1 := by
             apply Subtype.ext; change max ((1 + (p.1 : ℝ)) * 1 - (p.1 : ℝ)) 0 = 1
             norm_num
           rw [h1, p.2.2.2]⟩
      continuous_toFun := Continuous.subtype_mk (ContinuousMap.curry F).continuous _
      map_zero_left := fun γ => by
        apply Subtype.ext; ext t
        change γ.1 (reparam (0, t)) = γ.1 t
        congr 1; apply Subtype.ext
        change max ((1 + (0 : ℝ)) * (t : ℝ) - 0) 0 = (t : ℝ)
        rw [add_zero, one_mul, sub_zero, max_eq_left t.2.1]
      map_one_left := fun γ => by
        apply Subtype.ext; ext t
        change γ.1 (reparam (1, t)) =
          (if (t : ℝ) ≤ 1 / 2 then (loopBasepoint y₀).1 (unitHalfLeft t) else γ.1 (unitHalfRight t))
        split_ifs with h
        · have h0 : reparam (1, t) = 0 := by
            apply Subtype.ext; change max ((1 + (1 : ℝ)) * (t : ℝ) - 1) 0 = 0
            exact max_eq_right (by linarith)
          rw [h0, γ.2.1]; rfl
        · congr 1; apply Subtype.ext
          change max ((1 + (1 : ℝ)) * (t : ℝ) - 1) 0 = max (2 * (t : ℝ) - 1) 0
          norm_num }

/-! ### Suspension reparametrization and normalization helpers -/

private lemma suspOpenLower_eq_loopP2 (X : Type) [TopologicalSpace X] :
    loopP2SuspOpenLower X = suspOpenLower X := by
  ext z
  induction z using Quot.ind with
  | _ p =>
      change (p.2 : ℝ) < 2 / 3 ↔ suspHeight (Quot.mk (SuspRel (X := X)) p) < 2 / 3
      rw [suspHeight_mk]

private lemma suspOpenUpper_eq_loopP2 (X : Type) [TopologicalSpace X] :
    loopP2SuspOpenUpper X = suspOpenUpper X := by
  ext z
  induction z using Quot.ind with
  | _ p =>
      change (1 / 3 : ℝ) < (p.2 : ℝ) ↔ 1 / 3 < suspHeight (Quot.mk (SuspRel (X := X)) p)
      rw [suspHeight_mk]

private lemma relToAbsMap_suspUpper_bijective {X : Type} [TopologicalSpace X] (x₀ : X)
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap (Suspension X) (suspOpenUpper X) (q + 1)) := by
  haveI : Subsingleton (SingCohomology ↥(suspOpenUpper X) q) := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact subsingleton_coho_suspOpenUpper x₀ q'
  haveI : Subsingleton (SingCohomology ↥(suspOpenUpper X) (q + 1)) :=
    subsingleton_coho_suspOpenUpper x₀ q
  exact relToAbsMap_bijective_of_subsingleton (suspOpenUpper X) q

/-- Suspension map induced by an interval reparametrization `τ : I → I` fixing endpoints (or swapping). -/
private def suspReparam {X : Type} [TopologicalSpace X] (f : C(X, X))
    (τ : C(unitInterval, unitInterval))
    (h0 : τ 0 = 0 ∨ τ 0 = 1) (h1 : τ 1 = 0 ∨ τ 1 = 1) :
    C(Suspension X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (f p.1, τ p.2))
    (fun _ _ h => by
      cases h with
      | zero x x' =>
          dsimp only
          rcases h0 with h0 | h0 <;> rw [h0]
          · exact Quot.sound (SuspRel.zero _ _)
          · exact Quot.sound (SuspRel.one _ _)
      | one x x' =>
          dsimp only
          rcases h1 with h1 | h1 <;> rw [h1]
          · exact Quot.sound (SuspRel.zero _ _)
          · exact Quot.sound (SuspRel.one _ _))
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp ((f.continuous.comp continuous_fst).prod_mk (τ.continuous.comp continuous_snd)))

private lemma suspReparam_mk {X : Type} [TopologicalSpace X] (f : C(X, X))
    (τ : C(unitInterval, unitInterval))
    (h0 : τ 0 = 0 ∨ τ 0 = 1) (h1 : τ 1 = 0 ∨ τ 1 = 1) (p : X × unitInterval) :
    suspReparam f τ h0 h1 (Quot.mk (SuspRel (X := X)) p) =
      Quot.mk (SuspRel (X := X)) (f p.1, τ p.2) := rfl

private def suspReparam_htpy {X : Type} [TopologicalSpace X]
    {f₀ f₁ : C(X, X)} (Hf : ContinuousMap.Homotopy f₀ f₁)
    {τ₀ τ₁ : C(unitInterval, unitInterval)}
    (h0 : τ₀ 0 = τ₁ 0 ∧ (τ₀ 0 = 0 ∨ τ₀ 0 = 1))
    (h1 : τ₀ 1 = τ₁ 1 ∧ (τ₀ 1 = 0 ∨ τ₀ 1 = 1)) :
    ContinuousMap.Homotopy
      (suspReparam f₀ τ₀ h0.2 h1.2)
      (suspReparam f₁ τ₁ (h0.1 ▸ h0.2) (h1.1 ▸ h1.2)) := by
  let interp : unitInterval × unitInterval → unitInterval := fun q =>
    ⟨(1 - (q.1 : ℝ)) * (τ₀ q.2 : ℝ) + (q.1 : ℝ) * (τ₁ q.2 : ℝ),
      add_nonneg (mul_nonneg (by linarith [q.1.2.2]) (τ₀ q.2).2.1)
        (mul_nonneg q.1.2.1 (τ₁ q.2).2.1),
      by
        have ha := q.1.2.1; have hb := q.1.2.2
        have hτ0 := (τ₀ q.2).2.2; have hτ1 := (τ₁ q.2).2.2
        nlinarith⟩
  have hinterp : Continuous interp :=
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (τ₀.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (τ₁.continuous.comp continuous_snd)))) _
  let F : C((X × unitInterval) × unitInterval, Suspension X) :=
    ⟨fun q => Quot.mk (SuspRel (X := X)) (Hf (q.2, q.1.1), interp (q.2, q.1.2)),
      continuous_quot_mk.comp
        ((Hf.continuous.comp (continuous_snd.prod_mk (continuous_fst.comp continuous_fst))).prod_mk
          (hinterp.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst))))⟩
  let G : C(Suspension X, C(unitInterval, Suspension X)) :=
    ⟨Quot.lift (ContinuousMap.curry F) (fun _ _ h => by
      cases h with
      | zero x x' =>
          ext u
          have hi : interp (u, 0) = τ₀ 0 := by
            apply Subtype.ext
            change (1 - (u : ℝ)) * (τ₀ 0 : ℝ) + (u : ℝ) * (τ₁ 0 : ℝ) = (τ₀ 0 : ℝ)
            rw [← h0.1]; ring
          change Quot.mk (SuspRel (X := X)) (Hf (u, x), interp (u, 0)) =
            Quot.mk (SuspRel (X := X)) (Hf (u, x'), interp (u, 0))
          rw [hi]
          rcases h0.2 with h0' | h0' <;> rw [h0']
          · exact Quot.sound (SuspRel.zero _ _)
          · exact Quot.sound (SuspRel.one _ _)
      | one x x' =>
          ext u
          have hi : interp (u, 1) = τ₀ 1 := by
            apply Subtype.ext
            change (1 - (u : ℝ)) * (τ₀ 1 : ℝ) + (u : ℝ) * (τ₁ 1 : ℝ) = (τ₀ 1 : ℝ)
            rw [← h1.1]; ring
          change Quot.mk (SuspRel (X := X)) (Hf (u, x), interp (u, 1)) =
            Quot.mk (SuspRel (X := X)) (Hf (u, x'), interp (u, 1))
          rw [hi]
          rcases h1.2 with h1' | h1' <;> rw [h1']
          · exact Quot.sound (SuspRel.zero _ _)
          · exact Quot.sound (SuspRel.one _ _)),
      continuous_quot_lift _ (ContinuousMap.curry F).continuous⟩
  exact
    { toFun := fun p => G p.2 p.1
      continuous_toFun :=
        continuous_eval.comp ((G.continuous.comp continuous_snd).prod_mk continuous_fst)
      map_zero_left := fun z => by
        induction z using Quot.ind with
        | _ p =>
            simp only [G, F, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
            congr 1; apply Prod.ext
            · exact Hf.map_zero_left p.1
            · apply Subtype.ext; change (1 - (0 : ℝ)) * (τ₀ p.2 : ℝ) + 0 * (τ₁ p.2 : ℝ) = _; ring
      map_one_left := fun z => by
        induction z using Quot.ind with
        | _ p =>
            simp only [G, F, suspReparam, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
            congr 1; apply Prod.ext
            · exact Hf.map_one_left p.1
            · apply Subtype.ext; change (1 - (1 : ℝ)) * (τ₀ p.2 : ℝ) + 1 * (τ₁ p.2 : ℝ) = _; ring }

/-- Any relative class in `H^{m+1}(X, {x₀}; ℤ₂)` (`m ≥ 1`) admits a normalized relative cocycle. -/
private lemma exists_normalized_rel_cocycle_singleton {X : Type} [TopologicalSpace X]
    (x₀ : X) {m : ℕ} (hm : 1 ≤ m) (w : RelSingCohomology X ({x₀} : Set X) (m + 1)) :
    ∃ φ : LinearMap.ker (relCoboundary X ({x₀} : Set X) (m + 1)),
      (Submodule.Quotient.mk φ : RelSingCohomology X ({x₀} : Set X) (m + 1)) = w ∧
      IsNormalizedCochain φ.1.1 := by
  obtain ⟨z, hz_eq, hz_norm⟩ := exists_normalized_cocycle (by omega : 1 ≤ m + 1)
    (relToAbsMap X ({x₀} : Set X) (m + 1) w)
  have hvan : ∀ σ : SingSimplex X (m + 1), Set.range σ ⊆ ({x₀} : Set X) → z.1 σ = 0 := by
    intro σ hσ
    let α : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk 0 :=
      SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
    have hnotinj : ¬ Function.Injective α.toOrderHom := by
      intro hinj
      have h01 : (0 : Fin (m + 2)) = ⟨1, by omega⟩ := hinj (by rfl)
      exact absurd (congrArg Fin.val h01) (by simp)
    let τ : SingSimplex X 0 := ContinuousMap.const (StdSimplex 0) x₀
    have hcomp : σ = τ.comp (SimplexCategory.toTop.map α) := by
      ext t
      have ht : σ t ∈ ({x₀} : Set X) := hσ ⟨t, rfl⟩
      exact ht
    rw [hcomp]
    exact hz_norm α hnotinj τ
  let φ : LinearMap.ker (relCoboundary X ({x₀} : Set X) (m + 1)) :=
    ⟨⟨z.1, hvan⟩, by
      apply Subtype.ext; exact z.2⟩
  refine ⟨φ, ?_, ?_⟩
  · apply (relToAbsMap_singleton_bijective x₀ m hm).1
    exact hz_eq
  · intro k σ α hnotinj
    exact hz_norm α hnotinj σ

/-- Pullback of a normalized relative cocycle along a pair map is again normalized. -/
private lemma relCochain_pullback_normalized {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {m : ℕ}
    (φ : LinearMap.ker (relCoboundary Y B (m + 1))) (hφ : IsNormalizedCochain φ.1.1) :
    ∃ ψ : LinearMap.ker (relCoboundary X A (m + 1)),
      (Submodule.Quotient.mk ψ : RelSingCohomology X A (m + 1)) =
        relCohomologyMap f hf (m + 1) (Submodule.Quotient.mk φ : RelSingCohomology Y B (m + 1)) ∧
      IsNormalizedCochain ψ.1.1 := by
  let ψ : LinearMap.ker (relCoboundary X A (m + 1)) :=
    ⟨⟨cochainPullback f (m + 1) φ.1.1, fun σ hσ =>
        φ.1.2 (f.comp σ) (by rintro _ ⟨t, rfl⟩; exact hf (hσ ⟨t, rfl⟩))⟩,
     by
       apply Subtype.ext
       funext σ
       have h0 : coboundary Y (m + 1) φ.1.1 (f.comp σ) = 0 := by
         have hφ0 : coboundary Y (m + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
         rw [hφ0]; rfl
       simpa [coboundary, cochainPullback, ContinuousMap.comp_assoc] using h0⟩
  refine ⟨ψ, rfl, ?_⟩
  intro k σ α hnotinj
  change φ.1.1 (f.comp (σ.comp (SimplexCategory.toTop.map α))) = 0
  have hassoc : f.comp (σ.comp (SimplexCategory.toTop.map α)) =
      (f.comp σ).comp (SimplexCategory.toTop.map α) := by ext t; rfl
  rw [hassoc]
  exact hφ (f.comp σ) α hnotinj

/-! ### Main theorem `loopP2RelCupNonzero` -/

private lemma exists_charMap_pullback_cocycle_lower
    (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (zP : SingCohomology (LoopP2 Y y₀) 3)
    (α₁ : RelSingCohomology (LoopP2 Y y₀) (loopP2OpenLower Y y₀) 3)
    (hα₁ : relToAbsMap (LoopP2 Y y₀) (loopP2OpenLower Y y₀) 3 α₁ = zP)
    (hInr_ne : cohomologyMap (loopP2Inr Y y₀) 3 zP ≠ 0) :
    ∃ (φ : LinearMap.ker (relCoboundary (Cone (LoopSpace Y y₀)) (coneBase (LoopSpace Y y₀)) 3)),
      IsNormalizedCochain φ.1.1 ∧
      (Submodule.Quotient.mk φ : RelSingCohomology (Cone (LoopSpace Y y₀)) (coneBase (LoopSpace Y y₀)) 3) ≠ 0 ∧
      relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_lower Y y₀) 3 α₁ =
        relCohomologyMap (ContinuousMap.fst : C(Cone (LoopSpace Y y₀) × Cone (LoopSpace Y y₀), Cone (LoopSpace Y y₀)))
          coneFst_mapsTo 3 (Submodule.Quotient.mk φ) := by
  let X := LoopSpace Y y₀
  let e := loopBasepoint y₀
  have hInr_L : Set.MapsTo (loopP2Inr Y y₀) (suspOpenLower X) (loopP2OpenLower Y y₀) := by
    intro z hz; rw [← suspOpenLower_eq_loopP2] at hz; exact Or.inr ⟨z, rfl, hz⟩
  let α₁' : RelSingCohomology (Suspension X) (suspOpenLower X) 3 :=
    relCohomologyMap (loopP2Inr Y y₀) hInr_L 3 α₁
  have hα₁'_abs : relToAbsMap (Suspension X) (suspOpenLower X) 3 α₁' =
      cohomologyMap (loopP2Inr Y y₀) 3 zP := by
    rw [relToAbsMap_natural, hα₁]
  let τL : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩,
      Continuous.subtype_mk
        (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _⟩
  let stretchL := suspReparam (ContinuousMap.id X) τL
    (Or.inl (by apply Subtype.ext; change max 0 (2 * (0 : ℝ) - 1) = 0; norm_num))
    (Or.inr (by apply Subtype.ext; change max 0 (2 * (1 : ℝ) - 1) = 1; norm_num))
  have hstretchL_maps : Set.MapsTo stretchL (suspOpenLower X) (suspOpenLower X) := by
    intro z hz
    induction z using Quot.ind with
    | _ p =>
        rcases p with ⟨x, t⟩
        change suspHeight (Quot.mk (SuspRel (X := X)) (x, t)) < 2 / 3 at hz
        rw [suspHeight_mk] at hz
        dsimp only [stretchL]
        rw [suspReparam_mk]
        change suspHeight (Quot.mk (SuspRel (X := X)) (x, τL t)) < 2 / 3
        rw [suspHeight_mk]
        change max 0 (2 * (t : ℝ) - 1) < 2 / 3
        exact max_lt (by norm_num) (by linarith)
  have hstretchL_id : relCohomologyMap stretchL hstretchL_maps 3 α₁' = α₁' := by
    apply (relToAbsMap_suspLower_bijective' e 2 (by decide)).1
    rw [relToAbsMap_natural]
    have hH := suspReparam_htpy (ContinuousMap.Homotopy.refl (ContinuousMap.id X))
      (τ₀ := ContinuousMap.id unitInterval) (τ₁ := τL)
      ⟨by apply Subtype.ext; change (0 : ℝ) = max 0 (2 * 0 - 1); norm_num, Or.inl rfl⟩
      ⟨by apply Subtype.ext; change (1 : ℝ) = max 0 (2 * 1 - 1); norm_num, Or.inr rfl⟩
    have hid_eq : suspReparam (ContinuousMap.id X) (ContinuousMap.id unitInterval) (Or.inl rfl) (Or.inr rfl) =
        ContinuousMap.id (Suspension X) := by
      ext z; induction z using Quot.ind with | _ p => rfl
    have hcoh := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hH 3
    rw [hid_eq, cohomologyMap_id] at hcoh
    rw [← hcoh]; rfl
  let τ₁ : C(unitInterval, unitInterval) :=
    ⟨fun r => τL (sliceLCoord r), τL.continuous.comp (Continuous.subtype_mk
      (continuous_const.div (continuous_aCoord.add continuous_const) fun r => by linarith [aCoord_nonneg r]) _)⟩
  have hτ₁0 : τ₁ 0 = 1 := by
    apply Subtype.ext; change max 0 (2 * (1 / (aCoord 0 + 1)) - 1) = 1; rw [aCoord_zero]; norm_num
  have hτ₁1 : τ₁ 1 = 0 := by
    apply Subtype.ext; change max 0 (2 * (1 / (aCoord 1 + 1)) - 1) = 0; rw [aCoord_one]; norm_num
  let g₁ := suspReparam (loopMulR Y y₀) τ₁ (Or.inr hτ₁0) (Or.inl hτ₁1)
  have hg₁_maps : Set.MapsTo g₁ ({suspNorth e} : Set (Suspension X)) (suspOpenLower X) := by
    rintro z rfl
    dsimp only [g₁, suspNorth]
    rw [suspReparam_mk]
    change suspHeight (Quot.mk (SuspRel (X := X)) (loopMulR Y y₀ e, τ₁ 1)) < 2 / 3
    rw [suspHeight_mk, hτ₁1]; norm_num
  have hg₁_comp : stretchL.comp (charSliceL Y y₀) = g₁.comp (coneToSusp X) := by
    ext c; induction c using Quot.ind with
    | _ p =>
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
        have h1 : charSliceL Y y₀ (Quot.mk (ConeRel (LoopSpace Y y₀)) p) =
            Quot.mk (SuspRel (X := X)) (loopMul Y y₀ (p.1, e), sliceLCoord p.2) := rfl
        have h2 : coneToSusp X (Quot.mk (ConeRel (LoopSpace Y y₀)) p) =
            Quot.mk (SuspRel (X := X)) p := rfl
        rw [h1, h2]
        dsimp only [stretchL, g₁]
        rw [suspReparam_mk, suspReparam_mk]; rfl
  let γ₁ : RelSingCohomology (Suspension X) ({suspNorth e} : Set (Suspension X)) 3 :=
    relCohomologyMap g₁ hg₁_maps 3 α₁'
  have hγ₁_ne : γ₁ ≠ 0 := by
    intro h0
    have habs : cohomologyMap g₁ 3 (cohomologyMap (loopP2Inr Y y₀) 3 zP) = 0 := by
      rw [← hα₁'_abs, ← relToAbsMap_natural g₁ hg₁_maps 3]
      change relToAbsMap (Suspension X) ({suspNorth e} : Set (Suspension X)) 3 γ₁ = 0
      rw [h0, map_zero]
    let τFlip : C(unitInterval, unitInterval) :=
      ⟨fun t => unitInterval.symm t, unitInterval.continuous_symm⟩
    have hH1 := suspReparam_htpy (loopMulR_htpy Y y₀) (τ₀ := τFlip) (τ₁ := τ₁)
      ⟨by rw [hτ₁0]; apply Subtype.ext; simp [τFlip], Or.inr (by apply Subtype.ext; simp [τFlip])⟩
      ⟨by rw [hτ₁1]; apply Subtype.ext; simp [τFlip], Or.inl (by apply Subtype.ext; simp [τFlip])⟩
    have hflip_eq : suspReparam (ContinuousMap.id X) τFlip
        (Or.inr (by apply Subtype.ext; simp [τFlip]))
        (Or.inl (by apply Subtype.ext; simp [τFlip])) = suspFlip X := by
      ext z; induction z using Quot.ind with | _ p => rfl
    have hcoh1 := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hH1 3
    rw [hflip_eq] at hcoh1
    have hflip0 : cohomologyMap (suspFlip X) 3 (cohomologyMap (loopP2Inr Y y₀) 3 zP) = 0 := by
      rw [hcoh1]; exact habs
    have hinv : cohomologyMap (suspFlip X) 3
        (cohomologyMap (suspFlip X) 3 (cohomologyMap (loopP2Inr Y y₀) 3 zP)) =
        cohomologyMap (loopP2Inr Y y₀) 3 zP := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, suspFlip_comp_self, cohomologyMap_id]; rfl
    rw [hflip0, map_zero] at hinv
    exact hInr_ne hinv.symm
  obtain ⟨φ₀, hφ₀_eq, hφ₀_norm⟩ := exists_normalized_rel_cocycle_singleton (suspNorth e) (by decide : 1 ≤ 2) γ₁
  obtain ⟨φ, hφ_eq, hφ_norm⟩ := relCochain_pullback_normalized (coneToSusp X) (coneToSusp_mapsTo e) φ₀ hφ₀_norm
  rw [hφ₀_eq] at hφ_eq
  have hφ_ne : (Submodule.Quotient.mk φ : RelSingCohomology (Cone X) (coneBase X) 3) ≠ 0 := by
    rw [hφ_eq]; intro h0
    apply hγ₁_ne
    exact (coneToSusp_relCohomologyMap_bijective e 2 (by decide)).1 (by rw [h0, map_zero])
  have hcharSliceL_maps : Set.MapsTo (charSliceL Y y₀) (coneBase X) (suspOpenLower X) := by
    rintro _ ⟨γ, rfl⟩
    have hval : charSliceL Y y₀ (Quot.mk (ConeRel X) (γ, 1)) =
        Quot.mk (SuspRel (X := X)) (loopMul Y y₀ (γ, e), sliceLCoord 1) := rfl
    rw [hval]
    change suspHeight (Quot.mk (SuspRel (X := X)) (loopMul Y y₀ (γ, e), sliceLCoord 1)) < 2 / 3
    rw [suspHeight_mk]
    change 1 / (aCoord 1 + 1) < 2 / 3
    rw [aCoord_one]; norm_num
  have hpull1 : relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_lower Y y₀) 3 α₁ =
      relCohomologyMap (ContinuousMap.fst : C(Cone X × Cone X, Cone X)) coneFst_mapsTo 3
        (Submodule.Quotient.mk φ) := by
    rw [relCohomologyMap_coneFst_slice_eq e 3
      (relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_lower Y y₀) 3 α₁)]
    congr 1
    have hstep1 : relCohomologyMap (coneSliceL e) (coneSliceL_mapsTo e) 3
        (relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_lower Y y₀) 3 α₁) =
        relCohomologyMap (charSliceL Y y₀) hcharSliceL_maps 3 α₁' := by
      have h1 := LinearMap.congr_fun
        (relCohomologyMap_congr_eq (loopP2CharMap_comp_coneSliceL Y y₀)
          ((loopP2CharMap_mapsTo_lower Y y₀).comp (coneSliceL_mapsTo e))
          (hInr_L.comp hcharSliceL_maps) 3) α₁
      rw [relCohomologyMap_comp, relCohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h1
      exact h1
    have hstep2 : relCohomologyMap (charSliceL Y y₀) hcharSliceL_maps 3 α₁' =
        relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo e) 3 γ₁ := by
      have h2 := LinearMap.congr_fun
        (relCohomologyMap_congr_eq hg₁_comp
          (hstretchL_maps.comp hcharSliceL_maps)
          (hg₁_maps.comp (coneToSusp_mapsTo e)) 3) α₁'
      rw [relCohomologyMap_comp, relCohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        hstretchL_id] at h2
      exact h2
    rw [hstep1, hstep2, ← hφ_eq]
  exact ⟨φ, hφ_norm, hφ_ne, hpull1⟩

private lemma exists_charMap_pullback_cocycle_upper
    (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (zP : SingCohomology (LoopP2 Y y₀) 3)
    (α₂ : RelSingCohomology (LoopP2 Y y₀) (loopP2OpenUpper Y y₀) 3)
    (hα₂ : relToAbsMap (LoopP2 Y y₀) (loopP2OpenUpper Y y₀) 3 α₂ = zP)
    (hInr_ne : cohomologyMap (loopP2Inr Y y₀) 3 zP ≠ 0) :
    ∃ (ψ : LinearMap.ker (relCoboundary (Cone (LoopSpace Y y₀)) (coneBase (LoopSpace Y y₀)) 3)),
      IsNormalizedCochain ψ.1.1 ∧
      (Submodule.Quotient.mk ψ : RelSingCohomology (Cone (LoopSpace Y y₀)) (coneBase (LoopSpace Y y₀)) 3) ≠ 0 ∧
      relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_upper Y y₀) 3 α₂ =
        relCohomologyMap (ContinuousMap.snd : C(Cone (LoopSpace Y y₀) × Cone (LoopSpace Y y₀), Cone (LoopSpace Y y₀)))
          coneSnd_mapsTo 3 (Submodule.Quotient.mk ψ) := by
  let X := LoopSpace Y y₀
  let e := loopBasepoint y₀
  have hInr_U : Set.MapsTo (loopP2Inr Y y₀) (suspOpenUpper X) (loopP2OpenUpper Y y₀) := by
    intro z hz; rw [← suspOpenUpper_eq_loopP2] at hz; exact Or.inr ⟨z, rfl, hz⟩
  let α₂' : RelSingCohomology (Suspension X) (suspOpenUpper X) 3 :=
    relCohomologyMap (loopP2Inr Y y₀) hInr_U 3 α₂
  have hα₂'_abs : relToAbsMap (Suspension X) (suspOpenUpper X) 3 α₂' =
      cohomologyMap (loopP2Inr Y y₀) 3 zP := by
    rw [relToAbsMap_natural, hα₂]
  let τU : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩,
      Continuous.subtype_mk
        (continuous_const.min (continuous_const.mul continuous_subtype_val)) _⟩
  let stretchU := suspReparam (ContinuousMap.id X) τU
    (Or.inl (by apply Subtype.ext; change min 1 (2 * (0 : ℝ)) = 0; norm_num))
    (Or.inr (by apply Subtype.ext; change min 1 (2 * (1 : ℝ)) = 1; norm_num))
  have hstretchU_maps : Set.MapsTo stretchU (suspOpenUpper X) (suspOpenUpper X) := by
    intro z hz
    induction z using Quot.ind with
    | _ p =>
        rcases p with ⟨x, t⟩
        change 1 / 3 < suspHeight (Quot.mk (SuspRel (X := X)) (x, t)) at hz
        rw [suspHeight_mk] at hz
        dsimp only [stretchU]
        rw [suspReparam_mk]
        change 1 / 3 < suspHeight (Quot.mk (SuspRel (X := X)) (x, τU t))
        rw [suspHeight_mk]
        change 1 / 3 < min 1 (2 * (t : ℝ))
        exact lt_min (by norm_num) (by linarith)
  have hstretchU_id : relCohomologyMap stretchU hstretchU_maps 3 α₂' = α₂' := by
    apply (relToAbsMap_suspUpper_bijective e 2 (by decide)).1
    rw [relToAbsMap_natural]
    have hH := suspReparam_htpy (ContinuousMap.Homotopy.refl (ContinuousMap.id X))
      (τ₀ := ContinuousMap.id unitInterval) (τ₁ := τU)
      ⟨by apply Subtype.ext; change (0 : ℝ) = min 1 (2 * 0); norm_num, Or.inl rfl⟩
      ⟨by apply Subtype.ext; change (1 : ℝ) = min 1 (2 * 1); norm_num, Or.inr rfl⟩
    have hid_eq : suspReparam (ContinuousMap.id X) (ContinuousMap.id unitInterval) (Or.inl rfl) (Or.inr rfl) =
        ContinuousMap.id (Suspension X) := by
      ext z; induction z using Quot.ind with | _ p => rfl
    have hcoh := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hH 3
    rw [hid_eq, cohomologyMap_id] at hcoh
    rw [← hcoh]; rfl
  let τ₂ : C(unitInterval, unitInterval) :=
    ⟨fun r => τU (sliceRCoord r), τU.continuous.comp (Continuous.subtype_mk
      (continuous_aCoord.div (continuous_const.add continuous_aCoord) fun r => by linarith [aCoord_nonneg r]) _)⟩
  have hτ₂0 : τ₂ 0 = 0 := by
    apply Subtype.ext; change min 1 (2 * (aCoord 0 / (1 + aCoord 0))) = 0; rw [aCoord_zero]; norm_num
  have hτ₂1 : τ₂ 1 = 1 := by
    apply Subtype.ext; change min 1 (2 * (aCoord 1 / (1 + aCoord 1))) = 1; rw [aCoord_one]; norm_num
  let g₂ := suspReparam (loopMulL Y y₀) τ₂ (Or.inl hτ₂0) (Or.inr hτ₂1)
  have hg₂_maps : Set.MapsTo g₂ ({suspNorth e} : Set (Suspension X)) (suspOpenUpper X) := by
    rintro z rfl
    dsimp only [g₂, suspNorth]
    rw [suspReparam_mk]
    change 1 / 3 < suspHeight (Quot.mk (SuspRel (X := X)) (loopMulL Y y₀ e, τ₂ 1))
    rw [suspHeight_mk, hτ₂1]; norm_num
  have hg₂_comp : stretchU.comp (charSliceR Y y₀) = g₂.comp (coneToSusp X) := by
    ext c; induction c using Quot.ind with
    | _ p =>
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
        have h1 : charSliceR Y y₀ (Quot.mk (ConeRel (LoopSpace Y y₀)) p) =
            Quot.mk (SuspRel (X := X)) (loopMul Y y₀ (e, p.1), sliceRCoord p.2) := rfl
        have h2 : coneToSusp X (Quot.mk (ConeRel (LoopSpace Y y₀)) p) =
            Quot.mk (SuspRel (X := X)) p := rfl
        rw [h1, h2]
        dsimp only [stretchU, g₂]
        rw [suspReparam_mk, suspReparam_mk]; rfl
  let γ₂ : RelSingCohomology (Suspension X) ({suspNorth e} : Set (Suspension X)) 3 :=
    relCohomologyMap g₂ hg₂_maps 3 α₂'
  have hγ₂_ne : γ₂ ≠ 0 := by
    intro h0
    have habs : cohomologyMap g₂ 3 (cohomologyMap (loopP2Inr Y y₀) 3 zP) = 0 := by
      rw [← hα₂'_abs, ← relToAbsMap_natural g₂ hg₂_maps 3]
      change relToAbsMap (Suspension X) ({suspNorth e} : Set (Suspension X)) 3 γ₂ = 0
      rw [h0, map_zero]
    have hH2 := suspReparam_htpy (loopMulL_htpy Y y₀) (τ₀ := ContinuousMap.id unitInterval) (τ₁ := τ₂)
      ⟨hτ₂0.symm, Or.inl rfl⟩ ⟨hτ₂1.symm, Or.inr rfl⟩
    have hid_eq : suspReparam (ContinuousMap.id X) (ContinuousMap.id unitInterval) (Or.inl rfl) (Or.inr rfl) =
        ContinuousMap.id (Suspension X) := by
      ext z; induction z using Quot.ind with | _ p => rfl
    have hcoh2 := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hH2 3
    rw [hid_eq, cohomologyMap_id] at hcoh2
    rw [← hcoh2] at habs
    exact hInr_ne habs
  obtain ⟨ψ₀, hψ₀_eq, hψ₀_norm⟩ := exists_normalized_rel_cocycle_singleton (suspNorth e) (by decide : 1 ≤ 2) γ₂
  obtain ⟨ψ, hψ_eq, hψ_norm⟩ := relCochain_pullback_normalized (coneToSusp X) (coneToSusp_mapsTo e) ψ₀ hψ₀_norm
  rw [hψ₀_eq] at hψ_eq
  have hψ_ne : (Submodule.Quotient.mk ψ : RelSingCohomology (Cone X) (coneBase X) 3) ≠ 0 := by
    rw [hψ_eq]; intro h0
    apply hγ₂_ne
    exact (coneToSusp_relCohomologyMap_bijective e 2 (by decide)).1 (by rw [h0, map_zero])
  have hcharSliceR_maps : Set.MapsTo (charSliceR Y y₀) (coneBase X) (suspOpenUpper X) := by
    rintro _ ⟨γ, rfl⟩
    have hval : charSliceR Y y₀ (Quot.mk (ConeRel X) (γ, 1)) =
        Quot.mk (SuspRel (X := X)) (loopMul Y y₀ (e, γ), sliceRCoord 1) := rfl
    rw [hval]
    change 1 / 3 < suspHeight (Quot.mk (SuspRel (X := X)) (loopMul Y y₀ (e, γ), sliceRCoord 1))
    rw [suspHeight_mk]
    change 1 / 3 < aCoord 1 / (1 + aCoord 1)
    rw [aCoord_one]; norm_num
  have hpull2 : relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_upper Y y₀) 3 α₂ =
      relCohomologyMap (ContinuousMap.snd : C(Cone X × Cone X, Cone X)) coneSnd_mapsTo 3
        (Submodule.Quotient.mk ψ) := by
    rw [relCohomologyMap_coneSnd_slice_eq e 3
      (relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_upper Y y₀) 3 α₂)]
    congr 1
    have hstep1 : relCohomologyMap (coneSliceR e) (coneSliceR_mapsTo e) 3
        (relCohomologyMap (loopP2CharMap Y y₀) (loopP2CharMap_mapsTo_upper Y y₀) 3 α₂) =
        relCohomologyMap (charSliceR Y y₀) hcharSliceR_maps 3 α₂' := by
      have h1 := LinearMap.congr_fun
        (relCohomologyMap_congr_eq (loopP2CharMap_comp_coneSliceR Y y₀)
          ((loopP2CharMap_mapsTo_upper Y y₀).comp (coneSliceR_mapsTo e))
          (hInr_U.comp hcharSliceR_maps) 3) α₂
      rw [relCohomologyMap_comp, relCohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h1
      exact h1
    have hstep2 : relCohomologyMap (charSliceR Y y₀) hcharSliceR_maps 3 α₂' =
        relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo e) 3 γ₂ := by
      have h2 := LinearMap.congr_fun
        (relCohomologyMap_congr_eq hg₂_comp
          (hstretchU_maps.comp hcharSliceR_maps)
          (hg₂_maps.comp (coneToSusp_mapsTo e)) 3) α₂'
      rw [relCohomologyMap_comp, relCohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        hstretchU_id] at h2
      exact h2
    rw [hstep1, hstep2, ← hψ_eq]
  exact ⟨ψ, hψ_norm, hψ_ne, hpull2⟩

theorem loopP2RelCupNonzero : LoopP2RelCupNonzero := by
  intro S σ hS hσ Y _ y₀ zP α₁ α₂ hα₁ hα₂ hzP_ne
  have hInr_ne : cohomologyMap (loopP2Inr Y y₀) 3 zP ≠ 0 := by
    intro h0; apply hzP_ne; rw [h0, map_zero]
  obtain ⟨φ, hφ_norm, hφ_ne, hpull1⟩ :=
    exists_charMap_pullback_cocycle_lower Y y₀ zP α₁ hα₁ hInr_ne
  obtain ⟨ψ, hψ_norm, hψ_ne, hpull2⟩ :=
    exists_charMap_pullback_cocycle_upper Y y₀ zP α₂ hα₂ hInr_ne
  intro hzero
  have hnat := relSumCohomologyMap_relCupToSumSucc (loopP2CharMap Y y₀)
    (loopP2CharMap_mapsTo_lower Y y₀) (loopP2CharMap_mapsTo_upper Y y₀) 2 2 α₁ α₂
  rw [hzero, map_zero, hpull1, hpull2] at hnat
  exact relCupToSumSucc_cross_ne_zero 2 2 φ hφ_norm hφ_ne ψ hψ_norm hψ_ne hnat.symm

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.Basic
