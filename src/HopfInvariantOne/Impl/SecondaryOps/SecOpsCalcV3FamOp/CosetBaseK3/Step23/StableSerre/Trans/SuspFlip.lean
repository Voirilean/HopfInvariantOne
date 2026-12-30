import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic

/-!
# Suspension Identification, Orientation Flip Invariance, and Loop Reparametrization

Proves:
1. `sigma_eq_suspCohomMap`: any `SuspensionPropsV3` suspension isomorphism `σ` agrees with the
   canonical `suspCohomMap` (by `SuspUnique.Basic.suspensionUnique`).
2. `suspFlip_pullback_eq_self`: the suspension orientation flip `[x, t] ↦ [x, 1 - t]` acts as the
   identity on `H^{n+1}(ΣX; ℤ₂)` (also by `suspensionUnique`).
3. `evalLoopFlippedReparam`: the reparametrized flipped loop evaluation `[γ, t] ↦ γ(1 - max(0, 3t - 2))`
   maps `suspOpenLower (ΩK)` to `{b₀}` and is homotopic to `evalLoop K b₀ ∘ suspFlip (ΩK)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)

/-- Any natural suspension structure `σ` satisfying `SuspensionPropsV3` coincides pointwise with
the canonical `suspCohomMap`. -/
theorem sigma_eq_suspCohomMap
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n) (x : SingCohomology X n) :
    σ.susp n hn x = suspCohomMap (X := X) n x := by
  let hbij : ∀ {Y : Type} [TopologicalSpace Y] (k : ℕ), 1 ≤ k →
      Function.Bijective (suspCohomMap (X := Y) k) :=
    HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective
  let σ₀ : SuspensionStructure S :=
    HopfInvariantOne.Impl.SecondaryOps.SuspensionV2.suspensionStructure S hbij
  have hσ₀ : SuspensionPropsV3 S σ₀ :=
    ⟨⟨fun {Y} _ k m hm y =>
        HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.suspCohomMap_sq S hS k m hm y⟩,
     fun {Y Z} _ _ f m _ y =>
        HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.suspCohomMap_natural f m y⟩
  exact SuspUnique.Basic.suspensionUnique S S σ σ₀ hS hS hσ hσ₀ hn x

/-- Suspension orientation flip `[x, t] ↦ [x, 1 - t]`. -/
noncomputable def suspFlip (X : Type) [TopologicalSpace X] :
    C(Suspension X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, unitInterval.symm p.2))
    (by
      intro a b h
      cases h with
      | zero x₁ x₂ =>
        have h0 : unitInterval.symm (0 : unitInterval) = 1 := by
          apply Subtype.ext; simp [unitInterval.symm]
        change Quot.mk _ (x₁, unitInterval.symm 0) = Quot.mk _ (x₂, unitInterval.symm 0)
        rw [h0]
        exact Quot.sound (SuspRel.one x₁ x₂)
      | one x₁ x₂ =>
        have h1 : unitInterval.symm (1 : unitInterval) = 0 := by
          apply Subtype.ext; simp [unitInterval.symm]
        change Quot.mk _ (x₁, unitInterval.symm 1) = Quot.mk _ (x₂, unitInterval.symm 1)
        rw [h1]
        exact Quot.sound (SuspRel.zero x₁ x₂))
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_fst.prod_mk (unitInterval.continuous_symm.comp continuous_snd)))

lemma suspFlip_comp_self (X : Type) [TopologicalSpace X] :
    (suspFlip X).comp (suspFlip X) = ContinuousMap.id (Suspension X) := by
  ext z
  refine Quot.inductionOn z fun p => ?_
  dsimp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, suspFlip, ContinuousMap.coe_mk]
  have hss : unitInterval.symm (unitInterval.symm p.2) = p.2 := by
    apply Subtype.ext; simp [unitInterval.symm]
  rw [hss]

lemma suspFlip_comp_suspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (suspFlip Y).comp (suspMap f) = (suspMap f).comp (suspFlip X) := by
  ext z
  refine Quot.inductionOn z fun p => ?_
  dsimp only [ContinuousMap.comp_apply, suspFlip, suspMap, ContinuousMap.coe_mk]

private lemma cohomologyMap_cast_aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : SingCohomology Y m₁) :
    cohomologyMap f m₂ (cohomologyCast h y) = cohomologyCast h (cohomologyMap f m₁ y) := by
  subst h; rfl

/-- Over `ℤ₂`, the orientation flip `suspFlip X` induces the identity on `H^{n+1}(ΣX; ℤ₂)`
for all `n ≥ 1`. -/
theorem suspFlip_pullback_eq_self
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n) (x : SingCohomology X n) :
    cohomologyMap (suspFlip X) (n + 1) (σ.susp n hn x) = σ.susp n hn x := by
  have hflip_invol : ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ),
      (cohomologyMap (suspFlip Y) m).comp (cohomologyMap (suspFlip Y) m) = LinearMap.id := by
    intro Y _ m
    rw [← cohomologyMap_comp, suspFlip_comp_self, cohomologyMap_id]
  have hflip_bij : ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ),
      Function.Bijective (cohomologyMap (suspFlip Y) m) := by
    intro Y _ m
    have hi := hflip_invol Y m
    exact ⟨Function.LeftInverse.injective (fun a => by
             have h := LinearMap.congr_fun hi a; simpa using h),
           Function.RightInverse.surjective (fun a => by
             have h := LinearMap.congr_fun hi a; simpa using h)⟩
  let σ' : SuspensionStructure S :=
    { susp := fun {Y} _ m hm =>
        LinearEquiv.ofBijective
          ((cohomologyMap (suspFlip Y) (m + 1)).comp (σ.susp m hm).toLinearMap)
          ((hflip_bij Y (m + 1)).comp ⟨(σ.susp m hm).injective, (σ.susp m hm).surjective⟩) }
  have hσ' : SuspensionPropsV3 S σ' := by
    refine ⟨⟨?_⟩, ?_⟩
    · intro Y _ k m hm y
      change cohomologyCast (by omega : m + k + 1 = m + 1 + k)
          (cohomologyMap (suspFlip Y) (m + k + 1) (σ.susp (m + k) (by omega) (S.sq k m y))) =
        S.sq k (m + 1) (cohomologyMap (suspFlip Y) (m + 1) (σ.susp m hm y))
      rw [← cohomologyMap_cast_aux (suspFlip Y), hσ.props.susp_sq k m hm y,
          ← hS.natural k (suspFlip Y) (m + 1)]
    · intro Y Z _ _ f m hm y
      change cohomologyMap (suspFlip Y) (m + 1) (σ.susp m hm (cohomologyMap f m y)) =
        cohomologyMap (suspMap f) (m + 1)
          (cohomologyMap (suspFlip Z) (m + 1) (σ.susp m hm y))
      rw [hσ.2 f m hm y]
      have h1 := LinearMap.congr_fun
        (cohomologyMap_comp (f := suspFlip Y) (g := suspMap f) (m + 1)) (σ.susp m hm y)
      have h2 := LinearMap.congr_fun
        (cohomologyMap_comp (f := suspMap f) (g := suspFlip Z) (m + 1)) (σ.susp m hm y)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, ← suspFlip_comp_suspMap f, h2]
  exact SuspUnique.Basic.suspensionUnique S S σ' σ hS hS hσ' hσ hn x

/-! ### Reparametrization of the flipped loop evaluation -/

/-- Reparametrization `a(t) = max(0, 3t - 2)` on `I`, collapsing `[0, 2/3]` to `0` and fixing `1`. -/
noncomputable def reparamA (t : unitInterval) : unitInterval :=
  ⟨max 0 (3 * (t : ℝ) - 2), by
    have ht0 := t.2.1; have ht1 := t.2.2
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩⟩

lemma continuous_reparamA : Continuous reparamA := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)

lemma reparamA_zero_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 2 / 3) : reparamA t = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (3 * (t : ℝ) - 2) = 0
  exact max_eq_left (by linarith)

lemma reparamA_one : reparamA 1 = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (3 * (1 : ℝ) - 2) = 1
  norm_num

/-- Reparametrized flipped loop evaluation `Σ(ΩK) → K`, `[γ, t] ↦ γ(1 - a(t))`. -/
noncomputable def evalLoopFlippedReparam (K : Type) [TopologicalSpace K] (b₀ : K) :
    C(Suspension (LoopSpace K b₀), K) where
  toFun := Quot.lift
    (fun p : LoopSpace K b₀ × unitInterval => p.1.1 (unitInterval.symm (reparamA p.2)))
    (by
      intro a b h
      cases h with
      | zero γ₁ γ₂ =>
        change γ₁.1 (unitInterval.symm (reparamA 0)) = γ₂.1 (unitInterval.symm (reparamA 0))
        rw [reparamA_zero_of_le (by change (0 : ℝ) ≤ 2 / 3; norm_num)]
        have h0 : unitInterval.symm (0 : unitInterval) = 1 := by
          apply Subtype.ext; simp [unitInterval.symm]
        rw [h0, γ₁.2.2, γ₂.2.2]
      | one γ₁ γ₂ =>
        change γ₁.1 (unitInterval.symm (reparamA 1)) = γ₂.1 (unitInterval.symm (reparamA 1))
        rw [reparamA_one]
        have h1 : unitInterval.symm (1 : unitInterval) = 0 := by
          apply Subtype.ext; simp [unitInterval.symm]
        rw [h1, γ₁.2.1, γ₂.2.1])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk
        (unitInterval.continuous_symm.comp (continuous_reparamA.comp continuous_snd)))

lemma evalLoopFlippedReparam_mapsTo_lower (K : Type) [TopologicalSpace K] (b₀ : K) :
    Set.MapsTo (evalLoopFlippedReparam K b₀) (suspOpenLower (LoopSpace K b₀)) {b₀} := by
  intro z hz
  refine Quot.inductionOn z (fun p hp => ?_) hz
  change p.1.1 (unitInterval.symm (reparamA p.2)) = b₀
  have hlt : (p.2 : ℝ) < 2 / 3 := hp
  rw [reparamA_zero_of_le (le_of_lt hlt)]
  have h0 : unitInterval.symm (0 : unitInterval) = 1 := by
    apply Subtype.ext; simp [unitInterval.symm]
  rw [h0, p.1.2.2]

private noncomputable def reparamInterp (s t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (reparamA t : ℝ) + (s : ℝ) * (t : ℝ), by
    have hs0 := s.2.1; have hs1 := s.2.2
    have ha0 := (reparamA t).2.1; have ha1 := (reparamA t).2.2
    have ht0 := t.2.1; have ht1 := t.2.2
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) ha0) (mul_nonneg hs0 ht0), by nlinarith⟩⟩

private lemma continuous_reparamInterp :
    Continuous (fun p : unitInterval × unitInterval => reparamInterp p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ha : Continuous (fun p : unitInterval × unitInterval => (reparamA p.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_reparamA.comp continuous_snd)
  have ht : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub hs).mul ha).add (hs.mul ht)

private noncomputable def evalLoopReparamCurried (K : Type) [TopologicalSpace K] (b₀ : K) :
    C(Suspension (LoopSpace K b₀), C(unitInterval, K)) where
  toFun := Quot.lift
    (fun p : LoopSpace K b₀ × unitInterval =>
      ⟨fun s => p.1.1 (unitInterval.symm (reparamInterp s p.2)),
       p.1.1.continuous.comp
         (unitInterval.continuous_symm.comp
           (continuous_reparamInterp.comp (continuous_id.prod_mk continuous_const)))⟩)
    (by
      intro a b h
      cases h with
      | zero γ₁ γ₂ =>
        ext s
        have h0 : reparamInterp s 0 = 0 := by
          apply Subtype.ext
          change (1 - (s : ℝ)) * (reparamA 0 : ℝ) + (s : ℝ) * 0 = 0
          rw [reparamA_zero_of_le (by change (0 : ℝ) ≤ 2 / 3; norm_num)]
          simp
        change γ₁.1 (unitInterval.symm (reparamInterp s 0)) =
          γ₂.1 (unitInterval.symm (reparamInterp s 0))
        rw [h0]
        have hs0 : unitInterval.symm (0 : unitInterval) = 1 := by
          apply Subtype.ext; simp [unitInterval.symm]
        rw [hs0, γ₁.2.2, γ₂.2.2]
      | one γ₁ γ₂ =>
        ext s
        have h1 : reparamInterp s 1 = 1 := by
          apply Subtype.ext
          change (1 - (s : ℝ)) * (reparamA 1 : ℝ) + (s : ℝ) * 1 = 1
          rw [reparamA_one]
          change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1
          ring
        change γ₁.1 (unitInterval.symm (reparamInterp s 1)) =
          γ₂.1 (unitInterval.symm (reparamInterp s 1))
        rw [h1]
        have hs1 : unitInterval.symm (1 : unitInterval) = 0 := by
          apply Subtype.ext; simp [unitInterval.symm]
        rw [hs1, γ₁.2.1, γ₂.2.1])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
        (unitInterval.continuous_symm.comp
          (continuous_reparamInterp.comp
            (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)))))

/-- `evalLoopFlippedReparam K b₀` is homotopic to `(evalLoop K b₀).comp (suspFlip (ΩK))`. -/
noncomputable def evalLoopFlippedReparam_homotopy (K : Type) [TopologicalSpace K] (b₀ : K) :
    ContinuousMap.Homotopy
      (evalLoopFlippedReparam K b₀)
      ((evalLoop K b₀).comp (suspFlip (LoopSpace K b₀))) where
  toFun q := evalLoopReparamCurried K b₀ q.2 q.1
  continuous_toFun :=
    ContinuousEval.continuous_eval.comp
      (((evalLoopReparamCurried K b₀).continuous.comp continuous_snd).prod_mk continuous_fst)
  map_zero_left := fun z => by
    refine Quot.inductionOn z fun p => ?_
    dsimp only [evalLoopReparamCurried, evalLoopFlippedReparam, ContinuousMap.coe_mk]
    have h0 : reparamInterp 0 p.2 = reparamA p.2 := by
      apply Subtype.ext
      change (1 - (0 : ℝ)) * (reparamA p.2 : ℝ) + (0 : ℝ) * (p.2 : ℝ) = (reparamA p.2 : ℝ)
      ring
    rw [h0]
  map_one_left := fun z => by
    refine Quot.inductionOn z fun p => ?_
    dsimp only [evalLoopReparamCurried, evalLoop, suspFlip, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    have h1 : reparamInterp 1 p.2 = p.2 := by
      apply Subtype.ext
      change (1 - (1 : ℝ)) * (reparamA p.2 : ℝ) + (1 : ℝ) * (p.2 : ℝ) = (p.2 : ℝ)
      ring
    rw [h1]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
