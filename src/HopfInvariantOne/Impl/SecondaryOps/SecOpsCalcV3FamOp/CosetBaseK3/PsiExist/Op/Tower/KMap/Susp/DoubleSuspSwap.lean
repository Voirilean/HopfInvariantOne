import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.SuspCocycle

/-!
# Double-Suspension Coordinate Swap in `ℤ/2`-Cohomology

Proves:
1. `suspFlip_cohomologyMap_eq_id`: reversing the suspension coordinate `[z, t] ↦ [z, 1 - t]`
   induces the identity on `H^{n+1}(Σ Z; ℤ/2)` for all `n ≥ 1`.
2. `doubleSusp_swap_cohomologyMap`: for any `F : X × I × I → Y` sending `X × ∂(I × I)` to a
   single basepoint `y₀`, the two induced maps `F₁ [[x, s], t] = F (x, s, t)` and
   `F₂ [[x, t], s] = F (x, s, t)` on `Σ (Σ X)` induce the same map on `H^{n+2}(-; ℤ/2)` (`n ≥ 1`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-- Reversing the suspension coordinate `[z, t] ↦ [z, 1 - t]`. -/
def suspFlip (Z : Type) [TopologicalSpace Z] : C(Suspension Z, Suspension Z) where
  toFun := Quot.lift
    (fun p : Z × unitInterval => Quot.mk (SuspRel (X := Z)) (p.1, unitInterval.symm p.2))
    (by
      intro a b hab
      cases hab with
      | zero x x' =>
        dsimp only
        rw [unitInterval.symm_zero]
        exact Quot.sound (SuspRel.one x x')
      | one x x' =>
        dsimp only
        rw [unitInterval.symm_one]
        exact Quot.sound (SuspRel.zero x x'))
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_fst.prod_mk
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd)))

private lemma suspFlip_comp_self (Z : Type) [TopologicalSpace Z] :
    (suspFlip Z).comp (suspFlip Z) = ContinuousMap.id (Suspension Z) := by
  ext u
  refine Quot.inductionOn u fun ⟨z, t⟩ => ?_
  dsimp only [suspFlip, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply]
  change Quot.mk (SuspRel (X := Z)) (z, unitInterval.symm (unitInterval.symm t)) =
    Quot.mk (SuspRel (X := Z)) (z, t)
  rw [unitInterval.symm_symm]

private lemma suspFlip_comp_suspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (suspFlip Y).comp (suspMap f) = (suspMap f).comp (suspFlip X) := by
  ext u
  refine Quot.inductionOn u fun ⟨x, t⟩ => ?_
  dsimp only [suspFlip, suspMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]

private lemma cohomologyMap_id_apply {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : SingCohomology X k) :
    cohomologyMap (ContinuousMap.id X) k x = x := by
  cases k with
  | zero =>
    apply Subtype.ext; ext σ
    exact congrArg x.1 (ContinuousMap.ext fun _ => rfl)
  | succ k =>
    refine Submodule.Quotient.induction_on _ x fun c => ?_
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext; ext σ
    exact congrArg c.1 (ContinuousMap.ext fun _ => rfl)

private lemma emSpace_cohomology_eq_zero_or_fund (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology (emSpace n) n) : x = 0 ∨ x = ι.ι n := by
  have hbij := geomRealCohomIso (emSimpSet n) n
  have hspec := emFundSimpClass_spec n hn
  rcases hspec.2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
  · left; exact hbij.1 (by rw [h0, map_zero])
  · right; exact hbij.1 (by rw [h1, ι.hι n])

/-- On `H^{n+1}(Σ Z; ℤ/2)` (`n ≥ 1`), reversing the suspension coordinate acts as the identity. -/
theorem suspFlip_cohomologyMap_eq_id {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (Z : Type) [TopologicalSpace Z] (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology (Suspension Z) (n + 1)) :
    cohomologyMap (suspFlip Z) (n + 1) x = x := by
  have h_em : cohomologyMap (suspFlip (emSpace n)) (n + 1) (σ.susp n hn (ι.ι n)) =
      σ.susp n hn (ι.ι n) := by
    have hinj : Function.Injective (cohomologyMap (suspFlip (emSpace n)) (n + 1)) := by
      intro a b hab
      have h1 := congrArg (cohomologyMap (suspFlip (emSpace n)) (n + 1)) hab
      have hcomp : ∀ u : SingCohomology (Suspension (emSpace n)) (n + 1),
          cohomologyMap (suspFlip (emSpace n)) (n + 1)
            (cohomologyMap (suspFlip (emSpace n)) (n + 1) u) = u := fun u => by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, suspFlip_comp_self,
          cohomologyMap_id_apply]
      rwa [hcomp a, hcomp b] at h1
    have hne0 : σ.susp n hn (ι.ι n) ≠ 0 := by
      intro h0
      have hi0 : ι.ι n = 0 := (σ.susp n hn).injective (by rw [h0, map_zero])
      have hspec := emFundSimpClass_spec n hn
      exact hspec.1 (by rw [← ι.hι n, hi0, map_zero])
    set y := (σ.susp n hn).symm (cohomologyMap (suspFlip (emSpace n)) (n + 1) (σ.susp n hn (ι.ι n)))
    have hy : σ.susp n hn y = cohomologyMap (suspFlip (emSpace n)) (n + 1) (σ.susp n hn (ι.ι n)) :=
      (σ.susp n hn).apply_symm_apply _
    rcases emSpace_cohomology_eq_zero_or_fund ι n hn y with hy0 | hy1
    · exfalso
      apply hne0
      apply hinj
      rw [map_zero, ← hy, hy0, map_zero]
    · rw [← hy, hy1]
  set y : SingCohomology Z n := (σ.susp n hn).symm x
  have hx : x = σ.susp n hn y := ((σ.susp n hn).apply_symm_apply x).symm
  obtain ⟨φ, hφ⟩ := rep_by_simpMap n hn y
  let f : C(GeomReal (singSimpSet Z), emSpace n) := geomRealMap φ
  have hf : cohomologyMap f n (ι.ι n) = cohomologyMap (geomRealCounit Z) n y := by
    apply (geomRealCohomIso (singSimpSet Z) n).1
    rw [geomRealUnitCohom_natural, ι.hι n, hφ, geomRealUnitCohom_counit]
  apply (suspMap_counit_bijective hσ Z n hn).1
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp, suspFlip_comp_suspMap,
    cohomologyMap_comp, LinearMap.comp_apply, hx,
    ← hσ.natural (geomRealCounit Z) n hn y, ← hf, hσ.natural f n hn (ι.ι n),
    ← LinearMap.comp_apply, ← cohomologyMap_comp, ← suspFlip_comp_suspMap,
    cohomologyMap_comp, LinearMap.comp_apply, h_em]

/-- Clamp a real number into `[0, 1]`. -/
def clamp01 (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), le_max_left 0 _, max_le (by norm_num) (min_le_left 1 r)⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clamp01 r : ℝ) = r := by
  change max 0 (min 1 r) = r
  rw [min_eq_right h1, max_eq_right h0]

lemma clamp01_eq_zero_of_le {r : ℝ} (h : r ≤ 0) : clamp01 r = 0 := by
  apply Subtype.ext
  change max 0 (min 1 r) = 0
  rw [min_eq_right (by linarith), max_eq_left h]

lemma clamp01_eq_one_of_ge {r : ℝ} (h : 1 ≤ r) : clamp01 r = 1 := by
  apply Subtype.ext
  change max 0 (min 1 r) = 1
  rw [min_eq_left h, max_eq_right (by norm_num)]

/-- Centered coordinate `2t - 1 ∈ [-1, 1]`. -/
private def toSym (t : unitInterval) : ℝ := 2 * (t : ℝ) - 1

private lemma continuous_toSym : Continuous toSym :=
  (continuous_const.mul continuous_subtype_val).sub continuous_const

/-- Map `[-1, 1]` back into `[0, 1]` with clamping. -/
private noncomputable def fromSym (u : ℝ) : unitInterval := clamp01 ((u + 1) / 2)

private lemma continuous_fromSym : Continuous fromSym :=
  continuous_clamp01.comp ((continuous_id.add continuous_const).div_const 2)

private lemma fromSym_toSym (t : unitInterval) : fromSym (toSym t) = t := by
  apply Subtype.ext
  have h : (toSym t + 1) / 2 = (t : ℝ) := by unfold toSym; ring
  rw [fromSym, h, clamp01_of_mem t.2.1 t.2.2]

private lemma fromSym_neg_toSym (t : unitInterval) : fromSym (-toSym t) = unitInterval.symm t := by
  apply Subtype.ext
  have h : (-toSym t + 1) / 2 = 1 - (t : ℝ) := by unfold toSym; ring
  rw [fromSym, h, clamp01_of_mem (by linarith [t.2.2]) (by linarith [t.2.1])]; rfl

private lemma fromSym_bdy {u : ℝ} (h : 1 ≤ |u|) : fromSym u = 0 ∨ fromSym u = 1 := by
  rcases le_or_lt 0 u with hu | hu
  · right
    rw [abs_of_nonneg hu] at h
    exact clamp01_eq_one_of_ge (by linarith)
  · left
    rw [abs_of_neg hu] at h
    exact clamp01_eq_zero_of_le (by linarith)

/-- Boundary predicate on `I × I`. -/
private def onBdy (s t : unitInterval) : Prop := s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1

private lemma toSym_sq_ge_one {s t : unitInterval} (h : onBdy s t) :
    1 ≤ (toSym s) ^ 2 + (toSym t) ^ 2 := by
  rcases h with rfl | rfl | rfl | rfl
  · have h0 : toSym 0 = -1 := by unfold toSym; norm_num
    rw [h0]; nlinarith
  · have h1 : toSym 1 = 1 := by unfold toSym; norm_num
    rw [h1]; nlinarith
  · have h0 : toSym 0 = -1 := by unfold toSym; norm_num
    rw [h0]; nlinarith
  · have h1 : toSym 1 = 1 := by unfold toSym; norm_num
    rw [h1]; nlinarith

/-- Continuity of a map from `(Quot r) × unitInterval`. -/
private lemma continuous_of_quot_prod_id {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {r : B → B → Prop} {f : Quot r × unitInterval → Z}
    (hf : Continuous (fun p : B × unitInterval => f (Quot.mk r p.1, p.2))) :
    Continuous f :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.continuous_of_quot_prod_id
    f hf

/-- Continuity of a map from `unitInterval × (Quot r)`. -/
private lemma continuous_of_id_prod_quot {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {r : B → B → Prop} {f : unitInterval × Quot r → Z}
    (hf : Continuous (fun p : unitInterval × B => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  have hswap : Continuous (fun p : Quot r × unitInterval => f (p.2, p.1)) :=
    continuous_of_quot_prod_id (hf.comp continuous_swap)
  exact hswap.comp continuous_swap

/-- Helper lifting a homotopy `I × I × I → I × I` preserving `∂(I × I)` to a homotopy on
`Suspension (Suspension X)`. -/
private def liftSquareHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (F : C(X × unitInterval × unitInterval, Y))
    (hF : ∀ x s t, onBdy s t → F (x, s, t) = y₀)
    (Φ : unitInterval × unitInterval × unitInterval → unitInterval × unitInterval)
    (hΦ_cont : Continuous Φ)
    (hΦ_bdy : ∀ lam s t, onBdy s t → onBdy (Φ (lam, s, t)).1 (Φ (lam, s, t)).2)
    (g₀ g₁ : C(Suspension (Suspension X), Y))
    (hg₀ : ∀ x s t, g₀ (Quot.mk _ (Quot.mk _ (x, s), t)) = F (x, Φ (0, s, t)))
    (hg₁ : ∀ x s t, g₁ (Quot.mk _ (Quot.mk _ (x, s), t)) = F (x, Φ (1, s, t))) :
    ContinuousMap.Homotopy g₀ g₁ := by
  let raw : unitInterval × ((X × unitInterval) × unitInterval) → Y :=
    fun p => F (p.2.1.1, Φ (p.1, p.2.1.2, p.2.2))
  have hraw : Continuous raw :=
    F.continuous.comp
      ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prod_mk
        (hΦ_cont.comp
          (continuous_fst.prod_mk
            ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prod_mk
              (continuous_snd.comp continuous_snd)))))
  let inner (lam : unitInterval) (t : unitInterval) : Suspension X → Y :=
    Quot.lift (fun p : X × unitInterval => F (p.1, Φ (lam, p.2, t))) (by
      intro a b hab
      cases hab with
      | zero x x' =>
        dsimp only
        rw [hF x _ _ (hΦ_bdy lam 0 t (Or.inl rfl)), hF x' _ _ (hΦ_bdy lam 0 t (Or.inl rfl))]
      | one x x' =>
        dsimp only
        rw [hF x _ _ (hΦ_bdy lam 1 t (Or.inr (Or.inl rfl))),
          hF x' _ _ (hΦ_bdy lam 1 t (Or.inr (Or.inl rfl)))])
  let outer (lam : unitInterval) : Suspension (Suspension X) → Y :=
    Quot.lift (fun q : Suspension X × unitInterval => inner lam q.2 q.1) (by
      intro a b hab
      cases hab with
      | zero u u' =>
        refine Quot.inductionOn u fun ⟨x, s⟩ => Quot.inductionOn u' fun ⟨x', s'⟩ => ?_
        change F (x, Φ (lam, s, 0)) = F (x', Φ (lam, s', 0))
        rw [hF x _ _ (hΦ_bdy lam s 0 (Or.inr (Or.inr (Or.inl rfl)))),
          hF x' _ _ (hΦ_bdy lam s' 0 (Or.inr (Or.inr (Or.inl rfl))))]
      | one u u' =>
        refine Quot.inductionOn u fun ⟨x, s⟩ => Quot.inductionOn u' fun ⟨x', s'⟩ => ?_
        change F (x, Φ (lam, s, 1)) = F (x', Φ (lam, s', 1))
        rw [hF x _ _ (hΦ_bdy lam s 1 (Or.inr (Or.inr (Or.inr rfl)))),
          hF x' _ _ (hΦ_bdy lam s' 1 (Or.inr (Or.inr (Or.inr rfl))))])
  have hinner_lam : ∀ (t : unitInterval) (u : Suspension X),
      Continuous (fun lam : unitInterval => inner lam t u) := by
    intro t u
    refine Quot.inductionOn u fun ⟨x, s⟩ => ?_
    exact hraw.comp (continuous_id.prod_mk
      (continuous_const : Continuous fun _ : unitInterval => ((x, s), t)))
  let cur : Suspension X × unitInterval → C(unitInterval, Y) := fun q =>
    ⟨fun lam => inner lam q.2 q.1, hinner_lam q.2 q.1⟩
  have hcur_cont : Continuous cur := by
    apply continuous_of_quot_prod_id
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hraw.comp
      (continuous_snd.prod_mk
        ((continuous_fst.comp continuous_fst).prod_mk (continuous_snd.comp continuous_fst)))
  have hcont_mid : Continuous (fun p : (unitInterval × unitInterval) × Suspension X =>
      inner p.1.1 p.1.2 p.2) :=
    ContinuousEval.continuous_eval.comp
      ((hcur_cont.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst))).prod_mk
        (continuous_fst.comp continuous_fst))
  have hcont : Continuous (fun p : unitInterval × Suspension (Suspension X) => outer p.1 p.2) :=
    continuous_of_id_prod_quot (hcont_mid.comp
      ((continuous_fst.prod_mk (continuous_snd.comp continuous_snd)).prod_mk
        (continuous_fst.comp continuous_snd)))
  exact {
    toFun := fun p => outer p.1 p.2
    continuous_toFun := hcont
    map_zero_left := fun z =>
      Quot.inductionOn z fun ⟨u, t⟩ => Quot.inductionOn u fun ⟨x, s⟩ => (hg₀ x s t).symm
    map_one_left := fun z =>
      Quot.inductionOn z fun ⟨u, t⟩ => Quot.inductionOn u fun ⟨x, s⟩ => (hg₁ x s t).symm
  }

/-- Induced map `Σ(Σ X) → Y` from `F : X × I × I → Y` vanishing to `y₀` on `X × ∂(I × I)`. -/
def doubleSuspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (F : C(X × unitInterval × unitInterval, Y))
    (hF : ∀ x s t, s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 → F (x, s, t) = y₀) :
    C(Suspension (Suspension X), Y) where
  toFun := Quot.lift
    (fun q : Suspension X × unitInterval =>
      Quot.lift (fun p : X × unitInterval => F (p.1, p.2, q.2))
        (by
          intro a b hab
          cases hab with
          | zero x x' => dsimp only; rw [hF x 0 q.2 (Or.inl rfl), hF x' 0 q.2 (Or.inl rfl)]
          | one x x' => dsimp only; rw [hF x 1 q.2 (Or.inr (Or.inl rfl)),
              hF x' 1 q.2 (Or.inr (Or.inl rfl))])
        q.1)
    (by
      intro a b hab
      cases hab with
      | zero u u' =>
        refine Quot.inductionOn u fun ⟨x, s⟩ => Quot.inductionOn u' fun ⟨x', s'⟩ => ?_
        change F (x, s, 0) = F (x', s', 0)
        rw [hF x s 0 (Or.inr (Or.inr (Or.inl rfl))), hF x' s' 0 (Or.inr (Or.inr (Or.inl rfl)))]
      | one u u' =>
        refine Quot.inductionOn u fun ⟨x, s⟩ => Quot.inductionOn u' fun ⟨x', s'⟩ => ?_
        change F (x, s, 1) = F (x', s', 1)
        rw [hF x s 1 (Or.inr (Or.inr (Or.inr rfl))), hF x' s' 1 (Or.inr (Or.inr (Or.inr rfl)))])
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_of_quot_prod_id
    exact F.continuous.comp
      ((continuous_fst.comp continuous_fst).prod_mk
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))

/-- Swapping the two suspension coordinates of a map `F : X × I × I → Y` sending `X × ∂(I × I)` to
a single point `y₀` does not change the induced map on `H^{n+2}(-; ℤ/2)` for `n ≥ 1`. -/
theorem doubleSusp_swap_cohomologyMap {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (F : C(X × unitInterval × unitInterval, Y))
    (hF : ∀ x s t, s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 → F (x, s, t) = y₀)
    (n : ℕ) (hn : 1 ≤ n) (u : SingCohomology Y (n + 2)) :
    let Fswap : C(X × unitInterval × unitInterval, Y) :=
      ⟨fun p => F (p.1, p.2.2, p.2.1),
        F.continuous.comp (continuous_fst.prod_mk
          ((continuous_snd.comp continuous_snd).prod_mk (continuous_fst.comp continuous_snd)))⟩
    cohomologyMap (doubleSuspMap y₀ F hF) (n + 2) u =
      cohomologyMap (doubleSuspMap y₀ Fswap
        (fun x s t h => hF x t s (by tauto))) (n + 2) u := by
  intro Fswap
  let g0 := doubleSuspMap y₀ F hF
  have hts1 : Continuous (fun p : X × unitInterval × unitInterval => toSym p.2.1) :=
    continuous_toSym.comp (continuous_fst.comp continuous_snd)
  have hts2 : Continuous (fun p : X × unitInterval × unitInterval => toSym p.2.2) :=
    continuous_toSym.comp (continuous_snd.comp continuous_snd)
  let hZoomF : ∀ x s t, onBdy s t →
      F (x, fromSym (2 * toSym s), fromSym (2 * toSym t)) = y₀ := by
    intro x s t hb
    apply hF
    rcases hb with rfl | rfl | rfl | rfl
    · left; exact clamp01_eq_zero_of_le (by unfold toSym; norm_num)
    · right; left; exact clamp01_eq_one_of_ge (by unfold toSym; norm_num)
    · right; right; left; exact clamp01_eq_zero_of_le (by unfold toSym; norm_num)
    · right; right; right; exact clamp01_eq_one_of_ge (by unfold toSym; norm_num)
  let g1 := doubleSuspMap y₀
    ⟨fun p => F (p.1, fromSym (2 * toSym p.2.1), fromSym (2 * toSym p.2.2)),
      F.continuous.comp (continuous_fst.prod_mk
        ((continuous_fromSym.comp (continuous_const.mul hts1)).prod_mk
          (continuous_fromSym.comp (continuous_const.mul hts2))))⟩
    hZoomF
  let hRotF : ∀ x s t, onBdy s t →
      F (x, fromSym (-2 * toSym t), fromSym (2 * toSym s)) = y₀ := by
    intro x s t hb
    apply hF
    rcases hb with rfl | rfl | rfl | rfl
    · right; right; left; exact clamp01_eq_zero_of_le (by unfold toSym; norm_num)
    · right; right; right; exact clamp01_eq_one_of_ge (by unfold toSym; norm_num)
    · right; left; exact clamp01_eq_one_of_ge (by unfold toSym; norm_num)
    · left; exact clamp01_eq_zero_of_le (by unfold toSym; norm_num)
  let g2 := doubleSuspMap y₀
    ⟨fun p => F (p.1, fromSym (-2 * toSym p.2.2), fromSym (2 * toSym p.2.1)),
      F.continuous.comp (continuous_fst.prod_mk
        ((continuous_fromSym.comp (continuous_const.mul hts2)).prod_mk
          (continuous_fromSym.comp (continuous_const.mul hts1))))⟩
    hRotF
  let hFinalF : ∀ x s t, onBdy s t →
      F (x, unitInterval.symm t, s) = y₀ := by
    intro x s t hb
    apply hF
    rcases hb with rfl | rfl | rfl | rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · right; left; exact unitInterval.symm_zero
    · left; exact unitInterval.symm_one
  let g3 := doubleSuspMap y₀
    ⟨fun p => F (p.1, unitInterval.symm p.2.2, p.2.1),
      F.continuous.comp (continuous_fst.prod_mk
        ((((continuous_const.sub continuous_subtype_val).subtype_mk _).comp
          (continuous_snd.comp continuous_snd)).prod_mk
          (continuous_fst.comp continuous_snd)))⟩
    hFinalF
  have hp0 : Continuous (fun p : unitInterval × unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp1 : Continuous (fun p : unitInterval × unitInterval × unitInterval => toSym p.2.1) :=
    continuous_toSym.comp (continuous_fst.comp continuous_snd)
  have hp2 : Continuous (fun p : unitInterval × unitInterval × unitInterval => toSym p.2.2) :=
    continuous_toSym.comp (continuous_snd.comp continuous_snd)
  have H1 : ContinuousMap.Homotopy g0 g1 :=
    liftSquareHomotopy y₀ F hF
      (fun p => (fromSym ((1 + (p.1 : ℝ)) * toSym p.2.1), fromSym ((1 + (p.1 : ℝ)) * toSym p.2.2)))
      ((continuous_fromSym.comp ((continuous_const.add hp0).mul hp1)).prod_mk
        (continuous_fromSym.comp ((continuous_const.add hp0).mul hp2)))
      (fun lam s t hb => by
        have hlam : 1 ≤ 1 + (lam : ℝ) := by linarith [lam.2.1]
        rcases hb with rfl | rfl | rfl | rfl
        · left; exact clamp01_eq_zero_of_le (by unfold toSym; simp; linarith)
        · right; left; exact clamp01_eq_one_of_ge (by unfold toSym; simp; linarith)
        · right; right; left; exact clamp01_eq_zero_of_le (by unfold toSym; simp; linarith)
        · right; right; right; exact clamp01_eq_one_of_ge (by unfold toSym; simp; linarith))
      g0 g1
      (fun x s t => by
        change F (x, s, t) =
          F (x, fromSym ((1 + ((0 : unitInterval) : ℝ)) * toSym s),
            fromSym ((1 + ((0 : unitInterval) : ℝ)) * toSym t))
        simp [fromSym_toSym])
      (fun x s t => by
        change F (x, fromSym (2 * toSym s), fromSym (2 * toSym t)) =
          F (x, fromSym ((1 + ((1 : unitInterval) : ℝ)) * toSym s),
            fromSym ((1 + ((1 : unitInterval) : ℝ)) * toSym t))
        norm_num)
  have hcos : Continuous (fun p : unitInterval × unitInterval × unitInterval =>
      Real.cos ((p.1 : ℝ) * (Real.pi / 2))) :=
    Real.continuous_cos.comp (hp0.mul continuous_const)
  have hsin : Continuous (fun p : unitInterval × unitInterval × unitInterval =>
      Real.sin ((p.1 : ℝ) * (Real.pi / 2))) :=
    Real.continuous_sin.comp (hp0.mul continuous_const)
  have H2 : ContinuousMap.Homotopy g1 g2 :=
    liftSquareHomotopy y₀ F hF
      (fun p =>
        let θ : ℝ := (p.1 : ℝ) * (Real.pi / 2)
        (fromSym (2 * (Real.cos θ * toSym p.2.1 - Real.sin θ * toSym p.2.2)),
         fromSym (2 * (Real.sin θ * toSym p.2.1 + Real.cos θ * toSym p.2.2))))
      ((continuous_fromSym.comp (continuous_const.mul ((hcos.mul hp1).sub (hsin.mul hp2)))).prod_mk
        (continuous_fromSym.comp (continuous_const.mul ((hsin.mul hp1).add (hcos.mul hp2)))))
      (fun lam s t hb => by
        dsimp only
        set θ : ℝ := (lam : ℝ) * (Real.pi / 2)
        set a : ℝ := Real.cos θ * toSym s - Real.sin θ * toSym t
        set b : ℝ := Real.sin θ * toSym s + Real.cos θ * toSym t
        have hsq : a ^ 2 + b ^ 2 = (toSym s) ^ 2 + (toSym t) ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq θ
          calc a ^ 2 + b ^ 2
              = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (toSym s ^ 2 + toSym t ^ 2) := by ring
            _ = toSym s ^ 2 + toSym t ^ 2 := by rw [hsc, one_mul]
        have hge : 1 ≤ a ^ 2 + b ^ 2 := by rw [hsq]; exact toSym_sq_ge_one hb
        have hor : 1 ≤ |2 * a| ∨ 1 ≤ |2 * b| := by
          by_contra hcon
          push_neg at hcon
          have ha : (2 * a) ^ 2 < 1 := by
            nlinarith [(abs_lt.mp hcon.1).1, (abs_lt.mp hcon.1).2]
          have hb' : (2 * b) ^ 2 < 1 := by
            nlinarith [(abs_lt.mp hcon.2).1, (abs_lt.mp hcon.2).2]
          nlinarith
        rcases hor with ha | hb'
        · rcases fromSym_bdy ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · rcases fromSym_bdy hb' with h0 | h1
          · exact Or.inr (Or.inr (Or.inl h0))
          · exact Or.inr (Or.inr (Or.inr h1)))
      g1 g2
      (fun x s t => by
        change F (x, fromSym (2 * toSym s), fromSym (2 * toSym t)) = _
        simp [Real.cos_zero, Real.sin_zero])
      (fun x s t => by
        change F (x, fromSym (-2 * toSym t), fromSym (2 * toSym s)) = _
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two])
  have H3 : ContinuousMap.Homotopy g2 g3 :=
    liftSquareHomotopy y₀ F hF
      (fun p => (fromSym ((2 - (p.1 : ℝ)) * (-toSym p.2.2)),
        fromSym ((2 - (p.1 : ℝ)) * toSym p.2.1)))
      ((continuous_fromSym.comp ((continuous_const.sub hp0).mul hp2.neg)).prod_mk
        (continuous_fromSym.comp ((continuous_const.sub hp0).mul hp1)))
      (fun lam s t hb => by
        have hlam : 1 ≤ 2 - (lam : ℝ) := by linarith [lam.2.2]
        rcases hb with rfl | rfl | rfl | rfl
        · right; right; left; exact clamp01_eq_zero_of_le (by unfold toSym; simp; linarith)
        · right; right; right; exact clamp01_eq_one_of_ge (by unfold toSym; simp; linarith)
        · right; left; exact clamp01_eq_one_of_ge (by unfold toSym; simp; linarith)
        · left; exact clamp01_eq_zero_of_le (by unfold toSym; simp; linarith))
      g2 g3
      (fun x s t => by
        change F (x, fromSym (-2 * toSym t), fromSym (2 * toSym s)) = _
        simp)
      (fun x s t => by
        change F (x, unitInterval.symm t, s) = _
        have hsub : (2 : ℝ) - ((1 : unitInterval) : ℝ) = 1 := by norm_num
        simp only [hsub, one_mul, fromSym_neg_toSym, fromSym_toSym])
  have h01 : cohomologyMap g0 (n + 2) u = cohomologyMap g1 (n + 2) u :=
    congrArg (fun L => L u)
      (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H1 (n + 2))
  have h12 : cohomologyMap g1 (n + 2) u = cohomologyMap g2 (n + 2) u :=
    congrArg (fun L => L u)
      (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H2 (n + 2))
  have h23 : cohomologyMap g2 (n + 2) u = cohomologyMap g3 (n + 2) u :=
    congrArg (fun L => L u)
      (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H3 (n + 2))
  have hg3_eq : g3 = (doubleSuspMap y₀ Fswap (fun x s t h => hF x t s (by tauto))).comp
      (suspFlip (Suspension X)) := by
    ext z
    refine Quot.inductionOn z fun ⟨v, t⟩ => Quot.inductionOn v fun ⟨x, s⟩ => ?_
    dsimp only [g3, Fswap, doubleSuspMap, suspFlip, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h01, h12, h23, hg3_eq, cohomologyMap_comp, LinearMap.comp_apply,
    suspFlip_cohomologyMap_eq_id hσ ι (Suspension X) (n + 1) (by omega)]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
