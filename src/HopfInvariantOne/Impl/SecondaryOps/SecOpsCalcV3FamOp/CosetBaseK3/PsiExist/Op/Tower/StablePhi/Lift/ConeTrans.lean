import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.ConePath
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PairRed
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic

/-!
# Cone Desuspension and Path-Fibration Transgression Formula

For any natural suspension structure `σ` (`SuspensionPropsV3 S σ`), any space `K`, basepoint
`b₀ : K`, degree `q ≥ 1`, loop-space class `w ∈ H^q(Ω(K, b₀); ℤ₂)`, and relative class
`U_rel ∈ H^{q+1}(K, {b₀}; ℤ₂)` whose absolute image pulls back along `evalLoop : ΣΩ(K, b₀) → K`
to `σ.susp q hq w`, this module proves the exact path-fibration transgression identity:
`δ(pathFiberToLoop^* w) = pathEval^*(U_rel)` in `H^{q+1}(P_{b₀} K, Ω_{b₀, b₀} K; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

noncomputable section

private def homeoToCMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    C(X, Y) :=
  ⟨e, e.continuous⟩

/-! ### Basic relative cohomology naturality and contractible-subspace helpers -/

lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (x : RelSingCohomology Y B k) :
    relToAbsMap X A k (relCohomologyMap f hf k x) =
      cohomologyMap f k (relToAbsMap Y B k x) := by
  cases k with
  | zero =>
    apply Subtype.ext; rfl
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ φ => rfl

lemma relToAbsMap_bijective_of_subsingleton {X : Type} [TopologicalSpace X]
    (A : Set X) (k : ℕ)
    [Subsingleton (SingCohomology A k)]
    [Subsingleton (SingCohomology A (k + 1))] :
    Function.Bijective (relToAbsMap X A (k + 1)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    rcases hw with ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
  · intro u
    have hu : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl A) (k + 1)) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hu
    exact hu

lemma subsingleton_cohomology_singleton {X : Type} [TopologicalSpace X] (x₀ : X)
    (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton (SingCohomology ↥({x₀} : Set X) k) := by
  haveI : Unique ↥({x₀} : Set X) :=
    { default := ⟨x₀, rfl⟩
      uniq := fun ⟨_, hx⟩ => Subtype.ext hx }
  haveI : ContractibleSpace ↥({x₀} : Set X) := inferInstance
  exact HopfInvariantOne.Impl.Cohomology.TwoCell.subsingleton_cohomology_of_contractible
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle _ k hk

lemma relToAbsMap_singleton_bijective {X : Type} [TopologicalSpace X] (x₀ : X)
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap X ({x₀} : Set X) (q + 1)) := by
  haveI : Subsingleton (SingCohomology ↥({x₀} : Set X) q) :=
    subsingleton_cohomology_singleton x₀ q hq
  haveI : Subsingleton (SingCohomology ↥({x₀} : Set X) (q + 1)) :=
    subsingleton_cohomology_singleton x₀ (q + 1) (by omega)
  exact relToAbsMap_bijective_of_subsingleton ({x₀} : Set X) q

lemma relToAbsMap_suspLower_bijective' {X : Type} [TopologicalSpace X] (x₀ : X)
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap (Suspension X) (suspOpenLower X) (q + 1)) := by
  haveI : Subsingleton (SingCohomology ↥(suspOpenLower X) q) := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact subsingleton_coho_suspOpenLower x₀ q'
  haveI : Subsingleton (SingCohomology ↥(suspOpenLower X) (q + 1)) :=
    subsingleton_coho_suspOpenLower x₀ q
  exact relToAbsMap_bijective_of_subsingleton (suspOpenLower X) q

lemma connectingMap_suspBand_bijective' {X : Type} [TopologicalSpace X] (x₀ : X)
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (connectingMap ↥(suspOpenUpper X) (suspBand X) q) := by
  haveI : Subsingleton (SingCohomology ↥(suspOpenUpper X) q) := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact subsingleton_coho_suspOpenUpper x₀ q'
  haveI : Subsingleton (SingCohomology ↥(suspOpenUpper X) (q + 1)) :=
    subsingleton_coho_suspOpenUpper x₀ q
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [← range_pullback_eq_ker_connectingMap] at hy
    rcases hy with ⟨z, rfl⟩
    rw [Subsingleton.elim z 0, map_zero]
  · intro w
    have hw : w ∈ LinearMap.ker (relToAbsMap ↥(suspOpenUpper X) (suspBand X) (q + 1)) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    exact hw

/-! ### Step A: `coneToSusp : (Cone X, coneBase X) → (ΣX, {north})` is a cohomology isomorphism -/

private def halfUnit' : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private def coneToUpperCoord (t : unitInterval) : unitInterval :=
  ⟨1 - (t : ℝ) / 2, by
    have ht0 := t.2.1; have ht1 := t.2.2
    constructor <;> linarith⟩

private lemma continuous_coneToUpperCoord : Continuous coneToUpperCoord :=
  Continuous.subtype_mk
    (continuous_const.sub ((continuous_subtype_val).div_const 2)) _

private def suspUpperMap (X : Type) [TopologicalSpace X] :
    C(Cone X, ↥(suspOpenUpper X)) where
  toFun := Quot.lift
    (fun p : X × unitInterval =>
      ⟨Quot.mk (SuspRel (X := X)) (p.1, coneToUpperCoord p.2), by
        change (1 / 3 : ℝ) < suspHeight (Quot.mk (SuspRel (X := X)) (p.1, coneToUpperCoord p.2))
        rw [suspHeight_mk]
        change (1 / 3 : ℝ) < 1 - (p.2 : ℝ) / 2
        have ht1 := p.2.2.2
        linarith⟩)
    (fun _ _ h => by
      cases h with
      | zero x x' =>
        apply Subtype.ext
        dsimp only
        have h0 : coneToUpperCoord 0 = 1 := by
          apply Subtype.ext; change 1 - (0 : ℝ) / 2 = 1; norm_num
        rw [h0]
        exact Quot.sound (SuspRel.one x x'))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine Continuous.subtype_mk ?_ _
    exact continuous_quot_mk.comp
      (continuous_fst.prod_mk (continuous_coneToUpperCoord.comp continuous_snd))

private lemma suspUpperMap_mapsTo (X : Type) [TopologicalSpace X] :
    Set.MapsTo (suspUpperMap X) (coneBase X) (suspBand X) := by
  rintro c ⟨x, rfl⟩
  dsimp only [suspUpperMap, suspBand, suspOpenLower, Set.mem_setOf_eq, ContinuousMap.coe_mk]
  rw [suspHeight_mk]
  change 1 - (1 : ℝ) / 2 < 2 / 3
  norm_num

private lemma suspRel_snd_eq' {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b) :
    a.2 = b.2 := by
  induction h with
  | rel _ _ hr => cases hr <;> rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

private lemma suspRel_eq_of_open' {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b)
    (h0 : 0 < (a.2 : ℝ)) (h1 : (a.2 : ℝ) < 1) : a = b := by
  induction h with
  | rel _ _ hr =>
    cases hr with
    | zero _ _ => simp at h0
    | one _ _ => simp at h1
  | refl => rfl
  | symm x y hxy ih =>
    have ht := suspRel_snd_eq' hxy
    exact (ih (ht ▸ h0) (ht ▸ h1)).symm
  | trans x y z hxy _ i1 i2 =>
    have ht := suspRel_snd_eq' hxy
    exact (i1 h0 h1).trans (i2 (ht ▸ h0) (ht ▸ h1))

private lemma quot_mk_eq_of_open' {X : Type*} [TopologicalSpace X]
    {x₁ x₂ : X} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := X)) (x₁, t₁) = Quot.mk (SuspRel (X := X)) (x₂, t₂))
    (h0 : 0 < (t₁ : ℝ)) (h1 : (t₁ : ℝ) < 1) : x₁ = x₂ ∧ t₁ = t₂ := by
  have hp := suspRel_eq_of_open' (Quot.eqvGen_exact h) h0 h1
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma suspBand_exists_rep' {X : Type} [TopologicalSpace X] (z : ↥(suspBand X)) :
    ∃ x : X, ∃ t : unitInterval,
      1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = z.1.1 := by
  rcases Quot.exists_rep z.1.1 with ⟨⟨x, t⟩, hxt⟩
  have h1 : (1 / 3 : ℝ) < (t : ℝ) := by
    have hz : (1 / 3 : ℝ) < suspHeight z.1.1 := z.1.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  have h2 : (t : ℝ) < (2 / 3 : ℝ) := by
    have hz : suspHeight z.1.1 < (2 / 3 : ℝ) := z.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  exact ⟨x, t, h1, h2, hxt⟩

private def suspEqProjFun' (X : Type) [TopologicalSpace X] (z : ↥(suspBand X)) : X :=
  (suspBand_exists_rep' z).choose

private lemma suspEqProjFun'_mk {X : Type} [TopologicalSpace X]
    (z : ↥(suspBand X)) (x : X) (t : unitInterval)
    (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3)
    (hz : Quot.mk (SuspRel (X := X)) (x, t) = z.1.1) :
    suspEqProjFun' X z = x := by
  rcases (suspBand_exists_rep' z).choose_spec with ⟨t', h1', h2', hmk'⟩
  have heq : Quot.mk (SuspRel (X := X)) (suspEqProjFun' X z, t') =
      Quot.mk (SuspRel (X := X)) (x, t) := hmk'.trans hz.symm
  exact (quot_mk_eq_of_open' heq (by linarith) (by linarith)).1

private def suspEqProj' (X : Type) [TopologicalSpace X] : C(↥(suspBand X), X) where
  toFun := suspEqProjFun' X
  continuous_toFun := by
    rw [continuous_def]
    intro O hO
    let S_O : Set (Suspension X) :=
      { w | ∃ x ∈ O, ∃ t : unitInterval,
        1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = w }
    have hS_open : IsOpen S_O := by
      rw [isOpen_coinduced]
      have hpre : (Quot.mk (SuspRel (X := X))) ⁻¹' S_O =
          O ×ˢ { t : unitInterval | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 } := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq, Set.mem_prod]
        constructor
        · rintro ⟨x', hx', t', h1', h2', hmk⟩
          have hp := quot_mk_eq_of_open' hmk (by linarith) (by linarith)
          rw [← hp.1, ← hp.2]; exact ⟨hx', h1', h2'⟩
        · rintro ⟨hx, h1, h2⟩; exact ⟨x, hx, t, h1, h2, rfl⟩
      rw [hpre]
      exact hO.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const))
    have hpre_eq : suspEqProjFun' X ⁻¹' O = (fun z : ↥(suspBand X) => z.1.1) ⁻¹' S_O := by
      ext z
      simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq]
      constructor
      · intro hzO
        rcases suspBand_exists_rep' z with ⟨x, t, h1, h2, hmk⟩
        have hx := suspEqProjFun'_mk z x t h1 h2 hmk
        rw [hx] at hzO; exact ⟨x, hzO, t, h1, h2, hmk⟩
      · rintro ⟨x, hxO, t, h1, h2, hmk⟩
        rw [suspEqProjFun'_mk z x t h1 h2 hmk]; exact hxO
    rw [hpre_eq]
    exact hS_open.preimage (continuous_subtype_val.comp continuous_subtype_val)

private def bandHeightUnit' (X : Type) [TopologicalSpace X] :
    C(↥(suspBand X), unitInterval) where
  toFun z := ⟨suspHeight z.1.1, by
    have h1 : (1 / 3 : ℝ) < suspHeight z.1.1 := z.1.2
    have h2 : suspHeight z.1.1 < 2 / 3 := z.2
    constructor <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact suspHeight.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

private def bandInterp' (s h : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (h : ℝ) + (s : ℝ) * (1 / 2), by
    have hs0 := s.2.1; have hs1 := s.2.2; have hh0 := h.2.1; have hh1 := h.2.2
    constructor <;> nlinarith⟩

private lemma cohomologyMap_homeo_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) :
    Function.Bijective (cohomologyMap (homeoToCMap e) q) := by
  have hL : (homeoToCMap e.symm).comp (homeoToCMap e) = ContinuousMap.id X := by
    ext x; exact e.left_inv x
  have hR : (homeoToCMap e).comp (homeoToCMap e.symm) = ContinuousMap.id Y := by
    ext y; exact e.right_inv y
  have hcL := cohomologyMap_comp (g := homeoToCMap e.symm) (f := homeoToCMap e) q
  rw [hL, cohomologyMap_id] at hcL
  have hcR := cohomologyMap_comp (g := homeoToCMap e) (f := homeoToCMap e.symm) q
  rw [hR, cohomologyMap_id] at hcR
  constructor
  · intro a b hab
    have ha : cohomologyMap (homeoToCMap e.symm) q (cohomologyMap (homeoToCMap e) q a) = a :=
      (congrArg (fun L => L a) hcR).symm
    have hb : cohomologyMap (homeoToCMap e.symm) q (cohomologyMap (homeoToCMap e) q b) = b :=
      (congrArg (fun L => L b) hcR).symm
    rw [← ha, ← hb, hab]
  · intro u
    exact ⟨cohomologyMap (homeoToCMap e.symm) q u, (congrArg (fun L => L u) hcL).symm⟩

private lemma suspUpperMap_restrict_cohomology_bijective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective
      (cohomologyMap (restrictPair (suspUpperMap X) (suspUpperMap_mapsTo X)) q) := by
  let g : C(X, ↥(suspBand X)) :=
    (restrictPair (suspUpperMap X) (suspUpperMap_mapsTo X)).comp (homeoToCMap (coneBaseHomeo X))
  have hg_val : ∀ x : X, (g x).1.1 = Quot.mk (SuspRel (X := X)) (x, halfUnit') := by
    intro x
    simp only [g, restrictPair, suspUpperMap, homeoToCMap, coneBaseHomeo,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    congr 2
    apply Subtype.ext; change 1 - (1 : ℝ) / 2 = 1 / 2; norm_num
  have hpg : (suspEqProj' X).comp g = ContinuousMap.id X := by
    ext x
    exact suspEqProjFun'_mk (g x) x halfUnit'
      (by change (1 / 3 : ℝ) < 1 / 2; norm_num)
      (by change (1 / 2 : ℝ) < 2 / 3; norm_num) (hg_val x).symm
  have hgp : ContinuousMap.Homotopy (ContinuousMap.id ↥(suspBand X)) (g.comp (suspEqProj' X)) :=
    { toFun := fun p =>
        ⟨⟨Quot.mk (SuspRel (X := X)) (suspEqProj' X p.2, bandInterp' p.1 (bandHeightUnit' X p.2)),
          by
            change (1 / 3 : ℝ) < suspHeight _
            rw [suspHeight_mk]
            have hs0 := p.1.2.1; have hs1 := p.1.2.2
            have hh1 : (1 / 3 : ℝ) < suspHeight p.2.1.1 := p.2.1.2
            have hh2 : suspHeight p.2.1.1 < (2 / 3 : ℝ) := p.2.2
            change (1 / 3 : ℝ) < (1 - (p.1 : ℝ)) * suspHeight p.2.1.1 + (p.1 : ℝ) * (1 / 2)
            nlinarith⟩,
          by
            change suspHeight _ < 2 / 3
            rw [suspHeight_mk]
            have hs0 := p.1.2.1; have hs1 := p.1.2.2
            have hh1 : (1 / 3 : ℝ) < suspHeight p.2.1.1 := p.2.1.2
            have hh2 : suspHeight p.2.1.1 < (2 / 3 : ℝ) := p.2.2
            change (1 - (p.1 : ℝ)) * suspHeight p.2.1.1 + (p.1 : ℝ) * (1 / 2) < 2 / 3
            nlinarith⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_quot_mk.comp (((suspEqProj' X).continuous.comp continuous_snd).prod_mk ?_)
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous (fun p : unitInterval × ↥(suspBand X) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hh : Continuous (fun p : unitInterval × ↥(suspBand X) =>
            (bandHeightUnit' X p.2 : ℝ)) :=
          continuous_subtype_val.comp ((bandHeightUnit' X).continuous.comp continuous_snd)
        exact ((continuous_const.sub hs).mul hh).add (hs.mul continuous_const)
      map_zero_left := fun z => by
        apply Subtype.ext; apply Subtype.ext
        change Quot.mk (SuspRel (X := X))
          (suspEqProj' X z, bandInterp' 0 (bandHeightUnit' X z)) = z.1.1
        have h0 : bandInterp' 0 (bandHeightUnit' X z) = bandHeightUnit' X z := by
          apply Subtype.ext
          change (1 - (0 : ℝ)) * (bandHeightUnit' X z : ℝ) + 0 * (1 / 2) = _
          ring
        rw [h0]
        rcases suspBand_exists_rep' z with ⟨x, t, h1, h2, hmk⟩
        have hproj : suspEqProj' X z = x := suspEqProjFun'_mk z x t h1 h2 hmk
        have hht : bandHeightUnit' X z = t := by
          apply Subtype.ext
          change suspHeight z.1.1 = (t : ℝ)
          have h := congrArg suspHeight hmk
          rw [suspHeight_mk] at h; exact h.symm
        rw [hproj, hht, hmk]
      map_one_left := fun z => by
        apply Subtype.ext; apply Subtype.ext
        change Quot.mk (SuspRel (X := X))
          (suspEqProj' X z, bandInterp' 1 (bandHeightUnit' X z)) = (g (suspEqProj' X z)).1.1
        rw [hg_val]
        congr 2
        apply Subtype.ext
        change (1 - (1 : ℝ)) * (bandHeightUnit' X z : ℝ) + 1 * (1 / 2) = 1 / 2
        ring }
  have hg_bij : Function.Bijective (cohomologyMap g q) := by
    have hcomp1 := cohomologyMap_comp (g := suspEqProj' X) (f := g) q
    rw [hpg, cohomologyMap_id] at hcomp1
    have hhom := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hgp q
    rw [cohomologyMap_id, cohomologyMap_comp] at hhom
    constructor
    · intro a b hab
      have ha : cohomologyMap (suspEqProj' X) q (cohomologyMap g q a) = a :=
        (congrArg (fun L => L a) hhom).symm
      have hb : cohomologyMap (suspEqProj' X) q (cohomologyMap g q b) = b :=
        (congrArg (fun L => L b) hhom).symm
      rw [← ha, ← hb, hab]
    · intro u
      exact ⟨cohomologyMap (suspEqProj' X) q u,
        (congrArg (fun L => L u) hcomp1).symm⟩
  have hhomeo_bij := cohomologyMap_homeo_bijective (coneBaseHomeo X) q
  have hfac : cohomologyMap g q =
      (cohomologyMap (homeoToCMap (coneBaseHomeo X)) q).comp
        (cohomologyMap (restrictPair (suspUpperMap X) (suspUpperMap_mapsTo X)) q) :=
    cohomologyMap_comp (g := restrictPair (suspUpperMap X) (suspUpperMap_mapsTo X))
      (f := homeoToCMap (coneBaseHomeo X)) q
  constructor
  · intro a b hab
    apply hg_bij.1
    rw [hfac, LinearMap.comp_apply, LinearMap.comp_apply, hab]
  · intro y
    obtain ⟨z, hz⟩ := hg_bij.2 (cohomologyMap (homeoToCMap (coneBaseHomeo X)) q y)
    rw [hfac, LinearMap.comp_apply] at hz
    exact ⟨z, hhomeo_bij.1 hz⟩

private def stretchCoord (u : unitInterval) : unitInterval :=
  ⟨max 0 (2 * (u : ℝ) - 1), by
    have hu1 := u.2.2
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩⟩

private lemma continuous_stretchCoord : Continuous stretchCoord :=
  Continuous.subtype_mk
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _

private def suspStretch (X : Type) [TopologicalSpace X] : C(Suspension X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, stretchCoord p.2))
    (fun _ _ h => by
      cases h with
      | zero x x' =>
        dsimp only
        have h0 : stretchCoord 0 = 0 := by
          apply Subtype.ext; change max (0 : ℝ) (2 * 0 - 1) = 0; norm_num
        rw [h0]; exact Quot.sound (SuspRel.zero x x')
      | one x x' =>
        dsimp only
        have h1 : stretchCoord 1 = 1 := by
          apply Subtype.ext; change max (0 : ℝ) (2 * 1 - 1) = 1; norm_num
        rw [h1]; exact Quot.sound (SuspRel.one x x'))
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_fst.prod_mk (continuous_stretchCoord.comp continuous_snd)))

private lemma suspStretch_mapsTo_lower (X : Type) [TopologicalSpace X] :
    Set.MapsTo (suspStretch X) (suspOpenLower X) (suspOpenLower X) := by
  intro z hz
  refine Quot.inductionOn z (fun p hp => ?_) hz
  dsimp only [suspStretch, suspOpenLower, Set.mem_setOf_eq, ContinuousMap.coe_mk]
  rw [suspHeight_mk]
  have hp' : (p.2 : ℝ) < 2 / 3 := hp
  change max (0 : ℝ) (2 * (p.2 : ℝ) - 1) < 2 / 3
  exact max_lt (by norm_num) (by linarith)

private def stretchHomotopyCoord (s u : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (stretchCoord u : ℝ), by
    have hs0 := s.2.1; have hs1 := s.2.2
    have hu0 := u.2.1; have hu1 := u.2.2
    have hv0 := (stretchCoord u).2.1; have hv1 := (stretchCoord u).2.2
    constructor <;> nlinarith⟩

private lemma suspStretch_homotopic_id (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopic (ContinuousMap.id (Suspension X)) (suspStretch X) := by
  let Hcur : C(Suspension X, C(unitInterval, Suspension X)) :=
    { toFun := Quot.lift
        (fun p : X × unitInterval =>
          ⟨fun s => Quot.mk (SuspRel (X := X)) (p.1, stretchHomotopyCoord s p.2),
            continuous_quot_mk.comp (continuous_const.prod_mk
              (Continuous.subtype_mk
                (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const)) _))⟩)
        (fun _ _ h => by
          cases h with
          | zero x x' =>
            ext s
            have h0 : stretchHomotopyCoord s 0 = 0 := by
              apply Subtype.ext
              change (1 - (s : ℝ)) * 0 + (s : ℝ) * max (0 : ℝ) (2 * 0 - 1) = 0
              have hm : max (0 : ℝ) (2 * 0 - 1) = 0 := by norm_num
              rw [hm]; ring
            change Quot.mk _ (x, stretchHomotopyCoord s 0) = Quot.mk _ (x', stretchHomotopyCoord s 0)
            rw [h0]; exact Quot.sound (SuspRel.zero x x')
          | one x x' =>
            ext s
            have h1 : stretchHomotopyCoord s 1 = 1 := by
              apply Subtype.ext
              change (1 - (s : ℝ)) * 1 + (s : ℝ) * max (0 : ℝ) (2 * 1 - 1) = 1
              have hm : max (0 : ℝ) (2 * 1 - 1) = 1 := by norm_num
              rw [hm]; ring
            change Quot.mk _ (x, stretchHomotopyCoord s 1) = Quot.mk _ (x', stretchHomotopyCoord s 1)
            rw [h1]; exact Quot.sound (SuspRel.one x x'))
      continuous_toFun := by
        refine continuous_quot_lift _ ?_
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        refine continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prod_mk ?_)
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous (fun q : (X × unitInterval) × unitInterval => (q.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        have hu : Continuous (fun q : (X × unitInterval) × unitInterval => (q.1.2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        have hv : Continuous (fun q : (X × unitInterval) × unitInterval =>
            (stretchCoord q.1.2 : ℝ)) :=
          continuous_subtype_val.comp
            (continuous_stretchCoord.comp (continuous_snd.comp continuous_fst))
        exact ((continuous_const.sub hs).mul hu).add (hs.mul hv) }
  refine ⟨{
    toFun := fun p => Hcur p.2 p.1
    continuous_toFun := ContinuousEval.continuous_eval.comp
      ((Hcur.continuous.comp continuous_snd).prod_mk continuous_fst)
    map_zero_left := fun z => by
      refine Quot.inductionOn z fun ⟨x, u⟩ => ?_
      dsimp only [Hcur, ContinuousMap.coe_mk, ContinuousMap.id_apply]
      congr 2; apply Subtype.ext
      change (1 - (0 : ℝ)) * (u : ℝ) + 0 * (stretchCoord u : ℝ) = (u : ℝ); ring
    map_one_left := fun z => by
      refine Quot.inductionOn z fun ⟨x, u⟩ => ?_
      dsimp only [Hcur, suspStretch, ContinuousMap.coe_mk]
      congr 2; apply Subtype.ext
      change (1 - (1 : ℝ)) * (u : ℝ) + 1 * (stretchCoord u : ℝ) = (stretchCoord u : ℝ); ring }⟩

private lemma suspStretch_comp_upper (X : Type) [TopologicalSpace X] :
    (suspStretch X).comp ((subtypeIncl (suspOpenUpper X)).comp (suspUpperMap X)) =
      (homeoToCMap (suspReflect X)).comp (coneToSusp X) := by
  ext c
  refine Quot.inductionOn c fun ⟨x, t⟩ => ?_
  simp only [suspStretch, subtypeIncl, suspUpperMap, homeoToCMap, suspReflect, coneToSusp,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  congr 2
  apply Subtype.ext
  change max (0 : ℝ) (2 * (1 - (t : ℝ) / 2) - 1) = 1 - (t : ℝ)
  have ht1 := t.2.2
  rw [max_eq_right (by linarith)]
  ring

/-- For any nonempty space `X` and `q ≥ 1`, `coneToSusp X` induces a bijection on
`H^{q+1}(ΣX, {north}; ℤ₂) → H^{q+1}(Cone X, coneBase X; ℤ₂)`. -/
theorem coneToSusp_relCohomologyMap_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1)) := by
  haveI : ContractibleSpace (Cone X) := contractibleSpace_cone x₀
  -- Step 1: relCohomologyMap (suspUpperMap X) is bijective
  have hj_bij : Function.Bijective
      (relCohomologyMap (suspUpperMap X) (suspUpperMap_mapsTo X) (q + 1)) := by
    have hconn_cone := connectingMap_bijective_of_contractible (coneBase X) q hq
    have hconn_band := connectingMap_suspBand_bijective' x₀ q hq
    have hres_bij := suspUpperMap_restrict_cohomology_bijective X q
    constructor
    · intro a b hab
      obtain ⟨u, rfl⟩ := hconn_band.2 a
      obtain ⟨v, rfl⟩ := hconn_band.2 b
      rw [connectingMap_natural, connectingMap_natural] at hab
      rw [hres_bij.1 (hconn_cone.1 hab)]
    · intro y
      obtain ⟨u, rfl⟩ := hconn_cone.2 y
      obtain ⟨v, rfl⟩ := hres_bij.2 u
      exact ⟨connectingMap ↥(suspOpenUpper X) (suspBand X) q v,
        connectingMap_natural (suspUpperMap X) (suspUpperMap_mapsTo X) q v⟩
  -- Step 2: f₀ = subtypeIncl ∘ suspUpperMap induces a bijection
  let f₀ : C(Cone X, Suspension X) := (subtypeIncl (suspOpenUpper X)).comp (suspUpperMap X)
  have hf₀_maps : Set.MapsTo f₀ (coneBase X) (suspOpenLower X) := fun c hc =>
    suspUpperMap_mapsTo X hc
  have hf₀_bij : Function.Bijective (relCohomologyMap f₀ hf₀_maps (q + 1)) := by
    have hcomp : relCohomologyMap f₀ hf₀_maps (q + 1) =
        (relCohomologyMap (suspUpperMap X) (suspUpperMap_mapsTo X) (q + 1)).comp
          (suspExcisionEquiv X (q + 1)).toLinearMap := by
      change relCohomologyMap f₀ hf₀_maps (q + 1) =
        (relCohomologyMap (suspUpperMap X) (suspUpperMap_mapsTo X) (q + 1)).comp
          (relCohomologyMap (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) (q + 1))
      rw [← relCohomologyMap_comp]
    rw [hcomp]
    exact hj_bij.comp (suspExcisionEquiv X (q + 1)).bijective
  -- Step 3: suspStretch induces the identity on H^{q+1}(ΣX, suspOpenLower)
  have hstretch_id : relCohomologyMap (suspStretch X) (suspStretch_mapsTo_lower X) (q + 1) =
      LinearMap.id := by
    obtain ⟨H⟩ := suspStretch_homotopic_id X
    have hcoh := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H (q + 1)
    rw [cohomologyMap_id] at hcoh
    have hrel_bij := relToAbsMap_suspLower_bijective' x₀ q hq
    apply LinearMap.ext; intro z
    apply hrel_bij.1
    rw [relToAbsMap_natural, ← hcoh]; rfl
  -- Step 4: f₁ = suspReflect ∘ coneToSusp induces a bijection on (Cone, coneBase) → (ΣX, suspOpenLower)
  let rC : C(Suspension X, Suspension X) := homeoToCMap (suspReflect X)
  let f₁ : C(Cone X, Suspension X) := rC.comp (coneToSusp X)
  have hrefl_maps : Set.MapsTo rC
      ({suspNorth x₀} : Set (Suspension X)) ({suspSouth x₀} : Set (Suspension X)) := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz]
    change Quot.mk (SuspRel (X := X)) (x₀, unitInterval.symm 1) = suspSouth x₀
    simp [suspSouth]
  have hrefl_maps_inv : Set.MapsTo rC
      ({suspSouth x₀} : Set (Suspension X)) ({suspNorth x₀} : Set (Suspension X)) := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz]
    change Quot.mk (SuspRel (X := X)) (x₀, unitInterval.symm 0) = suspNorth x₀
    simp [suspNorth]
  have hsub_south : ({suspSouth x₀} : Set (Suspension X)) ⊆ suspOpenLower X := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz; subst hz
    exact suspSouthPole_mem_suspOpenLower x₀
  have hf₁_maps : Set.MapsTo f₁ (coneBase X) (suspOpenLower X) := fun c hc =>
    hsub_south (hrefl_maps (coneToSusp_mapsTo x₀ hc))
  have hf₁_bij : Function.Bijective (relCohomologyMap f₁ hf₁_maps (q + 1)) := by
    have heq : relCohomologyMap f₁ hf₁_maps (q + 1) =
        (relCohomologyMap f₀ hf₀_maps (q + 1)).comp
          (relCohomologyMap (suspStretch X) (suspStretch_mapsTo_lower X) (q + 1)) := by
      rw [← relCohomologyMap_comp]
      exact relCohomologyMap_congr (suspStretch_comp_upper X).symm _ _ (q + 1)
    rw [heq, hstretch_id, LinearMap.comp_id]
    exact hf₀_bij
  -- Step 5: factor f₁ = id_{south ⊆ lower} ∘ suspReflect ∘ coneToSusp
  have hincl_bij : Function.Bijective
      (relCohomologyMap (ContinuousMap.id (Suspension X)) hsub_south (q + 1)) := by
    have h1 := relToAbsMap_singleton_bijective (suspSouth x₀) q hq
    have h2 := relToAbsMap_suspLower_bijective' x₀ q hq
    have hcomm : ∀ z, relToAbsMap (Suspension X) {suspSouth x₀} (q + 1)
        (relCohomologyMap (ContinuousMap.id (Suspension X)) hsub_south (q + 1) z) =
        relToAbsMap (Suspension X) (suspOpenLower X) (q + 1) z := by
      intro z
      rw [relToAbsMap_natural, cohomologyMap_id]; rfl
    constructor
    · intro a b hab
      apply h2.1
      rw [← hcomm a, ← hcomm b, hab]
    · intro y
      obtain ⟨z, hz⟩ := h2.2 (relToAbsMap (Suspension X) {suspSouth x₀} (q + 1) y)
      exact ⟨z, h1.1 (by rw [hcomm, hz])⟩
  have hrefl_bij : Function.Bijective (relCohomologyMap rC hrefl_maps (q + 1)) := by
    have hrr : rC.comp rC = ContinuousMap.id (Suspension X) := by
      ext z; exact (suspReflect X).apply_symm_apply z
    have h1 : (relCohomologyMap rC hrefl_maps_inv (q + 1)).comp
        (relCohomologyMap rC hrefl_maps (q + 1)) = LinearMap.id := by
      rw [← relCohomologyMap_comp, relCohomologyMap_congr hrr _ (fun _ h => h) (q + 1),
        relCohomologyMap_id]
    have h2 : (relCohomologyMap rC hrefl_maps (q + 1)).comp
        (relCohomologyMap rC hrefl_maps_inv (q + 1)) = LinearMap.id := by
      rw [← relCohomologyMap_comp, relCohomologyMap_congr hrr _ (fun _ h => h) (q + 1),
        relCohomologyMap_id]
    constructor
    · intro a b hab
      have ha : _ = a := congrArg (fun L => L a) h1
      have hb : _ = b := congrArg (fun L => L b) h1
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    · intro y
      refine ⟨relCohomologyMap rC hrefl_maps_inv (q + 1) y, ?_⟩
      exact congrArg (fun L => L y) h2
  have hfac : relCohomologyMap f₁ hf₁_maps (q + 1) =
      (relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1)).comp
        ((relCohomologyMap rC hrefl_maps (q + 1)).comp
          (relCohomologyMap (ContinuousMap.id (Suspension X)) hsub_south (q + 1))) := by
    rw [← relCohomologyMap_comp, ← relCohomologyMap_comp]
    rfl
  have hright_bij := hrefl_bij.comp hincl_bij
  constructor
  · intro a b hab
    obtain ⟨u, rfl⟩ := hright_bij.2 a
    obtain ⟨v, rfl⟩ := hright_bij.2 b
    have hEq : relCohomologyMap f₁ hf₁_maps (q + 1) u = relCohomologyMap f₁ hf₁_maps (q + 1) v := by
      rw [hfac]
      exact hab
    rw [hf₁_bij.1 hEq]
  · intro y
    obtain ⟨u, hu⟩ := hf₁_bij.2 y
    rw [hfac, LinearMap.comp_apply] at hu
    exact ⟨_, hu⟩

/-! ### Step B: Natural cone desuspension and identification with `(σ.susp)⁻¹` -/

/-- Natural cone desuspension isomorphism `H^{q+1}(ΣX; ℤ₂) ≃ₗ[ℤ₂] H^q(X; ℤ₂)` for nonempty `X`
and `q ≥ 1`. -/
def coneDesusp (X : Type) [TopologicalSpace X] (x₀ : X) (q : ℕ) (hq : 1 ≤ q) :
    SingCohomology (Suspension X) (q + 1) ≃ₗ[ZMod 2] SingCohomology X q :=
  letI : ContractibleSpace (Cone X) := contractibleSpace_cone x₀
  let e1 := LinearEquiv.ofBijective
    (relToAbsMap (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1))
    (relToAbsMap_singleton_bijective (suspNorth x₀) q hq)
  let e2 := LinearEquiv.ofBijective
    (relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1))
    (coneToSusp_relCohomologyMap_bijective x₀ q hq)
  let e3 := LinearEquiv.ofBijective
    (connectingMap (Cone X) (coneBase X) q)
    (connectingMap_bijective_of_contractible (coneBase X) q hq)
  let e4 : SingCohomology ↥(coneBase X) q ≃ₗ[ZMod 2] SingCohomology X q :=
    LinearEquiv.ofBijective
      (cohomologyMap (homeoToCMap (coneBaseHomeo X)) q)
      (cohomologyMap_homeo_bijective (coneBaseHomeo X) q)
  e1.symm.trans (e2.trans (e3.symm.trans e4))

private lemma coneDesusp_spec {X : Type} [TopologicalSpace X] (x₀ : X) (q : ℕ) (hq : 1 ≤ q)
    (u : RelSingCohomology (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1))
    (v : SingCohomology ↥(coneBase X) q)
    (hv : connectingMap (Cone X) (coneBase X) q v =
      relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1) u) :
    coneDesusp X x₀ q hq
        (relToAbsMap (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1) u) =
      cohomologyMap (homeoToCMap (coneBaseHomeo X)) q v := by
  haveI : ContractibleSpace (Cone X) := contractibleSpace_cone x₀
  let e1 := LinearEquiv.ofBijective
    (relToAbsMap (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1))
    (relToAbsMap_singleton_bijective (suspNorth x₀) q hq)
  let e3 := LinearEquiv.ofBijective
    (connectingMap (Cone X) (coneBase X) q)
    (connectingMap_bijective_of_contractible (coneBase X) q hq)
  have h1 : e1.symm (relToAbsMap (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1) u) = u :=
    e1.symm_apply_apply u
  have h3 : e3.symm (relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1) u) = v := by
    rw [← hv]; exact e3.symm_apply_apply v
  change cohomologyMap (homeoToCMap (coneBaseHomeo X)) q
      (e3.symm (relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1)
        (e1.symm (relToAbsMap (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1) u)))) = _
  rw [h1, h3]

private def coneMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Cone X, Cone Y) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (ConeRel Y) (f p.1, p.2))
    (fun _ _ h => by cases h with | zero x x' => exact Quot.sound (ConeRel.zero (f x) (f x')))
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp ((f.continuous.comp continuous_fst).prod_mk continuous_snd))

private lemma coneMap_mapsTo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Set.MapsTo (coneMap f) (coneBase X) (coneBase Y) := by
  rintro c ⟨x, rfl⟩; exact ⟨f x, rfl⟩

lemma coneDesusp_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) (q : ℕ) (hq : 1 ≤ q)
    (y : SingCohomology (Suspension Y) (q + 1)) :
    coneDesusp X x₀ q hq (cohomologyMap (suspMap f) (q + 1) y) =
      cohomologyMap f q (coneDesusp Y (f x₀) q hq y) := by
  haveI : ContractibleSpace (Cone X) := contractibleSpace_cone x₀
  haveI : ContractibleSpace (Cone Y) := contractibleSpace_cone (f x₀)
  have hrelY := relToAbsMap_singleton_bijective (suspNorth (f x₀)) q hq
  have hconnY := connectingMap_bijective_of_contractible (coneBase Y) q hq
  obtain ⟨u, rfl⟩ := hrelY.2 y
  have hsf_maps : Set.MapsTo (suspMap f)
      ({suspNorth x₀} : Set (Suspension X)) ({suspNorth (f x₀)} : Set (Suspension Y)) := by
    intro z hz; rw [Set.mem_singleton_iff] at hz ⊢; rw [hz]; rfl
  have hpull : cohomologyMap (suspMap f) (q + 1)
      (relToAbsMap (Suspension Y) {suspNorth (f x₀)} (q + 1) u) =
      relToAbsMap (Suspension X) {suspNorth x₀} (q + 1)
        (relCohomologyMap (suspMap f) hsf_maps (q + 1) u) :=
    (relToAbsMap_natural (suspMap f) hsf_maps (q + 1) u).symm
  rw [hpull]
  obtain ⟨vY, hvY⟩ := hconnY.2 (relCohomologyMap (coneToSusp Y) (coneToSusp_mapsTo (f x₀)) (q + 1) u)
  have hcone_comm : (suspMap f).comp (coneToSusp X) = (coneToSusp Y).comp (coneMap f) := by
    ext c; refine Quot.inductionOn c fun ⟨x, t⟩ => ?_
    simp only [ContinuousMap.comp_apply, suspMap, coneToSusp, coneMap, ContinuousMap.coe_mk]
  have hvX : connectingMap (Cone X) (coneBase X) q
      (cohomologyMap (restrictPair (coneMap f) (coneMap_mapsTo f)) q vY) =
      relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1)
        (relCohomologyMap (suspMap f) hsf_maps (q + 1) u) := by
    rw [← connectingMap_natural, hvY, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← relCohomologyMap_comp, ← relCohomologyMap_comp]
    rw [relCohomologyMap_congr hcone_comm.symm _ _ (q + 1)]
  rw [coneDesusp_spec x₀ q hq _ _ hvX, coneDesusp_spec (f x₀) q hq _ _ hvY]
  have hbase_comm : (restrictPair (coneMap f) (coneMap_mapsTo f)).comp
      (homeoToCMap (coneBaseHomeo X)) =
      (homeoToCMap (coneBaseHomeo Y)).comp f := by
    ext x; rfl
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp, ← cohomologyMap_comp,
    hbase_comm]

private lemma coneDesusp_basepoint_indep {Z : Type} [TopologicalSpace Z]
    (z₁ z₂ : Z) (q : ℕ) (hq : 1 ≤ q) (y : SingCohomology (Suspension Z) (q + 1)) :
    coneDesusp Z z₁ q hq y = coneDesusp Z z₂ q hq y := by
  haveI : ContractibleSpace (Cone Z) := contractibleSpace_cone z₁
  have hN : suspNorth z₁ = suspNorth z₂ := Quot.sound (SuspRel.one z₁ z₂)
  have hmaps : Set.MapsTo (ContinuousMap.id (Suspension Z))
      ({suspNorth z₁} : Set (Suspension Z)) ({suspNorth z₂} : Set (Suspension Z)) := by
    intro w hw; rw [Set.mem_singleton_iff] at hw ⊢; rw [hw, hN]; rfl
  obtain ⟨u₂, rfl⟩ := (relToAbsMap_singleton_bijective (suspNorth z₂) q hq).2 y
  let u₁ := relCohomologyMap (ContinuousMap.id (Suspension Z)) hmaps (q + 1) u₂
  have hu₁ : relToAbsMap (Suspension Z) ({suspNorth z₁} : Set (Suspension Z)) (q + 1) u₁ =
      relToAbsMap (Suspension Z) ({suspNorth z₂} : Set (Suspension Z)) (q + 1) u₂ := by
    rw [relToAbsMap_natural, cohomologyMap_id]; rfl
  obtain ⟨v, hv⟩ := (connectingMap_bijective_of_contractible (coneBase Z) q hq).2
    (relCohomologyMap (coneToSusp Z) (coneToSusp_mapsTo z₂) (q + 1) u₂)
  have hv₁ : connectingMap (Cone Z) (coneBase Z) q v =
      relCohomologyMap (coneToSusp Z) (coneToSusp_mapsTo z₁) (q + 1) u₁ := by
    rw [hv]
    dsimp only [u₁]
    rw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
    have hid : (ContinuousMap.id (Suspension Z)).comp (coneToSusp Z) = coneToSusp Z := by
      ext c; rfl
    rw [relCohomologyMap_congr hid.symm _ _ (q + 1)]
  rw [← hu₁, coneDesusp_spec z₁ q hq u₁ v hv₁, hu₁, coneDesusp_spec z₂ q hq u₂ v hv]

private lemma singCohomology_subsingleton_of_isEmpty' {X : Type} [TopologicalSpace X]
    (hX : IsEmpty X) (k : ℕ) : Subsingleton (SingCohomology X k) := by
  have hco : ∀ m : ℕ, Subsingleton (SingCochain X m) := fun m =>
    ⟨fun _ _ => by
      ext σ
      let v0 : StdSimplex m :=
        ⟨fun i : Fin (m + 1) => if i = 0 then 1 else 0, by
          change ∑ i : Fin (m + 1),
            (if i = (0 : Fin (m + 1)) then (1 : NNReal) else 0) = 1
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h⟩
      exact hX.elim (σ v0)⟩
  cases k with
  | zero =>
    haveI := hco 0
    exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  | succ k =>
    haveI := hco (k + 1)
    exact ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with
      | _ φ =>
        induction b using Submodule.Quotient.induction_on with
        | _ ψ => congr 1; exact Subtype.ext (Subsingleton.elim φ.1 ψ.1)⟩

/-- `coneDesusp` is the exact left inverse of any natural suspension isomorphism `σ.susp`. -/
theorem coneDesusp_susp_eq_id {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {X : Type} [TopologicalSpace X] (x₀ : X)
    (q : ℕ) (hq : 1 ≤ q) (w : SingCohomology X q) :
    coneDesusp X x₀ q hq (σ.susp q hq w) = w := by
  let M := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.weakEMModel q hq
  letI := M.top
  have hM_ne : Nonempty M.space := by
    by_contra h
    rw [not_nonempty_iff] at h
    haveI : Subsingleton (SingCohomology M.space q) :=
      singCohomology_subsingleton_of_isEmpty' h q
    exact M.ι_ne_zero (Subsingleton.elim M.ι 0)
  obtain ⟨m₀⟩ := hM_ne
  have hM_fix : coneDesusp M.space m₀ q hq (σ.susp q hq M.ι) = M.ι := by
    rcases M.cohom_span (coneDesusp M.space m₀ q hq (σ.susp q hq M.ι)) with h0 | h1
    · exfalso
      have h0' : σ.susp q hq M.ι = 0 :=
        (coneDesusp M.space m₀ q hq).injective (h0.trans (map_zero _).symm)
      have hι0 : M.ι = 0 :=
        (σ.susp q hq).injective (h0'.trans (map_zero _).symm)
      exact M.ι_ne_zero hι0
    · exact h1
  obtain ⟨Y, topY, p, g, hp_inj, hpg⟩ := M.weak_rep w
  letI := topY
  by_cases hY : IsEmpty Y
  · haveI : Subsingleton (SingCohomology Y q) :=
      singCohomology_subsingleton_of_isEmpty' hY q
    have hw0 : w = 0 := hp_inj (Subsingleton.elim _ _)
    rw [hw0, map_zero, map_zero]
  · rw [not_isEmpty_iff] at hY
    obtain ⟨y₀⟩ := hY
    apply hp_inj
    calc cohomologyMap p q (coneDesusp X x₀ q hq (σ.susp q hq w))
        = cohomologyMap p q (coneDesusp X (p y₀) q hq (σ.susp q hq w)) := by
            rw [coneDesusp_basepoint_indep x₀ (p y₀)]
      _ = coneDesusp Y y₀ q hq (cohomologyMap (suspMap p) (q + 1) (σ.susp q hq w)) :=
            (coneDesusp_natural p y₀ q hq _).symm
      _ = coneDesusp Y y₀ q hq (σ.susp q hq (cohomologyMap p q w)) := by
            rw [← hσ.natural p q hq w]
      _ = coneDesusp Y y₀ q hq (σ.susp q hq (cohomologyMap g q M.ι)) := by
            rw [hpg]
      _ = coneDesusp Y y₀ q hq (cohomologyMap (suspMap g) (q + 1) (σ.susp q hq M.ι)) := by
            rw [hσ.natural g q hq M.ι]
      _ = cohomologyMap g q (coneDesusp M.space (g y₀) q hq (σ.susp q hq M.ι)) :=
            coneDesusp_natural g y₀ q hq _
      _ = cohomologyMap g q (coneDesusp M.space m₀ q hq (σ.susp q hq M.ι)) := by
            rw [coneDesusp_basepoint_indep (g y₀) m₀]
      _ = cohomologyMap g q M.ι := by rw [hM_fix]
      _ = cohomologyMap p q w := hpg.symm

/-! ### Step C: Path-fibration transgression identity -/

/-- Canonical homeomorphism `PathFiber K b₀ b₀ ≃ₜ LoopSpace K b₀`. -/
def pathFiberToLoop (K : Type) [TopologicalSpace K] (b₀ : K) :
    PathFiber K b₀ b₀ ≃ₜ
      HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀ where
  toFun α := ⟨α.1.1, α.1.2, α.2⟩
  invFun γ := ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
  left_inv α := by rcases α with ⟨⟨γ, h0⟩, h1⟩; rfl
  right_inv γ := by rcases γ with ⟨γ, h0, h1⟩; rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Exact path-fibration transgression formula: if `U_rel ∈ H^{q+1}(K, {b₀}; ℤ₂)` pulls back
along `evalLoop` to `σ.susp q hq w`, then in `H^{q+1}(P_{b₀} K, Ω_{b₀, b₀} K; ℤ₂)` we have
`δ(pathFiberToLoop^* w) = pathEval^*(U_rel)`. -/
theorem connectingMap_pathSpace_eq_pathEval
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ)
    {K : Type} [TopologicalSpace K] (b₀ : K) (q : ℕ) (hq : 1 ≤ q)
    (w : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) q)
    (U_rel : RelSingCohomology K ({b₀} : Set K) (q + 1))
    (hU : cohomologyMap (evalLoop K b₀) (q + 1) (relToAbsMap K ({b₀} : Set K) (q + 1) U_rel) =
      σ.susp q hq w) :
    connectingMap (PathSpace K b₀) (PathFiber K b₀ b₀) q
        (cohomologyMap (homeoToCMap (pathFiberToLoop K b₀)) q w) =
      relCohomologyMap (pathEval K b₀) (pathEval_mapsTo K b₀ b₀) (q + 1) U_rel := by
  let X := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀
  let x₀ : X := ⟨ContinuousMap.const unitInterval b₀, rfl, rfl⟩
  let ε : C(Suspension X, K) := evalLoop K b₀
  haveI : ContractibleSpace (Cone X) := contractibleSpace_cone x₀
  have hconn_cone := connectingMap_bijective_of_contractible (coneBase X) q hq
  have hconn_path := connectingMap_bijective_of_contractible (PathFiber K b₀ b₀) q hq
  have hε_maps : Set.MapsTo ε ({suspNorth x₀} : Set (Suspension X)) ({b₀} : Set K) := by
    intro z hz; rw [Set.mem_singleton_iff] at hz ⊢; rw [hz]; rfl
  let u : RelSingCohomology (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1) :=
    relCohomologyMap ε hε_maps (q + 1) U_rel
  have hu_abs : relToAbsMap (Suspension X) ({suspNorth x₀} : Set (Suspension X)) (q + 1) u =
      σ.susp q hq w := by
    rw [relToAbsMap_natural, hU]
  -- From Step B, coneDesusp (σ.susp w) = w gives:
  -- relCohomologyMap (coneToSusp X) u = connectingMap (Cone X) (coneBase X) q ((coneBaseHomeo X).symm^* w)
  have hstepB : relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1) u =
      connectingMap (Cone X) (coneBase X) q
        (cohomologyMap (homeoToCMap (coneBaseHomeo X).symm) q w) := by
    obtain ⟨v, hv⟩ := hconn_cone.2 (relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1) u)
    have hdes := coneDesusp_susp_eq_id hσ x₀ q hq w
    rw [← hu_abs, coneDesusp_spec x₀ q hq u v hv] at hdes
    have h2 := congrArg (cohomologyMap (homeoToCMap (coneBaseHomeo X).symm) q) hdes
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp] at h2
    have hR : (homeoToCMap (coneBaseHomeo X)).comp (homeoToCMap (coneBaseHomeo X).symm) =
        ContinuousMap.id ↥(coneBase X) := by
      ext c; exact congrArg Subtype.val ((coneBaseHomeo X).right_inv c)
    rw [hR, cohomologyMap_id, LinearMap.id_apply] at h2
    rw [← h2, hv]
  -- Now compare along coneToPath ε x₀ : (Cone X, coneBase X) → (PathSpace K b₀, PathFiber K b₀ b₀)
  have hcp_base : (homeoToCMap (pathFiberToLoop K b₀)).comp
      (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) =
      homeoToCMap (coneBaseHomeo X).symm := by
    ext c
    rcases c with ⟨c, ⟨γ, rfl⟩⟩
    apply Subtype.ext; ext s
    have hcone_eval : ∀ (γ : X) (s : unitInterval),
        ((coneToPath ε x₀) (Quot.mk (ConeRel X) (γ, 1))).1 s = γ.1 s := by
      intro γ s
      simp only [coneToPath, ContinuousMap.coe_mk, one_mul]
      rfl
    have hR : (homeoToCMap (coneBaseHomeo X).symm) ⟨Quot.mk (ConeRel X) (γ, 1), ⟨γ, rfl⟩⟩ = γ :=
      (coneBaseHomeo X).left_inv γ
    rw [hR]
    exact hcone_eval γ s
  have hcp_base_bij : Function.Bijective
      (cohomologyMap (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) q) := by
    have hpfl_bij := cohomologyMap_homeo_bijective (pathFiberToLoop K b₀) q
    have hcb_bij := cohomologyMap_homeo_bijective (coneBaseHomeo X).symm q
    have hfac : cohomologyMap (homeoToCMap (coneBaseHomeo X).symm) q =
        (cohomologyMap (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) q).comp
          (cohomologyMap (homeoToCMap (pathFiberToLoop K b₀)) q) := by
      rw [← hcp_base, cohomologyMap_comp]
    constructor
    · intro a b hab
      obtain ⟨u₁, rfl⟩ := hpfl_bij.2 a
      obtain ⟨u₂, rfl⟩ := hpfl_bij.2 b
      have hEq : cohomologyMap (homeoToCMap (coneBaseHomeo X).symm) q u₁ =
          cohomologyMap (homeoToCMap (coneBaseHomeo X).symm) q u₂ := by
        rw [hfac, LinearMap.comp_apply, LinearMap.comp_apply]
        exact hab
      rw [hcb_bij.1 hEq]
    · intro y
      obtain ⟨u₁, hu₁⟩ := hcb_bij.2 y
      rw [hfac, LinearMap.comp_apply] at hu₁
      exact ⟨_, hu₁⟩
  have hcp_inj : Function.Injective
      (relCohomologyMap (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) (q + 1)) := by
    intro a b hab
    obtain ⟨u₁, rfl⟩ := hconn_path.2 a
    obtain ⟨u₂, rfl⟩ := hconn_path.2 b
    erw [connectingMap_natural (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) q,
      connectingMap_natural (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) q] at hab
    rw [hcp_base_bij.1 (hconn_cone.1 hab)]
  apply hcp_inj
  erw [connectingMap_natural (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) q]
  have h1 : cohomologyMap (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) q
      (cohomologyMap (homeoToCMap (pathFiberToLoop K b₀)) q w) =
      cohomologyMap (homeoToCMap (coneBaseHomeo X).symm) q w := by
    rw [← hcp_base, cohomologyMap_comp]; rfl
  rw [h1, ← hstepB]
  change relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1)
      (relCohomologyMap ε hε_maps (q + 1) U_rel) =
    relCohomologyMap (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) (q + 1)
      (relCohomologyMap (pathEval K b₀) (pathEval_mapsTo K b₀ b₀) (q + 1) U_rel)
  have hL : relCohomologyMap (coneToSusp X) (coneToSusp_mapsTo x₀) (q + 1)
      (relCohomologyMap ε hε_maps (q + 1) U_rel) =
      relCohomologyMap (ε.comp (coneToSusp X))
        (fun c hc => hε_maps (coneToSusp_mapsTo x₀ hc)) (q + 1) U_rel := by
    rw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
  have hR : relCohomologyMap (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) (q + 1)
      (relCohomologyMap (pathEval K b₀) (pathEval_mapsTo K b₀ b₀) (q + 1) U_rel) =
      relCohomologyMap ((pathEval K b₀).comp (coneToPath ε x₀))
        (fun c hc => pathEval_mapsTo K b₀ b₀ (coneToPath_mapsTo ε x₀ hc)) (q + 1) U_rel := by
    erw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
  rw [hL, hR]
  have hcongr : relCohomologyMap (ε.comp (coneToSusp X))
      (fun c hc => hε_maps (coneToSusp_mapsTo x₀ hc)) (q + 1) =
      relCohomologyMap ((pathEval K b₀).comp (coneToPath ε x₀))
        (fun c hc => pathEval_mapsTo K b₀ b₀ (coneToPath_mapsTo ε x₀ hc)) (q + 1) :=
    relCohomologyMap_congr (pathEval_comp_coneToPath ε x₀).symm _ _ (q + 1)
  rw [hcongr]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift
