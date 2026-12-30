import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SimplexFamily
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PairRed

/-!
# Mapping Cylinder and Cohomology Injectivity from `PairCompress`

Defines the mapping cylinder `MappingCyl f` for `f : C(X, Y)`, proves its deformation
retraction `MappingCyl f ≃ₕ Y` and embedding `X ≃ₜ Set.range (cylInX f)`, and deduces:
- `cohomologyMap_injective_of_mappingCyl_pairCompress`:
  `PairCompress (MappingCyl f) (Set.range (cylInX f)) N` implies `cohomologyMap f q` is
  injective for all `1 ≤ q ≤ N`.
- `subsingleton_cohomology_of_point_pairCompress`:
  `PairCompress Z {x₀} N` implies `Subsingleton (SingCohomology Z q)` for all `1 ≤ q ≤ N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell

noncomputable section

/-- Generating relation for the mapping cylinder: `(x, 1) ~ f x`. -/
inductive CylRel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (X × unitInterval) ⊕ Y → (X × unitInterval) ⊕ Y → Prop
  | glue (x : X) : CylRel f (Sum.inl (x, 1)) (Sum.inr (f x))

/-- The mapping cylinder of `f : C(X, Y)`. -/
def MappingCyl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Type :=
  Quot (CylRel f)

instance instTopologicalSpaceMappingCyl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : TopologicalSpace (MappingCyl f) :=
  instTopologicalSpaceQuot

/-- Inclusion `X → MappingCyl f` at `t = 0`. -/
def cylInX {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(X, MappingCyl f) where
  toFun x := Quot.mk (CylRel f) (Sum.inl (x, 0))
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_inl.comp (continuous_id.prod_mk continuous_const))

/-- Inclusion `Y → MappingCyl f`. -/
def cylInY {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Y, MappingCyl f) where
  toFun y := Quot.mk (CylRel f) (Sum.inr y)
  continuous_toFun := continuous_quot_mk.comp continuous_inr

/-- Retraction `MappingCyl f → Y`. -/
def cylRetract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(MappingCyl f, Y) where
  toFun := Quot.lift (Sum.elim (fun p => f p.1) id) fun _ _ h => by
    cases h with
    | glue x => rfl
  continuous_toFun :=
    continuous_quot_lift _ (Continuous.sum_elim (f.continuous.comp continuous_fst) continuous_id)

lemma cylRetract_comp_cylInX {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (cylRetract f).comp (cylInX f) = f := by
  ext x; rfl

lemma cylRetract_comp_cylInY {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (cylRetract f).comp (cylInY f) = ContinuousMap.id Y := by
  ext y; rfl

private def lerpToOne (s t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) + (s : ℝ) * (t : ℝ), by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    constructor <;> nlinarith⟩

private lemma continuous_lerpToOne : Continuous (fun p : unitInterval × unitInterval => lerpToOne p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))) _

/-- `cylInY ∘ cylRetract` is homotopic to `id` on `MappingCyl f`. -/
lemma cylInY_comp_cylRetract_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    ContinuousMap.Homotopic ((cylInY f).comp (cylRetract f)) (ContinuousMap.id (MappingCyl f)) := by
  let e : ((X × unitInterval) ⊕ Y) × unitInterval ≃ₜ
      ((X × unitInterval) × unitInterval) ⊕ (Y × unitInterval) :=
    Homeomorph.sumProdDistrib
  let raw : C(((X × unitInterval) ⊕ Y) × unitInterval, MappingCyl f) :=
    ⟨(Sum.elim
        (fun p : (X × unitInterval) × unitInterval =>
          Quot.mk (CylRel f) (Sum.inl (p.1.1, lerpToOne p.2 p.1.2)))
        (fun p : Y × unitInterval => Quot.mk (CylRel f) (Sum.inr p.1))) ∘ e, by
      refine (Continuous.sum_elim ?_ ?_).comp e.continuous
      · exact continuous_quot_mk.comp (continuous_inl.comp
          ((continuous_fst.comp continuous_fst).prod_mk
            (continuous_lerpToOne.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)))))
      · exact continuous_quot_mk.comp (continuous_inr.comp continuous_fst)⟩
  let F : C(MappingCyl f, C(unitInterval, MappingCyl f)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) fun _ _ h => by
      cases h with
      | glue x =>
        ext s
        change Quot.mk (CylRel f) (Sum.inl (x, lerpToOne s 1)) = Quot.mk (CylRel f) (Sum.inr (f x))
        have h1 : lerpToOne s 1 = 1 := by
          apply Subtype.ext; change (1 - (s : ℝ)) + (s : ℝ) * 1 = 1; ring
        rw [h1]
        exact Quot.sound (CylRel.glue x),
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  refine ⟨{
    toFun := fun p => F p.2 p.1
    continuous_toFun := continuous_eval.comp ((F.continuous.comp continuous_snd).prod_mk continuous_fst)
    map_zero_left := fun z => by
      refine Quot.inductionOn z ?_
      rintro (⟨x, t⟩ | y)
      · have h1 : lerpToOne 0 t = 1 := by
          apply Subtype.ext; change (1 - (0 : ℝ)) + (0 : ℝ) * (t : ℝ) = 1; ring
        simp [F, raw, e, cylInY, cylRetract, h1]
        exact Quot.sound (CylRel.glue x)
      · simp [F, raw, e, cylInY, cylRetract]
    map_one_left := fun z => by
      refine Quot.inductionOn z ?_
      rintro (⟨x, t⟩ | y)
      · have h1 : lerpToOne 1 t = t := by
          apply Subtype.ext; change (1 - (1 : ℝ)) + (1 : ℝ) * (t : ℝ) = (t : ℝ); ring
        simp [F, raw, e, h1]
      · simp [F, raw, e] }⟩

private def cylOptX {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    MappingCyl f → Option X :=
  Quot.lift
    (Sum.elim (fun p : X × unitInterval => if (p.2 : ℝ) < 1 then some p.1 else none) (fun _ => none))
    fun _ _ h => by
      cases h with
      | glue x => simp

lemma cylInX_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Function.Injective (cylInX f) := by
  intro x₁ x₂ h
  have hopt := congrArg (cylOptX f) h
  have h1 : cylOptX f (cylInX f x₁) = some x₁ := by
    change (if ((0 : unitInterval) : ℝ) < 1 then some x₁ else none) = some x₁
    simp
  have h2 : cylOptX f (cylInX f x₂) = some x₂ := by
    change (if ((0 : unitInterval) : ℝ) < 1 then some x₂ else none) = some x₂
    simp
  rw [h1, h2] at hopt
  exact Option.some.inj hopt

/-- `cylInX f` induces a homeomorphism `X ≃ₜ Set.range (cylInX f)`. -/
def cylInX_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    X ≃ₜ Set.range (cylInX f) := by
  let e : X ≃ Set.range (cylInX f) := Equiv.ofInjective (cylInX f) (cylInX_injective f)
  refine Homeomorph.mk e (Continuous.subtype_mk (cylInX f).continuous _) ?_
  rw [continuous_def]
  intro U hU
  let V : Set ((X × unitInterval) ⊕ Y) :=
    Sum.inl '' (U ×ˢ {t : unitInterval | (t : ℝ) < 1})
  let W : Set (MappingCyl f) := Quot.mk (CylRel f) '' V
  have hW_pre : Quot.mk (CylRel f) ⁻¹' W = V := by
    ext q; constructor
    · rintro ⟨q', ⟨⟨x, t⟩, ⟨hxU, ht⟩, rfl⟩, hq⟩
      have hopt := congrArg (cylOptX f) hq
      have hleft : cylOptX f (Quot.mk (CylRel f) (Sum.inl (x, t))) = some x := by
        change (if (t : ℝ) < 1 then some x else none) = some x
        exact if_pos ht
      rw [hleft] at hopt
      cases q with
      | inr y =>
        change some x = none at hopt
        exact absurd hopt (by simp)
      | inl p =>
        change some x = (if (p.2 : ℝ) < 1 then some p.1 else none) at hopt
        split_ifs at hopt with hp2
        · have hx : x = p.1 := Option.some.inj hopt
          exact ⟨p, ⟨hx ▸ hxU, hp2⟩, rfl⟩
    · exact fun hq => ⟨q, hq, rfl⟩
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, hW_pre]
    exact isOpenMap_inl _ (hU.prod (isOpen_lt continuous_subtype_val continuous_const))
  have hpre_eq : e.symm ⁻¹' U = Subtype.val ⁻¹' W := by
    ext ⟨z, ⟨x, rfl⟩⟩
    have he : e.symm ⟨cylInX f x, ⟨x, rfl⟩⟩ = x := e.symm_apply_apply x
    simp only [Set.mem_preimage, he]
    constructor
    · intro hxU
      exact ⟨Sum.inl (x, 0), ⟨(x, 0), ⟨hxU, by simp⟩, rfl⟩, rfl⟩
    · intro hzW
      have hmem : Sum.inl (x, (0 : unitInterval)) ∈ Quot.mk (CylRel f) ⁻¹' W := hzW
      rw [hW_pre] at hmem
      rcases hmem with ⟨⟨x', t'⟩, ⟨hx'U, _⟩, heq⟩
      cases heq
      exact hx'U
  change IsOpen (e.symm ⁻¹' U)
  rw [hpre_eq]
  exact hW_open.preimage continuous_subtype_val

/-- `cohomologyMap f q` is injective whenever `(MappingCyl f, range cylInX)` satisfies `PairCompress`. -/
theorem cohomologyMap_injective_of_mappingCyl_pairCompress
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {N : ℕ} (hcomp : PairCompress (MappingCyl f) (Set.range (cylInX f)) N)
    (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    Function.Injective (cohomologyMap f q) := by
  haveI : Subsingleton (RelSingCohomology (MappingCyl f) (Set.range (cylInX f)) q) :=
    subsingleton_relCohomology_of_pairCompress hcomp q hq1 hqN
  have hinj_sub : Function.Injective (cohomologyMap (subtypeIncl (Set.range (cylInX f))) q) := by
    rw [← LinearMap.ker_eq_bot, ← range_relToAbsMap_eq_ker_pullback]
    rw [Submodule.eq_bot_iff]
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  let eC : C(X, Set.range (cylInX f)) := ⟨cylInX_homeo f, (cylInX_homeo f).continuous⟩
  let eInv : C(Set.range (cylInX f), X) := ⟨(cylInX_homeo f).symm, (cylInX_homeo f).symm.continuous⟩
  have hinj_homeo : Function.Injective (cohomologyMap eC q) := by
    intro a b hab
    have h1 := congrArg (cohomologyMap eInv q) hab
    simp only [← LinearMap.comp_apply, ← cohomologyMap_comp] at h1
    have hcomp_id : eC.comp eInv = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => (cylInX_homeo f).apply_symm_apply y
    simpa [hcomp_id, cohomologyMap_id] using h1
  have hinj_inX : Function.Injective (cohomologyMap (cylInX f) q) := by
    have hfac : cylInX f = (subtypeIncl (Set.range (cylInX f))).comp eC :=
      ContinuousMap.ext fun x => by dsimp only [eC, cylInX_homeo]; rfl
    rw [hfac, cohomologyMap_comp]
    exact hinj_homeo.comp hinj_sub
  have hinj_ret : Function.Injective (cohomologyMap (cylRetract f) q) := by
    intro a b hab
    have h1 := congrArg (cohomologyMap (cylInY f) q) hab
    simp only [← LinearMap.comp_apply, ← cohomologyMap_comp, cylRetract_comp_cylInY,
      cohomologyMap_id, LinearMap.id_apply] at h1
    exact h1
  rw [← cylRetract_comp_cylInX f, cohomologyMap_comp]
  exact hinj_inX.comp hinj_ret

/-- If `(Z, {x₀})` satisfies `PairCompress Z {x₀} N`, then `H^q(Z; ℤ₂) = 0` for `1 ≤ q ≤ N`. -/
theorem subsingleton_cohomology_of_point_pairCompress
    {Z : Type} [TopologicalSpace Z] (x₀ : Z) {N : ℕ}
    (hcomp : PairCompress Z ({x₀} : Set Z) N) (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    Subsingleton (SingCohomology Z q) := by
  haveI : Subsingleton (RelSingCohomology Z ({x₀} : Set Z) q) :=
    subsingleton_relCohomology_of_pairCompress hcomp q hq1 hqN
  haveI : ContractibleSpace ({x₀} : Set Z) := by
    let e : ({x₀} : Set Z) ≃ₜ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨x₀, rfl⟩
        left_inv := fun ⟨z, hz⟩ => Subtype.ext hz.symm
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    exact ⟨⟨e.toHomotopyEquiv⟩⟩
  haveI : Subsingleton (SingCohomology ({x₀} : Set Z) q) :=
    subsingleton_cohomology_of_contractible
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle ({x₀} : Set Z) q hq1
  have hinj : Function.Injective (cohomologyMap (subtypeIncl ({x₀} : Set Z)) q) := by
    rw [← LinearMap.ker_eq_bot, ← range_relToAbsMap_eq_ker_pullback]
    rw [Submodule.eq_bot_iff]
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  exact Function.Injective.subsingleton hinj

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
