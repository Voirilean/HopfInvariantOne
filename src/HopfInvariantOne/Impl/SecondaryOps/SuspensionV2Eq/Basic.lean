import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main

/-!
# Adams §3.4: the canonical suspension homomorphism is bijective

This module proves that the canonical suspension homomorphism
`HopfInvariantOne.Impl.SteenrodSquares.Adem.suspCohomMap` is bijective in all
positive degrees.

The proof factors `suspCohomMap` as

`H^n(X) --proj*--> H^n(B) --δ--> H^{n+1}(V,B) <--excision-- H^{n+1}(ΣX,U) --j*--> H^{n+1}(ΣX)`,

where `U = suspOpenLower X`, `V = suspOpenUpper X` and `B` is the equatorial
band `U ∩ V`.  In positive degrees:

* `proj* : H^n(X) → H^n(B)` is bijective because the equatorial inclusion
  `X → B` is a homotopy inverse of `proj` (homotopy invariance and functoriality
  of singular cohomology);
* `δ : H^n(B) → H^{n+1}(V,B)` is bijective by exactness of the pair
  `(V,B)` and vanishing of the positive-degree cohomology of the contractible
  hemisphere `V`;
* excision `H^{n+1}(ΣX,U) → H^{n+1}(V,B)` is bijective;
* `j* : H^{n+1}(ΣX,U) → H^{n+1}(ΣX)` is bijective by exactness of the pair
  `(ΣX,U)` and vanishing of the positive-degree cohomology of the contractible
  hemisphere `U`.

This is Adams (1960), Theorem 3.4.9, and Steenrod–Epstein, Chapter I §2.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SteenrodSquares.Adem

/-! ### The equatorial band and its projection to `X` -/

private lemma suspRel_snd_eq {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b) :
    a.2 = b.2 := by
  induction h with
  | rel _ _ hr =>
    cases hr with
    | zero _ _ => rfl
    | one _ _ => rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma suspRel_eq_of_open {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b)
    (h0 : 0 < (a.2 : ℝ)) (h1 : (a.2 : ℝ) < 1) :
    a = b := by
  induction h with
  | rel x y hr =>
    cases hr with
    | zero _ _ => simp at h0
    | one _ _ => simp at h1
  | refl _ => rfl
  | symm x y hxy ih =>
    have ht : x.2 = y.2 := suspRel_snd_eq hxy
    exact (ih (ht ▸ h0) (ht ▸ h1)).symm
  | trans x y z hxy _ ih1 ih2 =>
    have ht : x.2 = y.2 := suspRel_snd_eq hxy
    exact (ih1 h0 h1).trans (ih2 (ht ▸ h0) (ht ▸ h1))

private lemma quot_mk_eq_of_open {X : Type*} [TopologicalSpace X]
    {x₁ x₂ : X} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := X)) (x₁, t₁) = Quot.mk (SuspRel (X := X)) (x₂, t₂))
    (h0 : 0 < (t₁ : ℝ)) (h1 : (t₁ : ℝ) < 1) :
    x₁ = x₂ ∧ t₁ = t₂ := by
  have heqv : Relation.EqvGen (SuspRel (X := X)) (x₁, t₁) (x₂, t₂) :=
    Quot.eqvGen_exact h
  have hp := suspRel_eq_of_open heqv h0 h1
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The equatorial band `U ∩ V` viewed as a subset of `suspOpenUpper X`. -/
def suspBand (X : Type*) [TopologicalSpace X] : Set ↥(suspOpenUpper X) :=
  { z | (z : Suspension X) ∈ suspOpenLower X }

private noncomputable def halfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def suspEqIncl (X : Type) [TopologicalSpace X] :
    C(X, ↥(suspBand X)) where
  toFun x :=
    ⟨⟨Quot.mk (SuspRel (X := X)) (x, halfUnit), by
      change (1 / 3 : ℝ) < (1 / 2 : ℝ); norm_num⟩, by
      change (1 / 2 : ℝ) < (2 / 3 : ℝ); norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_quot_mk.comp (continuous_id.prod_mk continuous_const)

private lemma suspBand_exists_rep {X : Type} [TopologicalSpace X] (z : ↥(suspBand X)) :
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

private noncomputable def suspEqProjFun (X : Type) [TopologicalSpace X]
    (z : ↥(suspBand X)) : X :=
  (suspBand_exists_rep z).choose

private lemma suspEqProjFun_mk {X : Type} [TopologicalSpace X]
    (z : ↥(suspBand X)) (x : X) (t : unitInterval)
    (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3)
    (hz : Quot.mk (SuspRel (X := X)) (x, t) = z.1.1) :
    suspEqProjFun X z = x := by
  have hspec := (suspBand_exists_rep z).choose_spec
  rcases hspec with ⟨t', h1', h2', hmk'⟩
  have heq : Quot.mk (SuspRel (X := X)) (suspEqProjFun X z, t') =
      Quot.mk (SuspRel (X := X)) (x, t) := hmk'.trans hz.symm
  exact (quot_mk_eq_of_open heq (by linarith) (by linarith)).1

private noncomputable def suspEqProj (X : Type) [TopologicalSpace X] :
    C(↥(suspBand X), X) where
  toFun := suspEqProjFun X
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
          have hpair := quot_mk_eq_of_open hmk (by linarith) (by linarith)
          rw [← hpair.1, ← hpair.2]
          exact ⟨hx', h1', h2'⟩
        · rintro ⟨hx, h1, h2⟩
          exact ⟨x, hx, t, h1, h2, rfl⟩
      rw [hpre]
      refine hO.prod ?_
      exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hpre_eq : suspEqProjFun X ⁻¹' O =
        (fun z : ↥(suspBand X) => z.1.1) ⁻¹' S_O := by
      ext z
      simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq]
      constructor
      · intro hzO
        rcases suspBand_exists_rep z with ⟨x, t, h1, h2, hmk⟩
        have hx : suspEqProjFun X z = x := suspEqProjFun_mk z x t h1 h2 hmk
        rw [hx] at hzO
        exact ⟨x, hzO, t, h1, h2, hmk⟩
      · rintro ⟨x, hxO, t, h1, h2, hmk⟩
        rw [suspEqProjFun_mk z x t h1 h2 hmk]
        exact hxO
    rw [hpre_eq]
    exact hS_open.preimage (continuous_subtype_val.comp continuous_subtype_val)

private lemma suspEqProj_comp_incl (X : Type) [TopologicalSpace X] :
    (suspEqProj X).comp (suspEqIncl X) = ContinuousMap.id X := by
  ext x
  exact suspEqProjFun_mk (suspEqIncl X x) x halfUnit
    (by change (1 / 3 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 2 / 3; norm_num) rfl

/-! ### Homotopy between the identity of the band and `incl ∘ proj` -/

private noncomputable def bandHeightUnit (X : Type*) [TopologicalSpace X] :
    C(↥(suspBand X), unitInterval) where
  toFun z :=
    ⟨suspHeight z.1.1, by
      have h1 : (1 / 3 : ℝ) < suspHeight z.1.1 := z.1.2
      have h2 : suspHeight z.1.1 < 2 / 3 := z.2
      constructor <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact suspHeight.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)

private noncomputable def bandInterp (s h : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (h : ℝ) + (s : ℝ) * (1 / 2), by
    have hs0 := s.2.1; have hs1 := s.2.2
    have hh0 := h.2.1; have hh1 := h.2.2
    constructor <;> nlinarith⟩

private lemma continuous_bandInterp_prod (X : Type*) [TopologicalSpace X] :
    Continuous (fun q : unitInterval × ↥(suspBand X) =>
      bandInterp q.1 (bandHeightUnit X q.2)) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun q : unitInterval × ↥(suspBand X) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hh : Continuous (fun q : unitInterval × ↥(suspBand X) =>
      (bandHeightUnit X q.2 : ℝ)) :=
    continuous_subtype_val.comp ((bandHeightUnit X).continuous.comp continuous_snd)
  have hcoeff : Continuous (fun q : unitInterval × ↥(suspBand X) =>
      (1 - (q.1 : ℝ)) * (bandHeightUnit X q.2 : ℝ) + (q.1 : ℝ) * (1 / 2)) :=
    ((continuous_const.sub hs).mul hh).add (hs.mul continuous_const)
  exact hcoeff

private noncomputable def suspBandHomotopy (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(suspBand X))
      ((suspEqIncl X).comp (suspEqProj X)) where
  toFun q :=
    ⟨⟨Quot.mk (SuspRel (X := X))
        (suspEqProj X q.2, bandInterp q.1 (bandHeightUnit X q.2)),
      by
        change (1 / 3 : ℝ) < suspHeight
          (Quot.mk (SuspRel (X := X))
            (suspEqProj X q.2, bandInterp q.1 (bandHeightUnit X q.2)))
        rw [suspHeight_mk]
        have hs0 := q.1.2.1; have hs1 := q.1.2.2
        have hh1 : (1 / 3 : ℝ) < suspHeight q.2.1.1 := q.2.1.2
        have hh2 : suspHeight q.2.1.1 < (2 / 3 : ℝ) := q.2.2
        have hb : (bandHeightUnit X q.2 : ℝ) = suspHeight q.2.1.1 := rfl
        change (1 / 3 : ℝ) < (1 - (q.1 : ℝ)) * (bandHeightUnit X q.2 : ℝ) +
          (q.1 : ℝ) * (1 / 2)
        rw [hb]
        nlinarith⟩,
      by
        change suspHeight
          (Quot.mk (SuspRel (X := X))
            (suspEqProj X q.2, bandInterp q.1 (bandHeightUnit X q.2))) < 2 / 3
        rw [suspHeight_mk]
        have hs0 := q.1.2.1; have hs1 := q.1.2.2
        have hh1 : (1 / 3 : ℝ) < suspHeight q.2.1.1 := q.2.1.2
        have hh2 : suspHeight q.2.1.1 < (2 / 3 : ℝ) := q.2.2
        have hb : (bandHeightUnit X q.2 : ℝ) = suspHeight q.2.1.1 := rfl
        change (1 - (q.1 : ℝ)) * (bandHeightUnit X q.2 : ℝ) +
          (q.1 : ℝ) * (1 / 2) < (2 / 3 : ℝ)
        rw [hb]
        nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_quot_mk.comp
      (((suspEqProj X).continuous.comp continuous_snd).prod_mk
        (continuous_bandInterp_prod X))
  map_zero_left := fun z => by
    apply Subtype.ext
    apply Subtype.ext
    change Quot.mk (SuspRel (X := X))
      (suspEqProj X z, bandInterp 0 (bandHeightUnit X z)) = z.1.1
    have h0 : bandInterp 0 (bandHeightUnit X z) = bandHeightUnit X z := by
      apply Subtype.ext
      change (1 - ((0 : unitInterval) : ℝ)) * (bandHeightUnit X z : ℝ) +
          ((0 : unitInterval) : ℝ) * (1 / 2) = (bandHeightUnit X z : ℝ)
      norm_num
    rw [h0]
    rcases suspBand_exists_rep z with ⟨x, t, h1, h2, hmk⟩
    have hproj : suspEqProj X z = x := suspEqProjFun_mk z x t h1 h2 hmk
    have hheight : bandHeightUnit X z = t := by
      apply Subtype.ext
      change suspHeight z.1.1 = (t : ℝ)
      have h := congrArg suspHeight hmk
      rw [suspHeight_mk] at h
      exact h.symm
    rw [hproj, hheight, hmk]
  map_one_left := fun z => by
    apply Subtype.ext
    apply Subtype.ext
    change Quot.mk (SuspRel (X := X))
      (suspEqProj X z, bandInterp 1 (bandHeightUnit X z)) =
      Quot.mk (SuspRel (X := X)) (suspEqProj X z, halfUnit)
    have h1 : bandInterp 1 (bandHeightUnit X z) = halfUnit := by
      apply Subtype.ext
      change (1 - ((1 : unitInterval) : ℝ)) * (bandHeightUnit X z : ℝ) +
          ((1 : unitInterval) : ℝ) * (1 / 2) = (1 / 2 : ℝ)
      norm_num
    rw [h1]

/-! ### Bijectivity of the band projection on cohomology -/

theorem cohomologyMap_suspEqProj_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective (cohomologyMap (suspEqProj X) k) := by
  have hleft : ∀ u : SingCohomology X k,
      cohomologyMap (suspEqIncl X) k (cohomologyMap (suspEqProj X) k u) = u := by
    intro u
    have h := congrArg (fun L : SingCohomology X k →ₗ[ZMod 2] SingCohomology X k => L u)
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp
        (g := suspEqProj X) (f := suspEqIncl X) k)
    rw [suspEqProj_comp_incl,
      HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id] at h
    simpa using h.symm
  constructor
  · intro a b hab
    calc a = cohomologyMap (suspEqIncl X) k (cohomologyMap (suspEqProj X) k a) :=
          (hleft a).symm
      _ = cohomologyMap (suspEqIncl X) k (cohomologyMap (suspEqProj X) k b) := by rw [hab]
      _ = b := hleft b
  · intro u
    have hhom := (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle).homotopy_invariance
      (suspBandHomotopy X) k
    rw [HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id,
      HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp
        (g := suspEqIncl X) (f := suspEqProj X) k] at hhom
    have hu : u = cohomologyMap (suspEqProj X) k
        (cohomologyMap (suspEqIncl X) k u) := by
      have h := congrArg (fun L => L u) hhom
      simpa using h
    exact ⟨cohomologyMap (suspEqIncl X) k u, hu.symm⟩

/-! ### Excision onto the equatorial band and exactness of the pair sequences -/

private lemma relCohomologyMap_bijective_of_set_eq {Y : Type} [TopologicalSpace Y]
    {S₁ S₂ B : Set Y} (hS : S₁ = S₂) (k : ℕ)
    (hbij : Function.Bijective
      (relCohomologyMap (X := ↥S₁) (Y := Y)
        (A := { x : ↥S₁ | (x : Y) ∈ B }) (B := B)
        (subtypeIncl S₁) (fun _ hx => hx) k)) :
    Function.Bijective
      (relCohomologyMap (X := ↥S₂) (Y := Y)
        (A := { x : ↥S₂ | (x : Y) ∈ B }) (B := B)
        (subtypeIncl S₂) (fun _ hx => hx) k) := by
  subst hS
  exact hbij

private lemma suspOpenUpper_excision_bijective (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
        (A := suspBand X) (B := suspOpenLower X)
        (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k) := by
  let U : Set (Suspension X) := (suspOpenUpper X)ᶜ
  have hcl : closure U ⊆ interior (suspOpenLower X) := by
    rw [(isOpen_suspOpenUpper X).isClosed_compl.closure_eq,
      (isOpen_suspOpenLower X).interior_eq]
    intro z hz
    change ¬ (1 / 3 < suspHeight z) at hz
    change suspHeight z < 2 / 3
    linarith
  have hexc := HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision
    U (suspOpenLower X) hcl k
  exact relCohomologyMap_bijective_of_set_eq (compl_compl (suspOpenUpper X)) k hexc

noncomputable def suspExcisionEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    RelSingCohomology (Suspension X) (suspOpenLower X) k ≃ₗ[ZMod 2]
      RelSingCohomology ↥(suspOpenUpper X) (suspBand X) k :=
  LinearEquiv.ofBijective
    (relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
      (A := suspBand X) (B := suspOpenLower X)
      (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k)
    (suspOpenUpper_excision_bijective X k)

private lemma connectingMap_suspBand_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (connectingMap ↥(suspOpenUpper X) (suspBand X) k) := by
  have hdom : Subsingleton (SingCohomology ↥(suspOpenUpper X) k) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact subsingleton_coho_suspOpenUpper x₀ k'
  have hcod : Subsingleton (SingCohomology ↥(suspOpenUpper X) (k + 1)) :=
    subsingleton_coho_suspOpenUpper x₀ k
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [← range_pullback_eq_ker_connectingMap] at hy
    rcases hy with ⟨z, rfl⟩
    haveI := hdom
    rw [Subsingleton.elim z 0, map_zero]
  · intro w
    have hw : w ∈ LinearMap.ker (relToAbsMap ↥(suspOpenUpper X) (suspBand X) (k + 1)) := by
      rw [LinearMap.mem_ker]
      haveI := hcod
      exact Subsingleton.elim _ _
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    exact hw

private lemma relToAbsMap_suspLower_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)) := by
  have hdom : Subsingleton (SingCohomology ↥(suspOpenLower X) k) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact subsingleton_coho_suspOpenLower x₀ k'
  have hcod : Subsingleton (SingCohomology ↥(suspOpenLower X) (k + 1)) :=
    subsingleton_coho_suspOpenLower x₀ k
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    rcases hw with ⟨y, rfl⟩
    haveI := hdom
    rw [Subsingleton.elim y 0, map_zero]
  · intro u
    have hu : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl (suspOpenLower X)) (k + 1)) := by
      rw [LinearMap.mem_ker]
      haveI := hcod
      exact Subsingleton.elim _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hu
    exact hu

/-! ### Identification of the suspension map and conclusion -/

noncomputable def suspCohomMapV2 {X : Type} [TopologicalSpace X] (k : ℕ) :
    SingCohomology X k →ₗ[ZMod 2] SingCohomology (Suspension X) (k + 1) :=
  (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)).comp
    ((suspExcisionEquiv X (k + 1)).symm.toLinearMap.comp
      ((connectingMap ↥(suspOpenUpper X) (suspBand X) k).comp
        (cohomologyMap (suspEqProj X) k)))

private lemma suspCohomMap_eq_v2 {X : Type} [TopologicalSpace X] (k : ℕ) :
    suspCohomMap (X := X) k = suspCohomMapV2 (X := X) k := rfl

private lemma singCohomology_subsingleton_of_isEmpty {X : Type} [TopologicalSpace X]
    (hX : IsEmpty X) (k : ℕ) : Subsingleton (SingCohomology X k) := by
  have hco : ∀ m : ℕ, Subsingleton (SingCochain X m) := fun m =>
    ⟨fun φ ψ => by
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
        | _ ψ =>
          congr 1
          exact Subtype.ext (Subsingleton.elim φ.1 ψ.1)⟩

private lemma isEmpty_suspension {X : Type} [TopologicalSpace X] (hX : IsEmpty X) :
    IsEmpty (Suspension X) := by
  refine ⟨fun z => ?_⟩
  refine Quot.inductionOn z (fun p => ?_)
  exact hX.false p.1

theorem suspCohomMap_bijective {X : Type} [TopologicalSpace X] (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (suspCohomMap (X := X) n) := by
  by_cases hX : IsEmpty X
  · haveI : Subsingleton (SingCohomology X n) :=
      singCohomology_subsingleton_of_isEmpty hX n
    have hSusp : IsEmpty (Suspension X) := isEmpty_suspension hX
    haveI : Subsingleton (SingCohomology (Suspension X) (n + 1)) :=
      singCohomology_subsingleton_of_isEmpty hSusp (n + 1)
    constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro y
      exact ⟨0, Subsingleton.elim _ _⟩
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    rw [suspCohomMap_eq_v2 (X := X) n]
    have hRel : Function.Bijective
        (relToAbsMap (Suspension X) (suspOpenLower X) (n + 1)) :=
      relToAbsMap_suspLower_bijective x₀ n hn
    have hConn : Function.Bijective
        (connectingMap ↥(suspOpenUpper X) (suspBand X) n) :=
      connectingMap_suspBand_bijective x₀ n hn
    have hProj : Function.Bijective (cohomologyMap (suspEqProj X) n) :=
      cohomologyMap_suspEqProj_bijective X n
    have hExc : Function.Bijective
        ((suspExcisionEquiv X (n + 1)).symm.toLinearMap) :=
      ⟨(suspExcisionEquiv X (n + 1)).symm.injective,
        (suspExcisionEquiv X (n + 1)).symm.surjective⟩
    exact hRel.comp (hExc.comp (hConn.comp hProj))

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
