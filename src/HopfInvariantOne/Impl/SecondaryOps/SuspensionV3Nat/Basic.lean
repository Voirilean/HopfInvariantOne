import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.Basic
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction

/-!
# Naturality of the canonical suspension isomorphism (`M10M_NAT`)

Proves `HopfInvariantOne.Specs.SecondaryOpsV3.NaturalSuspensionStatement`:
for every family of Steenrod squares satisfying `SteenrodSquaresAxioms`, the canonical
suspension isomorphism `suspCohomMap` of Adams (1960), §3.4–3.5, is natural with respect
to the functorial suspension maps `suspMap f : C(ΣX, ΣY)` (Adams §3.4–3.5), and commutes
with all Steenrod squares (reusing `SuspensionV2Stab.suspCohomMap_sq`).

The naturality proof factors `suspCohomMap` as
`H^n(X) --proj*--> H^n(B) --δ--> H^{n+1}(V,B) <--excision-- H^{n+1}(ΣX,U) --j*--> H^{n+1}(ΣX)`
and checks naturality of each factor (`proj`, connecting map, excision, `relToAbsMap`).
The band projection `suspEqProj` is private in `Adem.Reduction`; we reproduce its
definition verbatim (definitionally equal to the original) in order to inspect it.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq (suspExcisionEquiv)
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)

/-! ### Reproduction of the private equatorial projection of `Adem.Reduction` -/

private lemma suspRel_snd_eqV3 {X : Type*} [TopologicalSpace X]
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

private lemma suspRel_eq_of_openV3 {X : Type*} [TopologicalSpace X]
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
    have ht : x.2 = y.2 := suspRel_snd_eqV3 hxy
    exact (ih (ht ▸ h0) (ht ▸ h1)).symm
  | trans x y z hxy _ ih1 ih2 =>
    have ht : x.2 = y.2 := suspRel_snd_eqV3 hxy
    exact (ih1 h0 h1).trans (ih2 (ht ▸ h0) (ht ▸ h1))

private lemma quot_mk_eq_of_openV3 {X : Type*} [TopologicalSpace X]
    {x₁ x₂ : X} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := X)) (x₁, t₁) = Quot.mk (SuspRel (X := X)) (x₂, t₂))
    (h0 : 0 < (t₁ : ℝ)) (h1 : (t₁ : ℝ) < 1) :
    x₁ = x₂ ∧ t₁ = t₂ := by
  have heqv : Relation.EqvGen (SuspRel (X := X)) (x₁, t₁) (x₂, t₂) :=
    Quot.eqvGen_exact h
  have hp := suspRel_eq_of_openV3 heqv h0 h1
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The equatorial band `U ∩ V` viewed as a subset of `suspOpenUpper X`
(reproduction of the private `suspBand` of `Adem.Reduction`). -/
private def suspBandV3 (X : Type*) [TopologicalSpace X] : Set ↥(suspOpenUpper X) :=
  { z | (z : Suspension X) ∈ suspOpenLower X }

private lemma suspBand_exists_repV3 {X : Type} [TopologicalSpace X] (z : ↥(suspBandV3 X)) :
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

private noncomputable def suspEqProjFunV3 (X : Type) [TopologicalSpace X]
    (z : ↥(suspBandV3 X)) : X :=
  (suspBand_exists_repV3 z).choose

private lemma suspEqProjFun_mkV3 {X : Type} [TopologicalSpace X]
    (z : ↥(suspBandV3 X)) (x : X) (t : unitInterval)
    (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3)
    (hz : Quot.mk (SuspRel (X := X)) (x, t) = z.1.1) :
    suspEqProjFunV3 X z = x := by
  have hspec := (suspBand_exists_repV3 z).choose_spec
  rcases hspec with ⟨t', h1', h2', hmk'⟩
  have heq : Quot.mk (SuspRel (X := X)) (suspEqProjFunV3 X z, t') =
      Quot.mk (SuspRel (X := X)) (x, t) := hmk'.trans hz.symm
  exact (quot_mk_eq_of_openV3 heq (by linarith) (by linarith)).1

private noncomputable def suspEqProjV3 (X : Type) [TopologicalSpace X] :
    C(↥(suspBandV3 X), X) where
  toFun := suspEqProjFunV3 X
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
          have hpair := quot_mk_eq_of_openV3 hmk (by linarith) (by linarith)
          rw [← hpair.1, ← hpair.2]
          exact ⟨hx', h1', h2'⟩
        · rintro ⟨hx, h1, h2⟩
          exact ⟨x, hx, t, h1, h2, rfl⟩
      rw [hpre]
      refine hO.prod ?_
      exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hpre_eq : suspEqProjFunV3 X ⁻¹' O =
        (fun z : ↥(suspBandV3 X) => z.1.1) ⁻¹' S_O := by
      ext z
      simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq]
      constructor
      · intro hzO
        rcases suspBand_exists_repV3 z with ⟨x, t, h1, h2, hmk⟩
        have hx : suspEqProjFunV3 X z = x := suspEqProjFun_mkV3 z x t h1 h2 hmk
        rw [hx] at hzO
        exact ⟨x, hzO, t, h1, h2, hmk⟩
      · rintro ⟨x, hxO, t, h1, h2, hmk⟩
        rw [suspEqProjFun_mkV3 z x t h1 h2 hmk]
        exact hxO
    rw [hpre_eq]
    exact hS_open.preimage (continuous_subtype_val.comp continuous_subtype_val)

/-! ### The suspension map `suspMap f` on heights, hemispheres and the band -/

private lemma suspMap_mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (t : unitInterval) :
    suspMap f (Quot.mk (SuspRel (X := X)) (x, t)) =
      Quot.mk (SuspRel (X := Y)) (f x, t) := rfl

private lemma suspHeight_suspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (z : Suspension X) :
    suspHeight (suspMap f z) = suspHeight z := by
  refine Quot.inductionOn z ?_
  rintro ⟨x, t⟩
  rw [suspMap_mk, suspHeight_mk, suspHeight_mk]

private lemma mapsTo_suspOpenLower_suspMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    Set.MapsTo (suspMap f) (suspOpenLower X) (suspOpenLower Y) := by
  intro z hz
  change suspHeight (suspMap f z) < 2 / 3
  rw [suspHeight_suspMap]
  exact hz

private lemma mapsTo_suspOpenUpper_suspMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    Set.MapsTo (suspMap f) (suspOpenUpper X) (suspOpenUpper Y) := by
  intro z hz
  change 1 / 3 < suspHeight (suspMap f z)
  rw [suspHeight_suspMap]
  exact hz

private noncomputable def upperSuspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(↥(suspOpenUpper X), ↥(suspOpenUpper Y)) where
  toFun z := ⟨suspMap f (z.1 : Suspension X), by
    change 1 / 3 < suspHeight (suspMap f (z.1 : Suspension X))
    rw [suspHeight_suspMap]
    exact z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (suspMap f).continuous.comp continuous_subtype_val

private lemma mapsTo_suspBand_upperSuspMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    Set.MapsTo (upperSuspMap f) (suspBandV3 X) (suspBandV3 Y) := by
  intro z hz
  change suspHeight (upperSuspMap f z : Suspension Y) < 2 / 3
  change suspHeight (suspMap f (z.1 : Suspension X)) < 2 / 3
  rw [suspHeight_suspMap]
  exact hz

private noncomputable def bandSuspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(↥(suspBandV3 X), ↥(suspBandV3 Y)) where
  toFun z := ⟨(upperSuspMap f) z.1, mapsTo_suspBand_upperSuspMap f z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (upperSuspMap f).continuous.comp continuous_subtype_val

/-! ### Naturality of the factors of `suspCohomMap` -/

private lemma relToAbsMap_relCohomologyMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (z : RelSingCohomology Y B k) :
    cohomologyMap f k (relToAbsMap Y B k z) =
      relToAbsMap X A k (relCohomologyMap f hf k z) := by
  cases k with
  | zero => rfl
  | succ k =>
    induction z using Submodule.Quotient.induction_on with
    | _ φ => rfl

private lemma exists_cocycle_repV3 {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    ∃ α : LinearMap.ker (coboundary X n), toCohomologyClass n α = x := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | _ α => exact ⟨α, rfl⟩

private lemma cohomologyMap_toCohomologyClassV3 {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (φ : LinearMap.ker (coboundary Y n)) :
    cohomologyMap f n (toCohomologyClass n φ) =
      toCohomologyClass n ⟨cochainPullback f n φ.1, by
        change coboundary X n (cochainPullback f n φ.1) = 0
        rw [coboundary_pullback, φ.2, map_zero]⟩ := by
  cases n <;> rfl

private lemma connectingMap_naturalV3 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (u : SingCohomology B k) :
    relCohomologyMap f hf (k + 1) (connectingMap Y B k u) =
      connectingMap X A k
        (cohomologyMap (⟨fun a => ⟨f a.1, hf a.2⟩,
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(A, B)) k u) := by
  rcases exists_cocycle_repV3 k u with ⟨ψ, rfl⟩
  let fA : C(A, B) := ⟨fun a => ⟨f a.1, hf a.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcomm : f.comp (subtypeIncl A) = (subtypeIncl B).comp fA := by ext a; rfl
  have hmk : connectingMap Y B k (toCohomologyClass k ψ) =
      Submodule.Quotient.mk (connectingCocycle Y B k ψ) := by
    cases k <;> rfl
  rw [hmk, cohomologyMap_toCohomologyClassV3]
  let β : SingCochain X k := cochainPullback f k (extendCochain Y B k ψ.1)
  have hβ : cochainPullback (subtypeIncl A) k β = cochainPullback fA k ψ.1 := by
    ext σ
    change extendCochain Y B k ψ.1 ((f.comp (subtypeIncl A)).comp σ) = ψ.1 (fA.comp σ)
    rw [hcomm]
    have hpb := congrFun (pullback_extendCochain Y B k ψ.1) (fA.comp σ)
    simpa [cochainPullback, ContinuousMap.comp_assoc] using hpb
  have hrel : coboundary X k β ∈ RelSingCochain X A (k + 1) := by
    rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ,
      coboundary_pullback, ψ.2, map_zero]
  have hcocyc : relCoboundary X A (k + 1) ⟨coboundary X k β, hrel⟩ = 0 := by
    apply Subtype.ext
    change ((coboundary X (k + 1)).comp (coboundary X k)) β = 0
    rw [coboundary_comp_coboundary, LinearMap.zero_apply]
  rw [connectingMap_toCohomologyClass_eq_of_lift X A k _ β hβ hrel hcocyc]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1

/-- Naturality of the excision equivalence with respect to a map of pairs
`(ΣX, U_X) → (ΣY, U_Y)` induced by a map on the open upper hemispheres. -/
private lemma suspExcisionEquiv_applyV3 {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : RelSingCohomology (Suspension X) (suspOpenLower X) k) :
    suspExcisionEquiv X k x =
      relCohomologyMap (X := ↥(suspOpenUpper X)) (Y := Suspension X)
        (A := suspBandV3 X) (B := suspOpenLower X)
        (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) k x := rfl

private lemma suspExcisionEquiv_naturalV3 {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y]
    (g : C(Suspension X, Suspension Y))
    (hgL : Set.MapsTo g (suspOpenLower X) (suspOpenLower Y))
    (gV : C(↥(suspOpenUpper X), ↥(suspOpenUpper Y)))
    (hgV : ∀ z : ↥(suspOpenUpper X), (gV z : Suspension Y) = g (z : Suspension X))
    (hgB : Set.MapsTo gV (suspBandV3 X) (suspBandV3 Y))
    (k : ℕ)
    (z : RelSingCohomology ↥(suspOpenUpper Y) (suspBandV3 Y) k) :
    relCohomologyMap g hgL k ((suspExcisionEquiv Y k).symm.toLinearMap z) =
      (suspExcisionEquiv X k).symm.toLinearMap (relCohomologyMap gV hgB k z) := by
  have hsubX : Set.MapsTo (subtypeIncl (suspOpenUpper X))
      (suspBandV3 X) (suspOpenLower X) := fun _ hx => hx
  have hsubY : Set.MapsTo (subtypeIncl (suspOpenUpper Y))
      (suspBandV3 Y) (suspOpenLower Y) := fun _ hx => hx
  have hL : (suspExcisionEquiv X k)
      (relCohomologyMap g hgL k ((suspExcisionEquiv Y k).symm.toLinearMap z)) =
      relCohomologyMap gV hgB k z := by
    rw [suspExcisionEquiv_applyV3]
    rw [← LinearMap.comp_apply]
    rw [← relCohomologyMap_comp (g := g) (hg := hgL)
      (f := subtypeIncl (suspOpenUpper X)) (hf := hsubX)]
    have hmap : g.comp (subtypeIncl (suspOpenUpper X)) =
        (subtypeIncl (suspOpenUpper Y)).comp gV := by
      ext z
      exact (hgV z).symm
    have hmapcongr :
        relCohomologyMap (g.comp (subtypeIncl (suspOpenUpper X)))
          (hgL.comp hsubX) k =
        relCohomologyMap ((subtypeIncl (suspOpenUpper Y)).comp gV)
          (hsubY.comp hgB) k :=
      relCohomologyMap_congr hmap (hgL.comp hsubX) (hsubY.comp hgB) k
    rw [hmapcongr]
    rw [relCohomologyMap_comp (g := subtypeIncl (suspOpenUpper Y))
      (hg := hsubY) (f := gV) (hf := hgB)]
    change relCohomologyMap gV hgB k
      (relCohomologyMap (subtypeIncl (suspOpenUpper Y)) hsubY k
        ((suspExcisionEquiv Y k).symm.toLinearMap z)) =
      relCohomologyMap gV hgB k z
    have hEY : relCohomologyMap (subtypeIncl (suspOpenUpper Y)) hsubY k
        ((suspExcisionEquiv Y k).symm.toLinearMap z) = z := by
      have h1 : (suspExcisionEquiv Y k) ((suspExcisionEquiv Y k).symm.toLinearMap z) = z :=
        LinearEquiv.apply_symm_apply (suspExcisionEquiv Y k) z
      have h2 : (suspExcisionEquiv Y k) ((suspExcisionEquiv Y k).symm.toLinearMap z) =
          relCohomologyMap (subtypeIncl (suspOpenUpper Y)) hsubY k
            ((suspExcisionEquiv Y k).symm.toLinearMap z) :=
        suspExcisionEquiv_applyV3 k _
      exact h2.symm.trans h1
    rw [hEY]
  have hR : (suspExcisionEquiv X k)
      ((suspExcisionEquiv X k).symm.toLinearMap (relCohomologyMap gV hgB k z)) =
      relCohomologyMap gV hgB k z :=
    LinearEquiv.apply_symm_apply (suspExcisionEquiv X k) (relCohomologyMap gV hgB k z)
  exact (suspExcisionEquiv X k).injective (hL.trans hR.symm)

/-! ### Naturality of the band projection -/

private lemma suspEqProjV3_comp_bandSuspMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (suspEqProjV3 Y).comp (bandSuspMap f) = f.comp (suspEqProjV3 X) := by
  ext z
  rcases suspBand_exists_repV3 z with ⟨x, t, h1, h2, hmk⟩
  have hX : suspEqProjV3 X z = x := suspEqProjFun_mkV3 z x t h1 h2 hmk
  have hYval : Quot.mk (SuspRel (X := Y)) (f x, t) = (bandSuspMap f z).1.1 := by
    change Quot.mk (SuspRel (X := Y)) (f x, t) = suspMap f (z.1.1 : Suspension X)
    rw [← hmk]
    rfl
  have hY : suspEqProjV3 Y (bandSuspMap f z) = f x :=
    suspEqProjFun_mkV3 (bandSuspMap f z) (f x) t h1 h2 hYval
  simp only [ContinuousMap.comp_apply]
  rw [hX, hY]

/-! ### Factorization of `suspCohomMap` through the equatorial projection -/

private noncomputable def suspCohomMapFactor (X : Type) [TopologicalSpace X] (k : ℕ) :
    SingCohomology X k →ₗ[ZMod 2] SingCohomology (Suspension X) (k + 1) :=
  (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)).comp
    ((suspExcisionEquiv X (k + 1)).symm.toLinearMap.comp
      ((connectingMap ↥(suspOpenUpper X) (suspBandV3 X) k).comp
        (cohomologyMap (suspEqProjV3 X) k)))

private lemma suspCohomMap_eq_factor {X : Type} [TopologicalSpace X] (k : ℕ) :
    suspCohomMap (X := X) k = suspCohomMapFactor X k := rfl

/-! ### Naturality of `suspCohomMap` -/

theorem suspCohomMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SingCohomology Y n) :
    suspCohomMap (X := X) n (cohomologyMap f n x) =
      cohomologyMap (suspMap f) (n + 1) (suspCohomMap (X := Y) n x) := by
  rw [suspCohomMap_eq_factor (X := X) n, suspCohomMap_eq_factor (X := Y) n]
  simp only [suspCohomMapFactor, LinearMap.comp_apply]
  have hComm :
      cohomologyMap (bandSuspMap f) n (cohomologyMap (suspEqProjV3 Y) n x) =
        cohomologyMap (suspEqProjV3 X) n (cohomologyMap f n x) := by
    have hco := congrArg (fun g => cohomologyMap g n) (suspEqProjV3_comp_bandSuspMap f)
    change cohomologyMap ((suspEqProjV3 Y).comp (bandSuspMap f)) n =
      cohomologyMap (f.comp (suspEqProjV3 X)) n at hco
    rw [cohomologyMap_comp, cohomologyMap_comp] at hco
    exact congrArg (fun L : SingCohomology Y n →ₗ[ZMod 2]
        SingCohomology (↥(suspBandV3 X)) n => L x) hco
  rw [relToAbsMap_relCohomologyMap (suspMap f) (mapsTo_suspOpenLower_suspMap f) (n + 1)]
  rw [suspExcisionEquiv_naturalV3 (suspMap f) (mapsTo_suspOpenLower_suspMap f)
    (upperSuspMap f) (fun _ => rfl) (mapsTo_suspBand_upperSuspMap f) (n + 1)]
  change relToAbsMap (Suspension X) (suspOpenLower X) (n + 1)
      ((suspExcisionEquiv X (n + 1)).symm.toLinearMap
        (connectingMap ↥(suspOpenUpper X) (suspBandV3 X) n
          (cohomologyMap (suspEqProjV3 X) n (cohomologyMap f n x)))) =
    relToAbsMap (Suspension X) (suspOpenLower X) (n + 1)
      ((suspExcisionEquiv X (n + 1)).symm.toLinearMap
        (relCohomologyMap (upperSuspMap f) (mapsTo_suspBand_upperSuspMap f) (n + 1)
          (connectingMap ↥(suspOpenUpper Y) (suspBandV3 Y) n
            (cohomologyMap (suspEqProjV3 Y) n x))))
  rw [connectingMap_naturalV3 (upperSuspMap f) (mapsTo_suspBand_upperSuspMap f) n
    (cohomologyMap (suspEqProjV3 Y) n x)]
  change relToAbsMap (Suspension X) (suspOpenLower X) (n + 1)
      ((suspExcisionEquiv X (n + 1)).symm.toLinearMap
        (connectingMap ↥(suspOpenUpper X) (suspBandV3 X) n
          (cohomologyMap (suspEqProjV3 X) n (cohomologyMap f n x)))) =
    relToAbsMap (Suspension X) (suspOpenLower X) (n + 1)
      ((suspExcisionEquiv X (n + 1)).symm.toLinearMap
        (connectingMap ↥(suspOpenUpper X) (suspBandV3 X) n
          (cohomologyMap (bandSuspMap f) n (cohomologyMap (suspEqProjV3 Y) n x))))
  rw [hComm]

/-! ### The natural suspension statement -/

/-- Adams (1960), §3.4–3.5: existence of a suspension isomorphism that commutes with all
Steenrod squares and is natural in the space. -/
theorem naturalSuspensionStatement :
    HopfInvariantOne.Specs.SecondaryOpsV3.NaturalSuspensionStatement := by
  intro S hS
  have hbij : ∀ {X : Type} [TopologicalSpace X] (n : ℕ), 1 ≤ n →
      Function.Bijective (suspCohomMap (X := X) n) :=
    HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective
  refine ⟨HopfInvariantOne.Impl.SecondaryOps.SuspensionV2.suspensionStructure S hbij, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_⟩
    intro X _ k n hn x
    exact HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.suspCohomMap_sq S hS k n hn x
  · intro X Y _ _ f n hn x
    exact suspCohomMap_natural f n x

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat
