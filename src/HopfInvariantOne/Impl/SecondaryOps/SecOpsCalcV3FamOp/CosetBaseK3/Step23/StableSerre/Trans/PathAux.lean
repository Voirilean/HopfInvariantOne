import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.RelInj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.SuspFlip
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma

/-!
# Auxiliary Cohomology and Path-Space Lemmas for `Step23StableSerreTrans`

Provides:
- `relToAbsMap_relCohomologyMap`, `relToAbsMap_singleton_bijective`, `relToAbsMap_suspLower_bijective`
- `suspEqProjP` and `suspCohomMap_eq_factorP` (definitionally equal to `Adem.Reduction`)
- `pathFiberHomeoLoop`, `hofibFiberHomeoLoop`, `connectingMap_pathSpace_bijective`
- `unitMul` and `continuous_unitMul` for continuous multiplication on `unitInterval`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq (suspBand suspExcisionEquiv)
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)

lemma relToAbsMap_relCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (z : RelSingCohomology Y B k) :
    cohomologyMap f k (relToAbsMap Y B k z) =
      relToAbsMap X A k (relCohomologyMap f hf k z) := by
  cases k with
  | zero => rfl
  | succ m =>
    induction z using Submodule.Quotient.induction_on with
    | H φ => rfl

lemma continuous_unitInterval_mul :
    Continuous (fun p : unitInterval × unitInterval => p.1 * p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

private lemma subsingleton_coho_punit (k : ℕ) :
    Subsingleton (SingCohomology PUnit.{1} (k + 1)) := by
  have huniq : ∀ m (σ₁ σ₂ : SingSimplex PUnit.{1} m), σ₁ = σ₂ := fun m σ₁ σ₂ => by
    ext t
  let σ₀ : ∀ m, SingSimplex PUnit.{1} m := fun m => ContinuousMap.const _ PUnit.unit
  have hcob : ∀ m (φ : SingCochain PUnit.{1} m) (σ : SingSimplex PUnit.{1} (m + 1)),
      coboundary PUnit.{1} m φ σ = ((m + 2 : ℕ) : ZMod 2) * φ (σ₀ m) := by
    intro m φ σ
    change (∑ i : Fin (m + 2), φ (σ.comp (faceMap i))) = _
    have hterm : ∀ i : Fin (m + 2), φ (σ.comp (faceMap i)) = φ (σ₀ m) := fun i =>
      congrArg φ (huniq m _ _)
    simp [hterm]
  have h1 : ∀ (c : SingCochain PUnit.{1} (k + 1)),
      coboundary PUnit.{1} (k + 1) c = 0 →
      ∃ b : SingCochain PUnit.{1} k, coboundary PUnit.{1} k b = c := by
    intro c hc
    by_cases heven : Even k
    · have hodd : ((k + 1 + 2 : ℕ) : ZMod 2) = 1 := by
        rcases heven with ⟨r, rfl⟩
        have h : (r + r + 1 + 2 : ℕ) = 2 * (r + 1) + 1 := by omega
        rw [h, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide]
        simp
      have h0 : c (σ₀ (k + 1)) = 0 := by
        have h := congrFun hc (σ₀ (k + 2))
        rw [hcob (k + 1) c (σ₀ (k + 2)), hodd, one_mul] at h
        exact h
      refine ⟨0, ?_⟩
      ext σ
      have hzero : coboundary PUnit.{1} k 0 = 0 := LinearMap.map_zero _
      rw [hzero, huniq (k + 1) σ (σ₀ (k + 1)), h0]; rfl
    · have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
        rw [Nat.not_even_iff_odd] at heven
        rcases heven with ⟨r, rfl⟩
        have h : (2 * r + 1 + 2 : ℕ) = 2 * (r + 1) + 1 := by omega
        rw [h, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide]
        simp
      refine ⟨fun _ => c (σ₀ (k + 1)), ?_⟩
      ext σ
      rw [hcob k _ σ, hodd, one_mul, huniq (k + 1) σ (σ₀ (k + 1))]
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H φ =>
    induction b using Submodule.Quotient.induction_on with
    | H ψ =>
      change Submodule.Quotient.mk φ = Submodule.Quotient.mk ψ
      rw [Submodule.Quotient.eq]
      obtain ⟨u, hu⟩ := h1 (φ.1 - ψ.1) (by rw [map_sub, φ.2, ψ.2, sub_self])
      exact ⟨u, Subtype.ext hu⟩

lemma subsingleton_coho_of_contractible {X : Type} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.const X x₀) (ContinuousMap.id X))
    (k : ℕ) : Subsingleton (SingCohomology X (k + 1)) := by
  have hhom := (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle).homotopy_invariance H (k + 1)
  have hconst : ContinuousMap.const X x₀ =
      (ContinuousMap.const PUnit.{1} x₀).comp (ContinuousMap.const X PUnit.unit) := by
    ext x; rfl
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) := subsingleton_coho_punit k
  constructor
  intro a b
  have ha : a = 0 := by
    have h1 := LinearMap.congr_fun hhom a
    rw [cohomologyMap_id, hconst, cohomologyMap_comp] at h1
    simp only [LinearMap.id_apply, LinearMap.comp_apply] at h1
    rw [← h1, Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} x₀) (k + 1) a) 0,
        map_zero]
  have hb : b = 0 := by
    have h1 := LinearMap.congr_fun hhom b
    rw [cohomologyMap_id, hconst, cohomologyMap_comp] at h1
    simp only [LinearMap.id_apply, LinearMap.comp_apply] at h1
    rw [← h1, Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} x₀) (k + 1) b) 0,
        map_zero]
  rw [ha, hb]

lemma relToAbsMap_singleton_bijective (K : Type) [TopologicalSpace K] (b₀ : K)
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap K ({b₀} : Set K) (q + 1)) := by
  have hcontr : ∀ m : ℕ, Subsingleton (SingCohomology ↥({b₀} : Set K) (m + 1)) := fun m =>
    subsingleton_coho_of_contractible ⟨b₀, rfl⟩
      { toFun := fun _ => ⟨b₀, rfl⟩
        continuous_toFun := continuous_const
        map_zero_left := fun _ => rfl
        map_one_left := fun ⟨x, hx⟩ => Subtype.ext hx.symm } m
  have hdom : Subsingleton (SingCohomology ↥({b₀} : Set K) q) := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact hcontr q'
  have hcod : Subsingleton (SingCohomology ↥({b₀} : Set K) (q + 1)) := hcontr q
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    rcases hw with ⟨y, rfl⟩
    haveI := hdom
    rw [Subsingleton.elim y 0, map_zero]
  · intro u
    have hu : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl ({b₀} : Set K)) (q + 1)) := by
      rw [LinearMap.mem_ker]
      haveI := hcod
      exact Subsingleton.elim _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hu
    exact hu

lemma relToAbsMap_suspLower_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap (Suspension X) (suspOpenLower X) (q + 1)) := by
  have hdom : Subsingleton (SingCohomology ↥(suspOpenLower X) q) := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact subsingleton_coho_suspOpenLower x₀ q'
  have hcod : Subsingleton (SingCohomology ↥(suspOpenLower X) (q + 1)) :=
    subsingleton_coho_suspOpenLower x₀ q
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    rcases hw with ⟨y, rfl⟩
    haveI := hdom
    rw [Subsingleton.elim y 0, map_zero]
  · intro u
    have hu : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl (suspOpenLower X)) (q + 1)) := by
      rw [LinearMap.mem_ker]
      haveI := hcod
      exact Subsingleton.elim _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hu
    exact hu

/-! ### Reproduction of the equatorial band projection (definitionally equal to `Adem.Reduction`) -/

private lemma suspRel_snd_eqP {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b) : a.2 = b.2 := by
  induction h with
  | rel _ _ hr => cases hr <;> rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma suspRel_eq_of_openP {X : Type*} [TopologicalSpace X]
    {a b : X × unitInterval} (h : Relation.EqvGen (SuspRel (X := X)) a b)
    (h0 : 0 < (a.2 : ℝ)) (h1 : (a.2 : ℝ) < 1) : a = b := by
  induction h with
  | rel _ _ hr => cases hr with
    | zero _ _ => simp at h0
    | one _ _ => simp at h1
  | refl _ => rfl
  | symm x y hxy ih =>
    have ht : x.2 = y.2 := suspRel_snd_eqP hxy
    exact (ih (ht ▸ h0) (ht ▸ h1)).symm
  | trans x y z hxy _ ih1 ih2 =>
    have ht : x.2 = y.2 := suspRel_snd_eqP hxy
    exact (ih1 h0 h1).trans (ih2 (ht ▸ h0) (ht ▸ h1))

lemma quot_mk_eq_of_openP {X : Type*} [TopologicalSpace X]
    {x₁ x₂ : X} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := X)) (x₁, t₁) = Quot.mk (SuspRel (X := X)) (x₂, t₂))
    (h0 : 0 < (t₁ : ℝ)) (h1 : (t₁ : ℝ) < 1) : x₁ = x₂ ∧ t₁ = t₂ := by
  have hp := suspRel_eq_of_openP (Quot.eqvGen_exact h) h0 h1
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

lemma suspBand_exists_repP {X : Type} [TopologicalSpace X] (z : ↥(suspBand X)) :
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

noncomputable def suspEqProjFunP (X : Type) [TopologicalSpace X]
    (z : ↥(suspBand X)) : X :=
  (suspBand_exists_repP z).choose

lemma suspEqProjFunP_mk {X : Type} [TopologicalSpace X]
    (z : ↥(suspBand X)) (x : X) (t : unitInterval)
    (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3)
    (hz : Quot.mk (SuspRel (X := X)) (x, t) = z.1.1) :
    suspEqProjFunP X z = x := by
  rcases (suspBand_exists_repP z).choose_spec with ⟨t', h1', h2', hmk'⟩
  have heq : Quot.mk (SuspRel (X := X)) (suspEqProjFunP X z, t') =
      Quot.mk (SuspRel (X := X)) (x, t) := hmk'.trans hz.symm
  exact (quot_mk_eq_of_openP heq (by linarith) (by linarith)).1

noncomputable def suspEqProjP (X : Type) [TopologicalSpace X] :
    C(↥(suspBand X), X) where
  toFun := suspEqProjFunP X
  continuous_toFun := by
    rw [continuous_def]
    intro O hO
    let S_O : Set (Suspension X) :=
      { w | ∃ x ∈ O, ∃ t : unitInterval,
        1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ Quot.mk (SuspRel (X := X)) (x, t) = w }
    have hS_open : IsOpen S_O := by
      rw [isOpen_coinduced]
      have hpre : Quot.mk (SuspRel (X := X)) ⁻¹' S_O =
          O ×ˢ { t : unitInterval | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3 } := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq, Set.mem_prod]
        constructor
        · rintro ⟨x', hx', t', h1', h2', heq⟩
          have hpair := quot_mk_eq_of_openP heq (by linarith) (by linarith)
          exact ⟨hpair.1 ▸ hx', hpair.2 ▸ h1', hpair.2 ▸ h2'⟩
        · rintro ⟨hx, h1, h2⟩
          exact ⟨x, hx, t, h1, h2, rfl⟩
      rw [hpre]
      exact hO.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const))
    have hpre_band : suspEqProjFunP X ⁻¹' O =
        (fun z : ↥(suspBand X) => (z.1.1 : Suspension X)) ⁻¹' S_O := by
      ext z
      simp only [Set.mem_preimage, S_O, Set.mem_setOf_eq]
      constructor
      · intro hz
        rcases (suspBand_exists_repP z).choose_spec with ⟨t, h1, h2, hmk⟩
        exact ⟨suspEqProjFunP X z, hz, t, h1, h2, hmk⟩
      · rintro ⟨x, hx, t, h1, h2, hmk⟩
        rw [suspEqProjFunP_mk z x t h1 h2 hmk]
        exact hx
    rw [hpre_band]
    exact hS_open.preimage (continuous_subtype_val.comp continuous_subtype_val)

lemma suspCohomMap_eq_factorP {X : Type} [TopologicalSpace X] (k : ℕ) :
    suspCohomMap (X := X) k =
      (relToAbsMap (Suspension X) (suspOpenLower X) (k + 1)).comp
        ((suspExcisionEquiv X (k + 1)).symm.toLinearMap.comp
          ((connectingMap ↥(suspOpenUpper X) (suspBand X) k).comp
            (cohomologyMap (suspEqProjP X) k))) := rfl

/-! ### Path-space fiber homeomorphisms and contractibility -/

/-- Homeomorphism between the fiber `p_P⁻¹{b₀}` of `HomotopyFiber (id K) b₀` and `LoopSpace K b₀`. -/
def pathFiberHomeoLoop (K : Type) [TopologicalSpace K] (b₀ : K) :
    ↥((homotopyFiberProj (ContinuousMap.id K) b₀) ⁻¹' {b₀}) ≃ₜ
      HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀ where
  toFun p := ⟨p.1.1.2, p.1.2.1, by rw [p.1.2.2]; exact p.2⟩
  invFun γ := ⟨⟨(b₀, γ.1), γ.2.1, γ.2.2⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    rcases p with ⟨⟨⟨x, γ⟩, h0, h1⟩, hx⟩
    change (b₀, γ) = (x, γ)
    have hxb : x = b₀ := hx
    rw [hxb]
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prod_mk continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Homeomorphism between `p⁻¹{x₀}` in `HomotopyFiber k (k x₀)` and `LoopSpace K (k x₀)`. -/
def hofibFiberHomeoLoop {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    ↥((homotopyFiberProj k (k x₀)) ⁻¹' {x₀}) ≃ₜ
      HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K (k x₀) where
  toFun p := ⟨p.1.1.2, p.1.2.1, by
    have hx : p.1.1.1 = x₀ := p.2
    rw [p.1.2.2, hx]⟩
  invFun γ := ⟨⟨(x₀, γ.1), γ.2.1, γ.2.2⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    rcases p with ⟨⟨⟨x, γ⟩, h0, h1⟩, hx⟩
    change (x₀, γ) = (x, γ)
    have hxb : x = x₀ := hx
    rw [hxb]
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prod_mk continuous_subtype_val).subtype_mk _).subtype_mk _

lemma pathSpace_contractible (K : Type) [TopologicalSpace K] (b₀ : K) (k : ℕ) :
    Subsingleton (SingCohomology (HomotopyFiber (ContinuousMap.id K) b₀) (k + 1)) := by
  let P := HomotopyFiber (ContinuousMap.id K) b₀
  let p₀ : P := ⟨(b₀, ContinuousMap.const unitInterval b₀), ⟨rfl, rfl⟩⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.const P p₀) (ContinuousMap.id P) :=
    { toFun := fun q =>
        ⟨(q.2.1.2 q.1,
          ⟨fun s => q.2.1.2 (q.1 * s),
            q.2.1.2.continuous.comp
              (continuous_unitInterval_mul.comp (continuous_const.prod_mk continuous_id))⟩),
         ⟨by change q.2.1.2 (q.1 * 0) = b₀; simp [q.2.2.1],
          by change q.2.1.2 (q.1 * 1) = q.2.1.2 q.1; simp⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
            continuous_fst)).prod_mk ?_
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prod_mk
            (continuous_unitInterval_mul.comp
              ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))
      map_zero_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact p.2.1
        · ext s; change p.1.2 (0 * s) = b₀; simp [p.2.1]
      map_one_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact p.2.2
        · ext s; change p.1.2 (1 * s) = p.1.2 s; simp }
  exact subsingleton_coho_of_contractible p₀ H k

lemma connectingMap_pathSpace_bijective (K : Type) [TopologicalSpace K] (b₀ : K)
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective
      (connectingMap (HomotopyFiber (ContinuousMap.id K) b₀)
        ((homotopyFiberProj (ContinuousMap.id K) b₀) ⁻¹' {b₀}) q) := by
  have hdom : Subsingleton (SingCohomology (HomotopyFiber (ContinuousMap.id K) b₀) q) := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact pathSpace_contractible K b₀ q'
  have hcod : Subsingleton (SingCohomology (HomotopyFiber (ContinuousMap.id K) b₀) (q + 1)) :=
    pathSpace_contractible K b₀ q
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [← range_pullback_eq_ker_connectingMap] at hy
    rcases hy with ⟨z, rfl⟩
    haveI := hdom
    rw [Subsingleton.elim z 0, map_zero]
  · intro w
    have hw : w ∈ LinearMap.ker (relToAbsMap (HomotopyFiber (ContinuousMap.id K) b₀)
        ((homotopyFiberProj (ContinuousMap.id K) b₀) ⁻¹' {b₀}) (q + 1)) := by
      rw [LinearMap.mem_ker]
      haveI := hcod
      exact Subsingleton.elim _ _
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hw
    exact hw

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
