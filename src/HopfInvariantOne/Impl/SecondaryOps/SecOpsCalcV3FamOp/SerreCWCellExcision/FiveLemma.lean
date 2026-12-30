import Mathlib.Topology.Homotopy.Equiv
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-!
# Five-lemma for relative mod 2 singular cohomology and commutative-square transfers

Given a map of pairs `f : (X, A) → (Y, B)` inducing bijections on absolute mod 2
singular cohomology `H^k(Y) → H^k(X)` and subspace cohomology `H^k(B) → H^k(A)`
for all `k`, the induced map `relCohomologyMap f hf q : H^q(Y, B) → H^q(X, A)`
is bijective for every `q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-- Restriction of a pair map `f : (X, A) → (Y, B)` to the subspaces `A → B`. -/
def restrictPairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) where
  toFun a := ⟨f a.1, hf a.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk (fun a => hf a.2)

lemma relCohomologyMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relCohomologyMap f hf n = relCohomologyMap g hg n := by
  subst hfg; rfl

lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : RelSingCohomology Y B n) :
    cohomologyMap f n (relToAbsMap Y B n x) =
      relToAbsMap X A n (relCohomologyMap f hf n x) := by
  cases n with
  | zero =>
      apply Subtype.ext; ext σ; rfl
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl

lemma subtypeIncl_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : SingCohomology Y n) :
    cohomologyMap (restrictPairMap f hf) n (cohomologyMap (subtypeIncl B) n x) =
      cohomologyMap (subtypeIncl A) n (cohomologyMap f n x) := by
  have h1 : (subtypeIncl B).comp (restrictPairMap f hf) = f.comp (subtypeIncl A) := by
    ext a; rfl
  have h2 := congrArg (fun g => cohomologyMap g n x) h1
  simpa [cohomologyMap_comp] using h2

private def cocyclePullback' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (ψ : LinearMap.ker (coboundary Y n)) :
    LinearMap.ker (coboundary X n) :=
  ⟨cochainPullback f n ψ.1, by
    change coboundary X n (cochainPullback f n ψ.1) = 0
    rw [coboundary_pullback, ψ.2, map_zero]⟩

lemma connectingMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : SingCohomology B n) :
    relCohomologyMap f hf (n + 1) (connectingMap Y B n x) =
      connectingMap X A n (cohomologyMap (restrictPairMap f hf) n x) := by
  have hstep : ∀ ψ : LinearMap.ker (coboundary B n),
      relCohomologyMap f hf (n + 1) (connectingMap Y B n (toCohomologyClass n ψ)) =
        connectingMap X A n (toCohomologyClass n (cocyclePullback' (restrictPairMap f hf) n ψ)) := by
    intro ψ
    let β : SingCochain Y n := extendCochain Y B n ψ.1
    have hβ_pull : cochainPullback (subtypeIncl A) n (cochainPullback f n β) =
        (cocyclePullback' (restrictPairMap f hf) n ψ).1 := by
      ext τ
      have hcomp : f.comp ((subtypeIncl A).comp τ) =
          (subtypeIncl B).comp ((restrictPairMap f hf).comp τ) := by
        ext t; rfl
      change β (f.comp ((subtypeIncl A).comp τ)) = ψ.1 ((restrictPairMap f hf).comp τ)
      rw [hcomp]
      exact congrFun (pullback_extendCochain Y B n ψ.1) ((restrictPairMap f hf).comp τ)
    have hrel : coboundary X n (cochainPullback f n β) ∈ RelSingCochain X A (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ_pull]
      exact (cocyclePullback' (restrictPairMap f hf) n ψ).2
    have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n (cochainPullback f n β), hrel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) (cochainPullback f n β) = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [connectingMap_toCohomologyClass_eq_of_lift X A n
      (cocyclePullback' (restrictPairMap f hf) n ψ) (cochainPullback f n β) hβ_pull hrel hcocyc]
    have hLHS : connectingMap Y B n (toCohomologyClass n ψ) =
        Submodule.Quotient.mk (connectingCocycle Y B n ψ) := by
      cases n <;> rfl
    rw [hLHS]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
  cases n with
  | zero => exact hstep x
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ ψ =>
        have h1 : toCohomologyClass (n + 1) ψ = Submodule.Quotient.mk ψ := rfl
        have h2 : cohomologyMap (restrictPairMap f hf) (n + 1) (Submodule.Quotient.mk ψ) =
            toCohomologyClass (n + 1) (cocyclePullback' (restrictPairMap f hf) (n + 1) ψ) := rfl
        rw [h2, ← h1]
        exact hstep ψ

/-- Five-lemma on the pair long exact sequence: if `f : (X, A) → (Y, B)` induces
bijections on `H^*(Y) → H^*(X)` and `H^*(B) → H^*(A)` in all degrees, then it
induces a bijection on `H^q(Y, B) → H^q(X, A)` in every degree `q`. -/
theorem bijective_relCohomologyMap_of_abs_and_sub_bijective
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (hf_bi : ∀ k, Function.Bijective (cohomologyMap f k))
    (hfA_bi : ∀ k, Function.Bijective (cohomologyMap (restrictPairMap f hf) k))
    (q : ℕ) :
    Function.Bijective (relCohomologyMap f hf q) := by
  cases q with
  | zero =>
      constructor
      · intro y₁ y₂ hy
        have h1 : relToAbsMap X A 0 (relCohomologyMap f hf 0 y₁) =
            relToAbsMap X A 0 (relCohomologyMap f hf 0 y₂) := congrArg _ hy
        rw [← relToAbsMap_natural, ← relToAbsMap_natural] at h1
        exact relToAbsMap_zero_injective Y B ((hf_bi 0).1 h1)
      · intro x
        obtain ⟨y, hy⟩ := (hf_bi 0).2 (relToAbsMap X A 0 x)
        have hker : cohomologyMap (subtypeIncl B) 0 y = 0 := by
          apply (hfA_bi 0).1
          rw [map_zero, subtypeIncl_natural, hy]
          have hmem : relToAbsMap X A 0 x ∈ LinearMap.ker (cohomologyMap (subtypeIncl A) 0) := by
            rw [← range_relToAbsMap_eq_ker_pullback]
            exact ⟨x, rfl⟩
          exact hmem
        have hmemY : y ∈ LinearMap.range (relToAbsMap Y B 0) := by
          rw [range_relToAbsMap_eq_ker_pullback]
          exact hker
        obtain ⟨z, hz⟩ := hmemY
        refine ⟨z, relToAbsMap_zero_injective X A ?_⟩
        rw [← relToAbsMap_natural, hz, hy]
  | succ n =>
      constructor
      · -- Injectivity via 5-lemma
        intro y₁ y₂ hy
        have hsub : relCohomologyMap f hf (n + 1) (y₁ - y₂) = 0 := by
          rw [map_sub, hy, sub_self]
        suffices h0 : y₁ - y₂ = 0 from sub_eq_zero.mp h0
        set z := y₁ - y₂
        have hz_abs : relToAbsMap Y B (n + 1) z = 0 := by
          apply (hf_bi (n + 1)).1
          rw [map_zero, relToAbsMap_natural, hsub, map_zero]
        have hz_rng : z ∈ LinearMap.range (connectingMap Y B n) := by
          rw [range_connectingMap_eq_ker_relToAbsMap]
          exact hz_abs
        obtain ⟨b, hb⟩ := hz_rng
        have ha_ker : cohomologyMap (restrictPairMap f hf) n b ∈
            LinearMap.ker (connectingMap X A n) := by
          change connectingMap X A n (cohomologyMap (restrictPairMap f hf) n b) = 0
          rw [← connectingMap_natural, hb, hsub]
        rw [← range_pullback_eq_ker_connectingMap] at ha_ker
        obtain ⟨x, hx⟩ := ha_ker
        obtain ⟨y, hy'⟩ := (hf_bi n).2 x
        have hb_eq : cohomologyMap (subtypeIncl B) n y = b := by
          apply (hfA_bi n).1
          rw [subtypeIncl_natural, hy', hx]
        rw [← hb, ← hb_eq]
        have hmem : cohomologyMap (subtypeIncl B) n y ∈ LinearMap.ker (connectingMap Y B n) := by
          rw [← range_pullback_eq_ker_connectingMap]
          exact ⟨y, rfl⟩
        exact hmem
      · -- Surjectivity via 5-lemma
        intro x
        obtain ⟨y, hy⟩ := (hf_bi (n + 1)).2 (relToAbsMap X A (n + 1) x)
        have hkerB : cohomologyMap (subtypeIncl B) (n + 1) y = 0 := by
          apply (hfA_bi (n + 1)).1
          rw [map_zero, subtypeIncl_natural, hy]
          have hmem : relToAbsMap X A (n + 1) x ∈
              LinearMap.ker (cohomologyMap (subtypeIncl A) (n + 1)) := by
            rw [← range_relToAbsMap_eq_ker_pullback]
            exact ⟨x, rfl⟩
          exact hmem
        have hy_rng : y ∈ LinearMap.range (relToAbsMap Y B (n + 1)) := by
          rw [range_relToAbsMap_eq_ker_pullback]
          exact hkerB
        obtain ⟨z₁, hz₁⟩ := hy_rng
        have hdiff_ker : x - relCohomologyMap f hf (n + 1) z₁ ∈
            LinearMap.ker (relToAbsMap X A (n + 1)) := by
          change relToAbsMap X A (n + 1) (x - relCohomologyMap f hf (n + 1) z₁) = 0
          rw [map_sub, ← relToAbsMap_natural, hz₁, hy, sub_self]
        rw [← range_connectingMap_eq_ker_relToAbsMap] at hdiff_ker
        obtain ⟨a, ha⟩ := hdiff_ker
        obtain ⟨b, hb⟩ := (hfA_bi n).2 a
        refine ⟨z₁ + connectingMap Y B n b, ?_⟩
        rw [map_add, connectingMap_natural, hb, ha]
        abel

/-- Homotopy equivalence induces bijections on mod 2 singular cohomology. -/
lemma bijective_cohomologyMap_of_homotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    Function.Bijective (cohomologyMap e.toFun k) := by
  have hHI := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  obtain ⟨Hl⟩ := e.left_inv
  obtain ⟨Hr⟩ := e.right_inv
  have hl := hHI.homotopy_invariance Hl k
  have hr := hHI.homotopy_invariance Hr k
  rw [cohomologyMap_comp, cohomologyMap_id] at hl hr
  constructor
  · intro x y hxy
    have h1 := congrArg (cohomologyMap e.invFun k) hxy
    have hx : cohomologyMap e.invFun k (cohomologyMap e.toFun k x) = x :=
      LinearMap.congr_fun hr x
    have hy : cohomologyMap e.invFun k (cohomologyMap e.toFun k y) = y :=
      LinearMap.congr_fun hr y
    rw [← hx, h1, hy]
  · intro y
    exact ⟨cohomologyMap e.invFun k y, LinearMap.congr_fun hl y⟩

/-- Special case: thickening `A ⊆ B` where the inclusion `A ↪ B` is a homotopy equivalence
induces bijections `H^q(X, B) → H^q(X, A)` in every degree `q`. -/
lemma bijective_relCohomologyMap_thicken
    {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (e : ContinuousMap.HomotopyEquiv A B)
    (he : e.toFun = restrictPairMap (ContinuousMap.id X) hAB) (q : ℕ) :
    Function.Bijective (relCohomologyMap (ContinuousMap.id X) hAB q) := by
  apply bijective_relCohomologyMap_of_abs_and_sub_bijective (ContinuousMap.id X) hAB
  · intro k
    rw [cohomologyMap_id]
    exact Function.bijective_id
  · intro k
    rw [← he]
    exact bijective_cohomologyMap_of_homotopyEquiv e k

/-- Commutative-square transfer: if `e₂ ∘ L₁ = L₂ ∘ e₁` with `e₁, e₂` bijective,
then `L₂` bijective implies `L₁` bijective, and `L₂` injective implies `L₁` injective. -/
lemma transfer_bijective_injective
    {V₁ V₂ W₁ W₂ : Type*}
    {L₁ : V₁ → V₂} {L₂ : W₁ → W₂} {e₁ : V₁ → W₁} {e₂ : V₂ → W₂}
    (hcomm : ∀ x, e₂ (L₁ x) = L₂ (e₁ x))
    (he₁ : Function.Bijective e₁) (he₂ : Function.Bijective e₂) :
    (Function.Bijective L₂ → Function.Bijective L₁) ∧
    (Function.Injective L₂ → Function.Injective L₁) := by
  have hinj : Function.Injective L₂ → Function.Injective L₁ := by
    intro hL₂ x y hxy
    apply he₁.1
    apply hL₂
    rw [← hcomm x, ← hcomm y, hxy]
  refine ⟨fun hL₂ => ⟨hinj hL₂.1, ?_⟩, hinj⟩
  intro y
  obtain ⟨w, hw⟩ := hL₂.2 (e₂ y)
  obtain ⟨x, rfl⟩ := he₁.2 w
  exact ⟨x, he₂.1 (by rw [hcomm, hw])⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
