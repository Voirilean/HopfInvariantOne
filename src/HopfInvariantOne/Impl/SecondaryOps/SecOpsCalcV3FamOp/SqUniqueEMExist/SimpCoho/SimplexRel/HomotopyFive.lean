import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-!
# Relative Cohomology Bijectivity via Pair LES and the Five Lemma

Provides:
1. Naturality of `PairLES.connectingMap` and `relToAbsMap`.
2. The Five Lemma over `ZMod 2`.
3. `relCohomologyMap_bijective_of_abs_bijective`: a map of pairs inducing bijections on absolute
   cohomology of total spaces and subspaces induces bijections on relative cohomology.
4. `cohomologyMap_bijective_of_homotopyEquiv` and `relSingCohomology_subsingleton_of_contractible`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.PairLES

/-- Restriction of a map of pairs `f : (X, A) → (Y, B)` to subspaces `A → B`. -/
def restrictSub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(↥A, ↥B) :=
  ⟨fun a => ⟨f a.1, hf a.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Naturality of `relToAbsMap`. -/
lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : RelSingCohomology Y B n) :
    cohomologyMap f n (relToAbsMap Y B n x) = relToAbsMap X A n (relCohomologyMap f hf n x) := by
  cases n with
  | zero => apply Subtype.ext; rfl
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl

/-- Naturality of `PairLES.connectingMap`. -/
lemma pairConnectingMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (u : SingCohomology (↥B) n) :
    relCohomologyMap f hf (n + 1) (connectingMap Y B n u) =
      connectingMap X A n (cohomologyMap (restrictSub f hf) n u) := by
  have hnat : ∀ (ψ : LinearMap.ker (coboundary (↥B) n)),
      let ψ₁ : LinearMap.ker (coboundary (↥A) n) :=
        ⟨cochainPullback (restrictSub f hf) n ψ.1, by
          change coboundary (↥A) n (cochainPullback (restrictSub f hf) n ψ.1) = 0
          rw [coboundary_pullback, ψ.2, map_zero]⟩
      relCohomologyMap f hf (n + 1) (connectingMap Y B n (toCohomologyClass n ψ)) =
        connectingMap X A n (toCohomologyClass n ψ₁) := by
    intro ψ ψ₁
    have hmk : connectingMap Y B n (toCohomologyClass n ψ) =
        Submodule.Quotient.mk (connectingCocycle Y B n ψ) := by
      cases n <;> rfl
    rw [hmk]
    let β : SingCochain X n := cochainPullback f n (extendCochain Y B n ψ.1)
    have hβ : cochainPullback (subtypeIncl A) n β = ψ₁.1 := by
      ext τ
      have hcomp : f.comp ((subtypeIncl A).comp τ) =
          (subtypeIncl B).comp ((restrictSub f hf).comp τ) := by
        ext t; rfl
      change extendCochain Y B n ψ.1 (f.comp ((subtypeIncl A).comp τ)) =
        ψ.1 ((restrictSub f hf).comp τ)
      rw [hcomp]
      exact congrFun (pullback_extendCochain Y B n ψ.1) ((restrictSub f hf).comp τ)
    have hrel : coboundary X n β ∈ RelSingCochain X A (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ]
      exact ψ₁.2
    have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n β, hrel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) β = 0
      simp [coboundary_comp_coboundary]
    rw [connectingMap_toCohomologyClass_eq_of_lift X A n ψ₁ β hβ hrel hcocyc]
    rfl
  cases n with
  | zero => exact hnat u
  | succ n =>
      induction u using Submodule.Quotient.induction_on with
      | _ ψ => exact hnat ψ

/-- The Five Lemma for `ZMod 2`-linear maps. -/
lemma fiveLemma_bijective
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [Module (ZMod 2) A₁] [AddCommGroup A₂] [Module (ZMod 2) A₂]
    [AddCommGroup A₃] [Module (ZMod 2) A₃] [AddCommGroup A₄] [Module (ZMod 2) A₄]
    [AddCommGroup A₅] [Module (ZMod 2) A₅]
    [AddCommGroup B₁] [Module (ZMod 2) B₁] [AddCommGroup B₂] [Module (ZMod 2) B₂]
    [AddCommGroup B₃] [Module (ZMod 2) B₃] [AddCommGroup B₄] [Module (ZMod 2) B₄]
    [AddCommGroup B₅] [Module (ZMod 2) B₅]
    (f₁ : A₁ →ₗ[ZMod 2] A₂) (f₂ : A₂ →ₗ[ZMod 2] A₃)
    (f₃ : A₃ →ₗ[ZMod 2] A₄) (f₄ : A₄ →ₗ[ZMod 2] A₅)
    (h₁ : B₁ →ₗ[ZMod 2] B₂) (h₂ : B₂ →ₗ[ZMod 2] B₃)
    (h₃ : B₃ →ₗ[ZMod 2] B₄) (h₄ : B₄ →ₗ[ZMod 2] B₅)
    (g₁ : A₁ →ₗ[ZMod 2] B₁) (g₂ : A₂ →ₗ[ZMod 2] B₂)
    (g₃ : A₃ →ₗ[ZMod 2] B₃) (g₄ : A₄ →ₗ[ZMod 2] B₄) (g₅ : A₅ →ₗ[ZMod 2] B₅)
    (heA₂ : LinearMap.range f₁ = LinearMap.ker f₂)
    (heA₃ : LinearMap.range f₂ = LinearMap.ker f₃)
    (heA₄ : LinearMap.range f₃ = LinearMap.ker f₄)
    (heB₂ : LinearMap.range h₁ = LinearMap.ker h₂)
    (heB₃ : LinearMap.range h₂ = LinearMap.ker h₃)
    (heB₄ : LinearMap.range h₃ = LinearMap.ker h₄)
    (hc₁ : ∀ x, h₁ (g₁ x) = g₂ (f₁ x))
    (hc₂ : ∀ x, h₂ (g₂ x) = g₃ (f₂ x))
    (hc₃ : ∀ x, h₃ (g₃ x) = g₄ (f₃ x))
    (hc₄ : ∀ x, h₄ (g₄ x) = g₅ (f₄ x))
    (hg₁ : Function.Surjective g₁) (hg₂ : Function.Bijective g₂)
    (hg₄ : Function.Bijective g₄) (hg₅ : Function.Injective g₅) :
    Function.Bijective g₃ := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a₃ ha₃
    have h4 : f₃ a₃ = 0 := by
      apply hg₄.1
      rw [map_zero, ← hc₃, ha₃, map_zero]
    have ha₃_ker : a₃ ∈ LinearMap.ker f₃ := h4
    rw [← heA₃] at ha₃_ker
    rcases ha₃_ker with ⟨a₂, rfl⟩
    have hb₂_ker : g₂ a₂ ∈ LinearMap.ker h₂ := by
      change h₂ (g₂ a₂) = 0
      rw [hc₂, ha₃]
    rw [← heB₂] at hb₂_ker
    rcases hb₂_ker with ⟨b₁, hb₁⟩
    rcases hg₁ b₁ with ⟨a₁, rfl⟩
    have ha₂ : a₂ = f₁ a₁ := by
      apply hg₂.1
      rw [← hc₁, hb₁]
    rw [ha₂]
    have : f₁ a₁ ∈ LinearMap.ker f₂ := by rw [← heA₂]; exact ⟨a₁, rfl⟩
    exact this
  · intro b₃
    rcases hg₄.2 (h₃ b₃) with ⟨a₄, ha₄⟩
    have ha₄_ker : a₄ ∈ LinearMap.ker f₄ := by
      change f₄ a₄ = 0
      apply hg₅
      rw [map_zero, ← hc₄, ha₄]
      have : h₃ b₃ ∈ LinearMap.ker h₄ := by rw [← heB₄]; exact ⟨b₃, rfl⟩
      exact this
    rw [← heA₄] at ha₄_ker
    rcases ha₄_ker with ⟨a₃, rfl⟩
    have hdiff_ker : b₃ - g₃ a₃ ∈ LinearMap.ker h₃ := by
      change h₃ (b₃ - g₃ a₃) = 0
      rw [map_sub, hc₃, ha₄, sub_self]
    rw [← heB₃] at hdiff_ker
    rcases hdiff_ker with ⟨b₂, hb₂⟩
    rcases hg₂.2 b₂ with ⟨a₂, rfl⟩
    refine ⟨a₃ + f₂ a₂, ?_⟩
    rw [map_add, ← hc₂, hb₂]
    abel

/-- A map of pairs inducing bijections on absolute cohomology of total spaces and subspaces
induces bijections on relative cohomology in all degrees. -/
theorem relCohomologyMap_bijective_of_abs_bijective
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (hXY : ∀ n, Function.Bijective (cohomologyMap f n))
    (hAB : ∀ n, Function.Bijective (cohomologyMap (restrictSub f hf) n)) :
    ∀ n, Function.Bijective (relCohomologyMap f hf n) := by
  have hcomm_sub : ∀ n (y : SingCohomology Y n),
      cohomologyMap (subtypeIncl A) n (cohomologyMap f n y) =
        cohomologyMap (restrictSub f hf) n (cohomologyMap (subtypeIncl B) n y) := by
    intro n y
    have hf_eq : f.comp (subtypeIncl A) = (subtypeIncl B).comp (restrictSub f hf) := by
      ext a; rfl
    have h1 := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp f (subtypeIncl A) n) y
    have h2 := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp (subtypeIncl B)
        (restrictSub f hf) n) y
    dsimp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, hf_eq, h2]
  intro n
  cases n with
  | zero =>
      constructor
      · intro x₁ x₂ h
        apply relToAbsMap_zero_injective Y B
        apply (hXY 0).1
        rw [relToAbsMap_natural f hf 0 x₁, relToAbsMap_natural f hf 0 x₂, h]
      · intro u
        rcases (hXY 0).2 (relToAbsMap X A 0 u) with ⟨y, hy⟩
        have hy_ker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl B) 0) := by
          change cohomologyMap (subtypeIncl B) 0 y = 0
          apply (hAB 0).1
          rw [map_zero, ← hcomm_sub 0 y, hy]
          have : relToAbsMap X A 0 u ∈ LinearMap.ker (cohomologyMap (subtypeIncl A) 0) := by
            rw [← range_relToAbsMap_eq_ker_pullback X A 0]
            exact ⟨u, rfl⟩
          exact this
        rw [← range_relToAbsMap_eq_ker_pullback Y B 0] at hy_ker
        rcases hy_ker with ⟨v, rfl⟩
        refine ⟨v, ?_⟩
        apply relToAbsMap_zero_injective X A
        rw [← relToAbsMap_natural f hf 0 v, hy]
  | succ n =>
      exact fiveLemma_bijective
        (cohomologyMap (subtypeIncl B) n) (connectingMap Y B n)
        (relToAbsMap Y B (n + 1)) (cohomologyMap (subtypeIncl B) (n + 1))
        (cohomologyMap (subtypeIncl A) n) (connectingMap X A n)
        (relToAbsMap X A (n + 1)) (cohomologyMap (subtypeIncl A) (n + 1))
        (cohomologyMap f n) (cohomologyMap (restrictSub f hf) n)
        (relCohomologyMap f hf (n + 1)) (cohomologyMap f (n + 1))
        (cohomologyMap (restrictSub f hf) (n + 1))
        (range_pullback_eq_ker_connectingMap Y B n)
        (range_connectingMap_eq_ker_relToAbsMap Y B n)
        (range_relToAbsMap_eq_ker_pullback Y B (n + 1))
        (range_pullback_eq_ker_connectingMap X A n)
        (range_connectingMap_eq_ker_relToAbsMap X A n)
        (range_relToAbsMap_eq_ker_pullback X A (n + 1))
        (hcomm_sub n)
        (fun u => (pairConnectingMap_natural f hf n u).symm)
        (fun x => (relToAbsMap_natural f hf (n + 1) x).symm)
        (hcomm_sub (n + 1))
        (hXY n).2 (hAB n) (hXY (n + 1)) (hAB (n + 1)).1

/-- A homotopy equivalence induces bijections on mod 2 singular cohomology in all degrees. -/
theorem cohomologyMap_bijective_of_homotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X)) (n : ℕ) :
    Function.Bijective (cohomologyMap f n) := by
  have h1 : (cohomologyMap g n).comp (cohomologyMap f n) = LinearMap.id := by
    rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp f g n,
      HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance hfg n,
      HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id]
  have h2 : (cohomologyMap f n).comp (cohomologyMap g n) = LinearMap.id := by
    rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp g f n,
      HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance hgf n,
      HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id]
  exact ⟨Function.LeftInverse.injective (fun y => LinearMap.congr_fun h1 y),
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun h2 x)⟩

/-- If both `X` and `A` are contractible to a common basepoint `a₀ ∈ A`, then
`H^m(X, A; ℤ₂) = 0` for all `m : ℕ`. -/
theorem relSingCohomology_subsingleton_of_contractible
    {X : Type} [TopologicalSpace X] {A : Set X} (a₀ : ↥A)
    (hcX : ContinuousMap.Homotopy (ContinuousMap.const X a₀.1) (ContinuousMap.id X))
    (hcA : ContinuousMap.Homotopy (ContinuousMap.const (↥A) a₀) (ContinuousMap.id (↥A)))
    (m : ℕ) : Subsingleton (RelSingCohomology X A m) := by
  let f : C(PUnit.{1}, X) := ContinuousMap.const PUnit.{1} a₀.1
  have hf : Set.MapsTo f (Set.univ : Set PUnit.{1}) A := fun _ _ => a₀.2
  have hXY : ∀ n, Function.Bijective (cohomologyMap f n) := by
    intro n
    apply cohomologyMap_bijective_of_homotopyEquiv f (ContinuousMap.const X PUnit.unit) hcX
    exact ContinuousMap.Homotopy.refl _
  have hAB : ∀ n, Function.Bijective (cohomologyMap (restrictSub f hf) n) := by
    intro n
    let gA : C(↥A, ↥(Set.univ : Set PUnit.{1})) :=
      ContinuousMap.const (↥A) ⟨PUnit.unit, trivial⟩
    have hcomp1 : (restrictSub f hf).comp gA = ContinuousMap.const (↥A) a₀ := by ext a; rfl
    have hcomp2 : gA.comp (restrictSub f hf) = ContinuousMap.id _ := by
      ext ⟨⟨⟩, _⟩
    apply cohomologyMap_bijective_of_homotopyEquiv (restrictSub f hf) gA
    · rw [hcomp1]; exact hcA
    · rw [hcomp2]; exact ContinuousMap.Homotopy.refl _
  have hbij := relCohomologyMap_bijective_of_abs_bijective f hf hXY hAB m
  have hsub : Subsingleton (RelSingCohomology PUnit.{1} (Set.univ : Set PUnit.{1}) m) := by
    cases m with
    | zero =>
        refine ⟨fun x y => ?_⟩
        apply Subtype.ext; apply Subtype.ext; ext σ
        rw [x.1.2 σ (Set.subset_univ _), y.1.2 σ (Set.subset_univ _)]
    | succ m =>
        refine ⟨fun x y => ?_⟩
        induction x using Submodule.Quotient.induction_on with
        | _ φ =>
          induction y using Submodule.Quotient.induction_on with
          | _ ψ =>
            congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
            rw [φ.1.2 σ (Set.subset_univ _), ψ.1.2 σ (Set.subset_univ _)]
  exact Function.Injective.subsingleton hbij.1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel
