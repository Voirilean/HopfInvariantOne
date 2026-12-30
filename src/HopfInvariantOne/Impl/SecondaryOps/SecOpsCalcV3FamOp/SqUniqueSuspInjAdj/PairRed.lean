import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.ConePath
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit

/-!
# Pair-LES Reduction for `ConeToPathRelInj`

Reduces injectivity of `coneToPath^* : H^q(P_{b₀} B, Ω_{b₀,b₁} B; ℤ₂) → H^q(Cone X, coneBase X; ℤ₂)`
for all `q ≥ 1` to:
- `q = 1`: `PathConnectedSpace (PathFiber B b₀ b₁)` (making `H^1(P_{b₀} B, Ω_{b₀,b₁} B; ℤ₂)` subsingleton);
- `q ≥ 2`: injectivity of `adjMap^* : H^{q-1}(Ω_{b₀,b₁} B; ℤ₂) → H^{q-1}(X; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell

noncomputable section

/-- Naturality of the pair-LES connecting homomorphism `connectingMap`. -/
lemma connectingMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : SingCohomology B n) :
    relCohomologyMap f hf (n + 1) (connectingMap Y B n x) =
      connectingMap X A n (cohomologyMap (restrictPair f hf) n x) := by
  have hstep : ∀ ψ : LinearMap.ker (coboundary B n),
      relCohomologyMap f hf (n + 1) (connectingMap Y B n (toCohomologyClass n ψ)) =
        connectingMap X A n (toCohomologyClass n (cocyclePullback (restrictPair f hf) n ψ)) := by
    intro ψ
    let β : SingCochain Y n := extendCochain Y B n ψ.1
    have hβ_pull : cochainPullback (subtypeIncl A) n (cochainPullback f n β) =
        (cocyclePullback (restrictPair f hf) n ψ).1 := by
      ext τ
      have hcomp : f.comp ((subtypeIncl A).comp τ) =
          (subtypeIncl B).comp ((restrictPair f hf).comp τ) := by
        ext t; rfl
      change β (f.comp ((subtypeIncl A).comp τ)) = ψ.1 ((restrictPair f hf).comp τ)
      rw [hcomp]
      exact congrFun (pullback_extendCochain Y B n ψ.1) ((restrictPair f hf).comp τ)
    have hrel : coboundary X n (cochainPullback f n β) ∈ RelSingCochain X A (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ_pull]
      exact (cocyclePullback (restrictPair f hf) n ψ).2
    have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n (cochainPullback f n β), hrel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) (cochainPullback f n β) = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [connectingMap_toCohomologyClass_eq_of_lift X A n
      (cocyclePullback (restrictPair f hf) n ψ) (cochainPullback f n β) hβ_pull hrel hcocyc]
    have hLHS : connectingMap Y B n (toCohomologyClass n ψ) =
        Submodule.Quotient.mk (connectingCocycle Y B n ψ) := by
      cases n <;> rfl
    rw [hLHS]
    change Submodule.Quotient.mk (relCocyclePullback f hf (n + 1) (connectingCocycle Y B n ψ)) = _
    congr 1
  cases n with
  | zero => exact hstep x
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ ψ =>
        have h1 : toCohomologyClass (n + 1) ψ = Submodule.Quotient.mk ψ := rfl
        have h2 : cohomologyMap (restrictPair f hf) (n + 1) (Submodule.Quotient.mk ψ) =
            toCohomologyClass (n + 1) (cocyclePullback (restrictPair f hf) (n + 1) ψ) := by
          rw [cohomologyMap_succ_mk]; rfl
        rw [h2, ← h1]
        exact hstep ψ

/-- For a contractible space `X` and `k ≥ 1`, `connectingMap X A k` is bijective. -/
lemma connectingMap_bijective_of_contractible {X : Type} [TopologicalSpace X]
    [ContractibleSpace X] (A : Set X) (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (connectingMap X A k) := by
  haveI : Subsingleton (SingCohomology X k) :=
    subsingleton_cohomology_of_contractible
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle X k hk
  haveI : Subsingleton (SingCohomology X (k + 1)) :=
    subsingleton_cohomology_of_contractible
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle X (k + 1) (by omega)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← range_pullback_eq_ker_connectingMap]
    rw [Submodule.eq_bot_iff]
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  · rw [← LinearMap.range_eq_top, range_connectingMap_eq_ker_relToAbsMap]
    rw [Submodule.eq_top_iff']
    intro z
    exact Subsingleton.elim _ _

/-- On a path-connected space `A`, every `0`-cocycle is a scalar multiple of `cohomologyOne A`. -/
lemma exists_smul_cohomologyOne_of_pathConnected {A : Type} [TopologicalSpace A]
    [PathConnectedSpace A] (φ : SingCohomology A 0) :
    ∃ c : ZMod 2, φ = c • cohomologyOne A := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  let σ₀ : SingSimplex A 0 := ContinuousMap.const _ a₀
  let pt0 : StdSimplex 0 := ⟨fun _ => 1, by
    change ∑ _ : Fin 1, (1 : NNReal) = 1
    simp⟩
  refine ⟨φ.1 σ₀, ?_⟩
  apply Subtype.ext
  ext σ
  let a₁ : A := σ pt0
  have hσ_eq : σ = ContinuousMap.const _ a₁ := by
    ext t
    have ht : t = pt0 := by
      apply Subtype.ext
      funext (i : Fin 1)
      have hsum : ∑ j : Fin 1, t.1 j = 1 := t.2
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact hsum
    rw [ht]
    rfl
  obtain ⟨γ⟩ := PathConnectedSpace.joined a₀ a₁
  have hH : ContinuousMap.Homotopy
      (ContinuousMap.const Unit a₀) (ContinuousMap.const Unit a₁) :=
    { toFun := fun p => γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }
  have hcoh := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hH 0
  have heval := congrFun (congrArg Subtype.val (congrArg (fun L => L φ) hcoh))
    (ContinuousMap.const (StdSimplex 0) ())
  rw [hσ_eq]
  change φ.1 (ContinuousMap.const _ a₁) = φ.1 σ₀ * (1 : ZMod 2)
  rw [mul_one]
  exact heval.symm

/-- If `X` is contractible and `A` is path-connected, then `H^1(X, A; ℤ₂)` is subsingleton. -/
lemma subsingleton_relCohomology_one_of_contractible_pathConnected
    {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    (A : Set X) [PathConnectedSpace A] :
    Subsingleton (RelSingCohomology X A 1) := by
  haveI : Subsingleton (SingCohomology X 1) :=
    subsingleton_cohomology_of_contractible
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle X 1 (le_refl 1)
  have hsurj : Function.Surjective (cohomologyMap (subtypeIncl A) 0) := by
    intro φ
    obtain ⟨c, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected φ
    refine ⟨c • cohomologyOne X, ?_⟩
    rw [map_smul]
    congr 1
  have hker : LinearMap.ker (connectingMap X A 0) = ⊤ := by
    rw [← range_pullback_eq_ker_connectingMap, LinearMap.range_eq_top.mpr hsurj]
  have hrange : LinearMap.range (connectingMap X A 0) = ⊤ := by
    rw [range_connectingMap_eq_ker_relToAbsMap, Submodule.eq_top_iff']
    intro z
    exact Subsingleton.elim _ _
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ LinearMap.range (connectingMap X A 0) := by rw [hrange]; trivial
  have hb : b ∈ LinearMap.range (connectingMap X A 0) := by rw [hrange]; trivial
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  have hx : connectingMap X A 0 x = 0 := by
    have : x ∈ LinearMap.ker (connectingMap X A 0) := by rw [hker]; trivial
    exact this
  have hy : connectingMap X A 0 y = 0 := by
    have : y ∈ LinearMap.ker (connectingMap X A 0) := by rw [hker]; trivial
    exact this
  rw [hx, hy]

/-- Pair-LES reduction: for fixed `(X, B, ε, x₀)` with `PathConnectedSpace (PathFiber B b₀ b₁)`,
`relCohomologyMap (coneToPath ε x₀) _ q` is injective for all `q ≥ 1` provided
`cohomologyMap (adjMap ε x₀) r` is injective for all `r ≥ 1`. -/
theorem coneToPath_relCohomologyMap_injective_of_adjMap_injective
    {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (x₀ : X) (ε : C(Suspension X, B))
    [PathConnectedSpace (PathFiber B (ε (suspSouth x₀)) (ε (suspNorth x₀)))]
    (hadj : ∀ r : ℕ, 1 ≤ r → Function.Injective (cohomologyMap (adjMap ε x₀) r))
    (q : ℕ) (hq : 1 ≤ q) :
    Function.Injective (relCohomologyMap (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) q) := by
  haveI : ContractibleSpace (Cone X) := contractibleSpace_cone x₀
  cases q with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      haveI : Subsingleton
          (RelSingCohomology (PathSpace B (ε (suspSouth x₀)))
            (PathFiber B (ε (suspSouth x₀)) (ε (suspNorth x₀))) 1) :=
        subsingleton_relCohomology_one_of_contractible_pathConnected _
      intro a b _
      exact Subsingleton.elim a b
    | succ k =>
      have hbij_cone := connectingMap_bijective_of_contractible (coneBase X) (k + 1) (by omega)
      have hbij_path := connectingMap_bijective_of_contractible
        (PathFiber B (ε (suspSouth x₀)) (ε (suspNorth x₀))) (k + 1) (by omega)
      intro y₁ y₂ hy
      obtain ⟨u₁, rfl⟩ := hbij_path.2 y₁
      obtain ⟨u₂, rfl⟩ := hbij_path.2 y₂
      rw [connectingMap_natural, connectingMap_natural] at hy
      have hu : cohomologyMap (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) (k + 1) u₁ =
          cohomologyMap (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) (k + 1) u₂ :=
        hbij_cone.1 hy
      have hu' : cohomologyMap (adjMap ε x₀) (k + 1) u₁ =
          cohomologyMap (adjMap ε x₀) (k + 1) u₂ := by
        dsimp only [adjMap]
        have hcomp : ∀ u, cohomologyMap
            ((restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)).comp
              (coneBaseHomeo X : C(X, coneBase X))) (k + 1) u =
            cohomologyMap (coneBaseHomeo X : C(X, coneBase X)) (k + 1)
              (cohomologyMap (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)) (k + 1) u) := by
          intro u
          induction u using Submodule.Quotient.induction_on with
          | _ ψ => rfl
        rw [hcomp, hcomp, hu]
      rw [hadj (k + 1) (by omega) hu']

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
