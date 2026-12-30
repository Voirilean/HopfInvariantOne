import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit

/-!
# Abstract reduction for `SuspensionUnique`

Reduces `SuspensionUnique` to the existence, for each `n ≥ 1`, of a representing space
`(K, ι)` with `H^n(K; ℤ₂) = {0, ι}` (`ι ≠ 0`) and weak representability of `H^n(–; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit

/-- A space `K` with a nonzero class `ι ∈ H^n(K; ℤ₂)` spanning `H^n(K; ℤ₂)` and weakly
representing `H^n(–; ℤ₂)` on all topological spaces. -/
structure WeakEMModel (n : ℕ) where
  space : Type
  top : TopologicalSpace space
  ι : @SingCohomology space top n
  ι_ne_zero : ι ≠ 0
  cohom_span : ∀ y : @SingCohomology space top n, y = 0 ∨ y = ι
  weak_rep : ∀ {X : Type} [TopologicalSpace X] (x : SingCohomology X n),
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, X)) (f : @ContinuousMap Y space _ top),
      Function.Injective (cohomologyMap p n) ∧
      cohomologyMap p n x = @cohomologyMap Y space _ top f n ι

lemma suspMap_cohomologyMap_injective
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) {n : ℕ} (hn : 1 ≤ n)
    (hp : Function.Injective (cohomologyMap p n)) :
    Function.Injective (cohomologyMap (suspMap p) (n + 1)) := by
  intro a b hab
  obtain ⟨a', rfl⟩ := (σ.susp n hn).surjective a
  obtain ⟨b', rfl⟩ := (σ.susp n hn).surjective b
  have h1 : σ.susp n hn (cohomologyMap p n a') = σ.susp n hn (cohomologyMap p n b') := by
    rw [hσ.natural p n hn a', hσ.natural p n hn b', hab]
  have h2 : a' = b' := hp ((σ.susp n hn).injective h1)
  rw [h2]

theorem suspensionUnique_of_weakEMModel
    (hM : ∀ (n : ℕ), 1 ≤ n → Nonempty (WeakEMModel n)) :
    SuspensionUnique := by
  intro S₁ S₂ σ₁ σ₂ _hS₁ _hS₂ hσ₁ hσ₂ X _ n hn x
  obtain ⟨M⟩ := hM n hn
  letI : TopologicalSpace M.space := M.top
  have hι : σ₁.susp n hn M.ι = σ₂.susp n hn M.ι := by
    have hspan : ∀ z : SingCohomology (Suspension M.space) (n + 1),
        z = 0 ∨ z = σ₁.susp n hn M.ι := by
      intro z
      obtain ⟨y, rfl⟩ := (σ₁.susp n hn).surjective z
      rcases M.cohom_span y with rfl | rfl
      · left; exact map_zero _
      · right; rfl
    rcases hspan (σ₂.susp n hn M.ι) with hzero | heq
    · exfalso
      have : M.ι = 0 := (σ₂.susp n hn).injective (by simpa [map_zero] using hzero)
      exact M.ι_ne_zero this
    · exact heq.symm
  obtain ⟨Y, instY, p, f, hp_inj, hpf⟩ := M.weak_rep x
  letI : TopologicalSpace Y := instY
  have hs_inj := suspMap_cohomologyMap_injective hσ₁ p hn hp_inj
  apply hs_inj
  calc
    cohomologyMap (suspMap p) (n + 1) (σ₁.susp n hn x)
        = σ₁.susp n hn (cohomologyMap p n x) := (hσ₁.natural p n hn x).symm
    _ = σ₁.susp n hn (cohomologyMap f n M.ι) := by rw [hpf]
    _ = cohomologyMap (suspMap f) (n + 1) (σ₁.susp n hn M.ι) := hσ₁.natural f n hn M.ι
    _ = cohomologyMap (suspMap f) (n + 1) (σ₂.susp n hn M.ι) := by rw [hι]
    _ = σ₂.susp n hn (cohomologyMap f n M.ι) := (hσ₂.natural f n hn M.ι).symm
    _ = σ₂.susp n hn (cohomologyMap p n x) := by rw [hpf]
    _ = cohomologyMap (suspMap p) (n + 1) (σ₂.susp n hn x) := hσ₂.natural p n hn x

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
