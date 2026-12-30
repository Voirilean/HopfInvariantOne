import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit

/-!
# Uniqueness of the graded left Steenrod algebra action compatible with `S`

Proves `SteenrodActionUnique`: for any family `S : SteenrodSquareOperations`, any two graded
left actions `α₁, α₂ : SteenrodAction S` satisfying `SteenrodActionProps S` coincide.

Proof outline:
1. Additivity implies `α.act d 0 n x = 0`, hence `ZMod 2`-linearity in the algebra argument.
2. Induction on monomial lists `I : List ℕ` using `act_sq`, `sq_zero`, `act_mul`, and
   injectivity of `cohomologyCast` shows `α₁` and `α₂` agree on every `sqMonomial I`.
3. `Submodule.span_induction` extends agreement to all of `steenrodDegreePiece d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ActUnique.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit

private lemma act_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [zero_add] at h
  simpa using congrArg (· - α.act d 0 n x) h.symm

private lemma act_smul {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (c : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d (c • a) n x = c • α.act d a n x := by
  fin_cases c
  · simpa using act_zero hα d n x
  · simp

private lemma act_sqMonomial_eq {S : SteenrodSquareOperations} {α₁ α₂ : SteenrodAction S}
    (hα₁ : SteenrodActionProps S α₁) (hα₂ : SteenrodActionProps S α₂) :
    ∀ (I : List ℕ) {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      α₁.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ n x =
      α₂.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ n x
  | [], X, _, n, x => by
    have hsub :
        (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨sq 0, sq_mem_degreePiece 0⟩ := by
      ext
      simp [sqMonomial, sq_zero]
    simp only [List.sum_nil]
    rw [hsub, hα₁.act_sq, hα₂.act_sq]
  | k :: rest, X, _, n, x => by
    have hmem :
        (⟨sq k, sq_mem_degreePiece k⟩ : ↥(steenrodDegreePiece k)).1 *
          (⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ :
            ↥(steenrodDegreePiece rest.sum)).1 ∈ steenrodDegreePiece (k + rest.sum) := by
      simpa [sqMonomial] using sqMonomial_mem_degreePiece (k :: rest)
    have h1 := hα₁.act_mul k rest.sum ⟨sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x hmem
    have h2 := hα₂.act_mul k rest.sum ⟨sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x hmem
    have hrhs :
        α₁.act k ⟨sq k, sq_mem_degreePiece k⟩ (n + rest.sum)
          (α₁.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x) =
        α₂.act k ⟨sq k, sq_mem_degreePiece k⟩ (n + rest.sum)
          (α₂.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x) := by
      rw [act_sqMonomial_eq hα₁ hα₂ rest n x, hα₁.act_sq, hα₂.act_sq]
    have hcast := (h1.trans hrhs).trans h2.symm
    have hinj :=
      (cohomologyCast (by omega : n + (k + rest.sum) = (n + rest.sum) + k)).injective hcast
    simpa [sqMonomial, List.sum_cons] using hinj

private lemma act_eq_on_degreePiece {S : SteenrodSquareOperations} {α₁ α₂ : SteenrodAction S}
    (hα₁ : SteenrodActionProps S α₁) (hα₂ : SteenrodActionProps S α₂)
    (d : ℕ) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d) :
    ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      α₁.act d ⟨a, ha⟩ n x = α₂.act d ⟨a, ha⟩ n x := by
  refine Submodule.span_induction (p := fun a ha =>
    ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      α₁.act d ⟨a, ha⟩ n x = α₂.act d ⟨a, ha⟩ n x) ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, rfl, rfl⟩ X _ n y
    exact act_sqMonomial_eq hα₁ hα₂ I n y
  · intro X _ n y
    exact (act_zero hα₁ d n y).trans (act_zero hα₂ d n y).symm
  · intro x y hx hy ihx ihy X _ n z
    have h1 := hα₁.act_add d ⟨x, hx⟩ ⟨y, hy⟩ n z
    have h2 := hα₂.act_add d ⟨x, hx⟩ ⟨y, hy⟩ n z
    change α₁.act d (⟨x, hx⟩ + ⟨y, hy⟩) n z = α₂.act d (⟨x, hx⟩ + ⟨y, hy⟩) n z
    rw [h1, h2, ihx n z, ihy n z]
  · intro c x hx ihx X _ n z
    have h1 := act_smul hα₁ d c ⟨x, hx⟩ n z
    have h2 := act_smul hα₂ d c ⟨x, hx⟩ n z
    change α₁.act d (c • ⟨x, hx⟩) n z = α₂.act d (c • ⟨x, hx⟩) n z
    rw [h1, h2, ihx n z]

theorem steenrodActionUnique : SteenrodActionUnique := by
  intro S α₁ α₂ hα₁ hα₂
  cases α₁
  cases α₂
  congr 1
  funext d a X _ n
  ext x
  exact act_eq_on_degreePiece hα₁ hα₂ d a.1 a.2 n x

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ActUnique.Basic
