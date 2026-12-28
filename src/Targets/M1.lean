import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.SteenrodAlgebra

theorem verify_m1_directSum_decomposition :
    Nonempty (DirectSum.Decomposition steenrodDegreePiece) :=
  HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_directSum_decomposition

theorem verify_m1_admissible_basis (n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n)) ∧
    Submodule.span (ZMod 2)
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) = ⊤ :=
  ⟨HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_linearIndependent n,
   HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_span n⟩

theorem verify_m1_milnor_theorem_2_4_1 :
    ∃ P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2,
      (∀ m n : ℕ, m ≠ n → ∀ p ∈ milnorDegreePiece m, ∀ a ∈ steenrodDegreePiece n, P p a = 0) ∧
      (∀ n : ℕ, Function.Bijective (fun (p : milnorDegreePiece n) =>
        (P p.1).comp (steenrodDegreePiece n).subtype)) ∧
      (∀ (p : MilnorDual) (a b : SteenrodAlgebra),
        P p (a * b) = evalTensorPairing P a b (milnorComul p)) ∧
      (∀ (p q : MilnorDual) (k : ℕ),
        P (p * q) (sq k) = ∑ i ∈ Finset.range (k + 1), P p (sq i) * P q (sq (k - i))) ∧
      (∀ (m : ℕ+ →₀ ℕ) (k : ℕ),
        P (MvPolynomial.monomial m 1) (sq k) =
          if m = Finsupp.single (1 : ℕ+) k then 1 else 0) :=
  HopfInvariantOne.Impl.SteenrodMilnor.Main.milnor_duality_theorem_2_4_1

theorem verify_m1_sq_decomposable_of_not_pow_two (n : ℕ) (hn : 1 ≤ n)
    (hpow : ∀ r : ℕ, n ≠ 2 ^ r) :
    sq n ∈ steenrodDecomposable n :=
  HopfInvariantOne.Impl.SteenrodMilnor.Main.sq_mem_decomposable_of_not_pow_two n hn hpow
