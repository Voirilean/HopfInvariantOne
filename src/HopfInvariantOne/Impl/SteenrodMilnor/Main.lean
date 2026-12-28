import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorPairing
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleBasis
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduction of card `M1` to its flat children `M1A`–`M1F`

Assembly of the five obligations of `src/Targets/M1.lean` from the contracts of the flat
child cards of milestone `M1` (J. F. Adams, *On the non-existence of elements of Hopf
invariant one*, Ann. of Math. (2) **72** (1960), 20–104, §1.2 and §2.4):

* `M1A` → `SteenrodGrading` (grading of `A`, `A = ⊕_n A_n`, `A_m · A_n ⊆ A_{m+n}`);
* `M1B` → the admissible monomials of degree `n` span `A_n` (Serre–Cartan);
* `M1C` → a Milnor pairing `P` with `MilnorPairingProps P` (Theorem 2.4.1(ii)–(iii));
* `M1D` → the Milnor pairing is perfect in each degree (Theorem 2.4.1);
* `M1E` → the admissible monomials of degree `n` are linearly independent (Serre–Cartan);
* `M1F` → `Sqⁿ` is decomposable for `n` not a power of `2` (§1.2, pp. 21–22).
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.Main

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- Card `M1A`: `A` is a connected graded algebra. -/
theorem grading : SteenrodGrading :=
  HopfInvariantOne.Impl.SteenrodMilnor.Grading.steenrodGrading

/-- Card `M1C`: a Milnor pairing satisfying `MilnorPairingProps`
(Adams 1960, Theorem 2.4.1(ii)–(iii)). -/
theorem pairing_exists :
    ∃ P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2, MilnorPairingProps P :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorPairing.exists_milnor_pairing grading

/-- Card `M1D`: the Milnor pairing is perfect in each degree. -/
theorem pairing_bijective (n : ℕ) :
    Function.Bijective (fun (p : milnorDegreePiece n) =>
      ((Classical.choose pairing_exists) p.1).comp (steenrodDegreePiece n).subtype) :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate.milnor_pairing_bijective
    (Classical.choose pairing_exists) (Classical.choose_spec pairing_exists) n

/-- Obligation 1 of `M1`: `A = ⊕_n A_n`. -/
theorem steenrod_directSum_decomposition :
    Nonempty (DirectSum.Decomposition steenrodDegreePiece) :=
  grading.directSum

/-- Obligation 3 of `M1`: the admissible monomials of degree `n` span `A_n`. -/
theorem steenrod_admissible_span (n : ℕ) :
    Submodule.span (ZMod 2)
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) = ⊤ :=
  HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan.steenrod_admissible_span n

/-- Obligation 2 of `M1`: the admissible monomials of degree `n` are linearly independent. -/
theorem steenrod_admissible_linearIndependent (n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n)) :=
  HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleBasis.steenrod_admissible_linearIndependent
    (Classical.choose pairing_exists) (Classical.choose_spec pairing_exists)
    pairing_bijective steenrod_admissible_span n

/-- Obligation 4 of `M1`: Milnor's duality theorem (Adams 1960, Theorem 2.4.1). -/
theorem milnor_duality_theorem_2_4_1 :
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
  ⟨Classical.choose pairing_exists, (Classical.choose_spec pairing_exists).graded,
    pairing_bijective, (Classical.choose_spec pairing_exists).coprod,
    (Classical.choose_spec pairing_exists).sq_prod,
    (Classical.choose_spec pairing_exists).monomial_sq⟩

/-- Obligation 5 of `M1`: `Sqⁿ` is decomposable for `n` not a power of `2`. -/
theorem sq_mem_decomposable_of_not_pow_two (n : ℕ) (hn : 1 ≤ n)
    (hpow : ∀ r : ℕ, n ≠ 2 ^ r) :
    sq n ∈ steenrodDecomposable n :=
  HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable.sq_mem_decomposable_of_not_pow_two n hn hpow

end HopfInvariantOne.Impl.SteenrodMilnor.Main
