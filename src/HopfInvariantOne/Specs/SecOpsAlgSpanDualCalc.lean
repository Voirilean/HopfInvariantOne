import HopfInvariantOne.Specs.SecOpsAlgSpanPart2Dual

/-!
# Calculus bundle and case statements for the dual exactness card `M10L_SECOPS_ALG_SPAN_P2D`

Shared contracts for the split of `M10L_SECOPS_ALG_SPAN_P2D` (J. F. Adams, *On the
non-existence of elements of Hopf invariant one*, Annals of Math. (2) **72** (1960),
§4.2 pp. 87–89, Lemma 2.2.1, dual form).

* `DualCalc`: the divided-power calculus of the contractions `∂^k = dualContraction k`
  on the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]` (Leibniz rule, values on generators, grading,
  the `ξ₁^{2^r}`-homotopy identities and the Frobenius compatibility).
* `DualSpanningExactnessOfSquare` / `DualSpanningExactnessOfNonSquare`: the two
  complementary cases of `DualSpanningExactness`, split according to whether the
  cycle `q` is a square in `A*`.
-/

namespace HopfInvariantOne.Specs.SecOpsAlgSpan

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Calculus of the dual contractions `∂^k = dualContraction k` on the Milnor dual `A*`. -/
structure DualCalc : Prop where
  /-- `∂^0` is the identity (counit property of the Milnor coproduct). -/
  zero_apply : ∀ p : MilnorDual, dualContraction 0 p = p
  /-- Divided-power Leibniz rule: `∂^k(p * q) = ∑_{i + j = k} ∂^i p * ∂^j q`. -/
  mul_apply : ∀ (k : ℕ) (p q : MilnorDual),
      dualContraction k (p * q) =
        ∑ i ∈ Finset.range (k + 1), dualContraction i p * dualContraction (k - i) q
  /-- Values on the Milnor generators: `∂^k(ξ_j)` is `ξ_j` for `k = 0`, `ξ_{j-1}^2`
  for `k = 1` and `0` otherwise (with the convention `ξ₀ = 1`). -/
  xi_apply : ∀ (j k : ℕ), 1 ≤ j →
      dualContraction k (xi j) =
        if k = 0 then xi j else if k = 1 then (xi (j - 1)) ^ 2 else 0
  /-- Grading: `∂^k` lowers the internal degree by `k`. -/
  graded : ∀ (k n : ℕ) (p : MilnorDual), k ≤ n → p ∈ milnorDegreePiece n →
      dualContraction k p ∈ milnorDegreePiece (n - k)
  /-- The `ξ₁^{2^r}`-homotopy identity: `∂^{2^r}(ξ₁^{2^r} * f) = f + ξ₁^{2^r} * ∂^{2^r} f`. -/
  xiOne_pow_mul : ∀ (r : ℕ) (f : MilnorDual),
      dualContraction (2 ^ r) ((xi 1) ^ (2 ^ r) * f) =
        f + (xi 1) ^ (2 ^ r) * dualContraction (2 ^ r) f
  /-- For `r < s` the operator `∂^{2^r}` commutes with multiplication by `ξ₁^{2^s}`. -/
  xiOne_pow_mul_of_lt : ∀ (r s : ℕ) (f : MilnorDual), r < s →
      dualContraction (2 ^ r) ((xi 1) ^ (2 ^ s) * f) =
        (xi 1) ^ (2 ^ s) * dualContraction (2 ^ r) f
  /-- Frobenius compatibility below the diagonal: `∂^{2^r}` kills `2^k`-th powers for `r < k`. -/
  frob_of_lt : ∀ (k r : ℕ) (f : MilnorDual), r < k →
      dualContraction (2 ^ r) (f ^ (2 ^ k)) = 0
  /-- Frobenius compatibility above the diagonal: `∂^{2^r}(f^{2^k}) = (∂^{2^{r-k}} f)^{2^k}`
  for `k ≤ r`. -/
  frob_of_le : ∀ (k r : ℕ) (f : MilnorDual), k ≤ r →
      dualContraction (2 ^ r) (f ^ (2 ^ k)) = (dualContraction (2 ^ (r - k)) f) ^ (2 ^ k)

/-- The dual exactness statement `DualSpanningExactness` restricted to cycles `q` that
are squares in `A*` (i.e. `q = r ^ 2` for some `r`). This is the case handled by the
Frobenius filtration of `A*`. -/
def DualSpanningExactnessOfSquare : Prop :=
  ∀ (J d : ℕ), 1 ≤ J → ∀ q : MilnorDual, (∃ r : MilnorDual, q = r ^ 2) →
    q ∈ milnorDegreePiece d →
    (∀ r : ℕ, r + 2 ≤ J → dualPartial r q = 0) →
    dualPartial J q = 0 →
      ∃ p : MilnorDual,
        p ∈ milnorDegreePiece (d + 2 ^ J) ∧
        (∀ r : ℕ, r + 1 ≤ J → dualPartial r p = 0) ∧
        dualPartial J p = q

/-- The dual exactness statement `DualSpanningExactness` restricted to cycles `q` that
are **not** squares in `A*`. -/
def DualSpanningExactnessOfNonSquare : Prop :=
  ∀ (J d : ℕ), 1 ≤ J → ∀ q : MilnorDual, (¬ ∃ r : MilnorDual, q = r ^ 2) →
    q ∈ milnorDegreePiece d →
    (∀ r : ℕ, r + 2 ≤ J → dualPartial r q = 0) →
    dualPartial J q = 0 →
      ∃ p : MilnorDual,
        p ∈ milnorDegreePiece (d + 2 ^ J) ∧
        (∀ r : ℕ, r + 1 ≤ J → dualPartial r p = 0) ∧
        dualPartial J p = q

end HopfInvariantOne.Specs.SecOpsAlgSpan
