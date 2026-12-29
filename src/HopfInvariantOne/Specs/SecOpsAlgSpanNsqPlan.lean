import HopfInvariantOne.Specs.SecOpsAlgSpanDualCalc

/-!
# Monomial calculus and jet form of the dual exactness for non-square cycles

Shared contracts for the split of `M10L_SECOPS_ALG_SPAN_P2D_NSQ` (J. F. Adams,
*On the non-existence of elements of Hopf invariant one*, Annals of Math. (2) **72**
(1960), §4.2 pp. 87–89, Lemma 2.2.1, dual form).

* `MonoCalc`: the explicit monomial calculus of the contractions `∂^k = dualContraction k`
  on the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]`, i.e. the value of `∂^k` on a power of a single
  Milnor generator.
* `JetExactnessOfNonSquare`: the *jet* form of `DualSpanningExactnessOfNonSquare`, in which
  the lift `P` is required to be annihilated by **every** contraction `∂^k` with
  `1 ≤ k < 2^J` (and not only by the powers `∂^{2^r}` with `r ≤ J-1`).
-/

namespace HopfInvariantOne.Specs.SecOpsAlgSpan

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Monomial calculus of the dual contractions `∂^k` on `A* = ℤ₂[ξ₁, ξ₂, …]`: the value of
`∂^k` on a power of a single Milnor generator is
`∂^k(ξ_j^m) = C(m,k) · ξ_j^{m-k} · ξ_{j-1}^{2k}` (with the convention `ξ₀ = 1`). -/
structure MonoCalc : Prop where
  /-- `∂^k(ξ_j^m) = C(m,k) · ξ_j^{m-k} · ξ_{j-1}^{2k}` for `j ≥ 1`. -/
  xi_pow_apply : ∀ (j m k : ℕ), 1 ≤ j →
      dualContraction k ((xi j) ^ m) =
        (Nat.choose m k : ZMod 2) • ((xi j) ^ (m - k) * (xi (j - 1)) ^ (2 * k))

/-- The *jet* form of `DualSpanningExactnessOfNonSquare`: every cycle `q ∈ A*_d` which is
not a square in `A*`, is annihilated by `∂_r` for `r + 2 ≤ J` and satisfies `∂_J q = 0`,
admits a lift `P ∈ A*_{d + 2^J}` with `∂_J P = q` which is annihilated by **every**
contraction `∂^k` with `1 ≤ k < 2^J`.  Since `2^r < 2^J` for `r ≤ J - 1`, this is a
strengthening of `DualSpanningExactnessOfNonSquare`. -/
def JetExactnessOfNonSquare : Prop :=
  ∀ (J d : ℕ), 1 ≤ J → ∀ q : MilnorDual, (¬ ∃ r : MilnorDual, q = r ^ 2) →
    q ∈ milnorDegreePiece d →
    (∀ r : ℕ, r + 2 ≤ J → dualPartial r q = 0) →
    dualPartial J q = 0 →
      ∃ P : MilnorDual,
        P ∈ milnorDegreePiece (d + 2 ^ J) ∧
        (∀ k : ℕ, 1 ≤ k → k < 2 ^ J → dualContraction k P = 0) ∧
        dualPartial J P = q

end HopfInvariantOne.Specs.SecOpsAlgSpan
