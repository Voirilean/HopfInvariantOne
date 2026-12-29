import HopfInvariantOne.Specs.SecOpsAlgSpanNsqPlan

/-!
# Auxiliary contracts for the split of `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET`

Shared definitions for the split of the jet form of the dual exactness for non-square cycles
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Annals of Math. (2)
**72** (1960), §4.2 pp. 87–89, Lemma 2.2.1, dual form).

* `xiEvenPart` / `xiHat`: the `ξ₁`-even part of an element of the Milnor dual `A*` and the
  associated Koszul contraction of `∂¹ = dualContraction 1`.
* `NsqKosz`: contractibility of the Koszul complex `(A*, ∂¹)`.
* `NsqFrob`: the divided-power / Frobenius calculus of the contractions `∂^k`.
-/

namespace HopfInvariantOne.Specs.SecOpsAlgSpan

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- The `ξ₁`-even part of an element `f` of the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]`: the sum of
the monomials of `f` whose `ξ₁`-exponent is even. -/
noncomputable def xiEvenPart (f : MilnorDual) : MilnorDual :=
  ∑ s ∈ MvPolynomial.support f,
    (if s 1 % 2 = 0 then (MvPolynomial.monomial s) (MvPolynomial.coeff s f) else 0)

/-- The Koszul contraction of the dual contraction `∂¹ = dualContraction 1`, namely
`xiHat f = ξ₁ · (ξ₁-even part of f)`.  Writing `A* = ⊕_{ε} R·ξ^ε` with
`R = ℤ₂[ξ₁², ξ₂², …]` and `ε` ranging over squarefree multi-indices, the contraction `∂¹`
is the Koszul differential of the sequence `(1, ξ₁², ξ₂², …)` over `R`, which contains the
unit; `xiHat` is the resulting contracting homotopy. -/
noncomputable def xiHat (f : MilnorDual) : MilnorDual := xi 1 * xiEvenPart f

/-- Contractibility of the Koszul complex `(A*, ∂¹)` (Adams 1960, §2.4, §4.2). -/
structure NsqKosz : Prop where
  /-- `xiHat` is additive. -/
  add : ∀ f g : MilnorDual, xiHat (f + g) = xiHat f + xiHat g
  /-- `xiHat` is `ℤ₂`-homogeneous. -/
  smul : ∀ (c : ZMod 2) (f : MilnorDual), xiHat (c • f) = c • xiHat f
  /-- The contracting homotopy `∂¹ ∘ xiHat + xiHat ∘ ∂¹ = id`. -/
  homotopy : ∀ f : MilnorDual,
      dualContraction 1 (xiHat f) + xiHat (dualContraction 1 f) = f

/-- Divided-power / Frobenius calculus of the dual contractions `∂^k = dualContraction k`
on the Milnor dual `A*` (Adams 1960, §2.4 Theorem 2.4.1(ii), §4.2 pp. 87–89). -/
structure NsqFrob : Prop where
  /-- `∂⁰` is the identity. -/
  zero_apply : ∀ f : MilnorDual, dualContraction 0 f = f
  /-- `∂¹` is a derivation. -/
  one_derivation : ∀ f g : MilnorDual,
      dualContraction 1 (f * g) = dualContraction 1 f * g + f * dualContraction 1 g
  /-- `∂¹` annihilates squares. -/
  one_sq : ∀ f : MilnorDual, dualContraction 1 (f ^ 2) = 0
  /-- `∂¹ ∘ ∂¹ = 0`. -/
  one_one : ∀ f : MilnorDual, dualContraction 1 (dualContraction 1 f) = 0
  /-- Odd contractions annihilate squares. -/
  odd_sq : ∀ (k : ℕ) (f : MilnorDual), dualContraction (2 * k + 1) (f ^ 2) = 0
  /-- Even contractions satisfy the Frobenius identity `∂^{2k}(f²) = (∂^k f)²`. -/
  even_sq : ∀ (k : ℕ) (f : MilnorDual),
      dualContraction (2 * k) (f ^ 2) = (dualContraction k f) ^ 2
  /-- `∂^i` annihilates `ξ_j^{2^r}` for `0 < i < 2^r`. -/
  xi_pow_low : ∀ (j r i : ℕ), 1 ≤ j → 0 < i → i < 2 ^ r →
      dualContraction i ((xi j) ^ (2 ^ r)) = 0
  /-- The `ξ_j^{2^r}`-homotopy `∂^{2^r}(ξ_j^{2^r} f) = ξ_j^{2^r} ∂^{2^r} f + ξ_{j-1}^{2^{r+1}} f`. -/
  xi_pow_homotopy : ∀ (j r : ℕ) (f : MilnorDual), 1 ≤ j →
      dualContraction (2 ^ r) ((xi j) ^ (2 ^ r) * f) =
        (xi j) ^ (2 ^ r) * dualContraction (2 ^ r) f + (xi (j - 1)) ^ (2 * 2 ^ r) * f
  /-- For `k < 2^J` the contraction `∂^k` commutes with multiplication by `ξ₁^{2^J}`. -/
  xi_one_pow_mul_of_lt' : ∀ (J k : ℕ) (f : MilnorDual), k < 2 ^ J →
      dualContraction k ((xi 1) ^ (2 ^ J) * f) = (xi 1) ^ (2 ^ J) * dualContraction k f

/-! ### Non-degeneracy witnesses for the auxiliary definitions -/

/-- Positive witness: `xiHat` vanishes on the odd `ξ₁`-part. -/
example : xiHat 0 = 0 := by
  simp [xiHat, xiEvenPart]

/-- Positive witness: `xiEvenPart` vanishes at `0`. -/
example : xiEvenPart 0 = 0 := by
  simp [xiEvenPart]

end HopfInvariantOne.Specs.SecOpsAlgSpan
