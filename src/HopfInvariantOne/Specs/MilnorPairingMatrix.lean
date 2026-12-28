import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Data.Finsupp.Basic
import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts

/-!
# Shared contracts for Milnor's triangular pairing (card `M1D`)

Combinatorial maps and proposition bundles for the perfectness of the Milnor
pairing, aligned with J. Milnor, *The Steenrod algebra and its dual*,
Ann. of Math. (2) **67** (1958), Lemma 8 and Appendix 1 (the case `p = 2`),
as quoted in J. F. Adams, Ann. of Math. (2) **72** (1960), Theorem 2.4.1.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Specs.MilnorPairingMatrix

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- Weighted degree `∑ r_i (2^i - 1)` of a Milnor exponent function. -/
def milnorExponentDeg (r : ℕ+ →₀ ℕ) : ℕ :=
  r.sum fun i k => k * milnorVarDeg i

/-- The monic Milnor monomial `ξ^r ∈ A*`. -/
noncomputable def milnorMonomial (r : ℕ+ →₀ ℕ) : MilnorDual :=
  MvPolynomial.monomial r 1

/-- Largest index `i` with `r_i ≠ 0`, or `0` if `r = 0`. -/
def milnorMaxIndex (r : ℕ+ →₀ ℕ) : ℕ :=
  r.support.sup fun i : ℕ+ => (i : ℕ)

/-- The admissible entry `I_k(R) = ∑_{j ≥ 0} 2^j r_{k+j}` at `p = 2`
(Milnor 1958, Lemma 8 / Appendix 1). The value at `k = 0` is unused. -/
def milnorAdmissibleEntry (r : ℕ+ →₀ ℕ) (k : ℕ) : ℕ :=
  r.sum fun i e => if k ≤ (i : ℕ) then e * 2 ^ ((i : ℕ) - k) else 0

/-- The admissible sequence `I(R) = (I_1(R), …, I_m(R))` attached to `R`,
where `m` is the largest index occurring in `R`. The zero sequence is sent
to the empty list. -/
def milnorAdmissibleSeq (r : ℕ+ →₀ ℕ) : List ℕ :=
  (List.range (milnorMaxIndex r)).map fun k => milnorAdmissibleEntry r (k + 1)

/-- Right-padding of a finite sequence by zeros. -/
def padRightZeros (I : List ℕ) (len : ℕ) : List ℕ :=
  I ++ List.replicate (len - I.length) 0

/-- Lexicographic order from the right on finite sequences, after padding by
zeros (Milnor 1958, Lemma 8: `(1,2,0,…) < (0,0,1,…)`). -/
def lexLtFromRight (I J : List ℕ) : Prop :=
  let len := max I.length J.length
  let I' := padRightZeros I len
  let J' := padRightZeros J len
  ∃ k : ℕ, k < len ∧
    (∀ t : ℕ, k < t → t < len → I'[t]! = J'[t]!) ∧
    I'[k]! < J'[k]!

/-- Finite-type and monomial-basis facts for the degree pieces of `A` and `A*`
(Adams 1960, §2.4; Milnor 1958, Theorem 2 at `p = 2`). -/
structure MilnorDegreeFinite : Prop where
  /-- Each `A_n` is finite-dimensional over `ℤ₂`. -/
  steenrodFinite : ∀ n : ℕ, Module.Finite (ZMod 2) (steenrodDegreePiece n)
  /-- Each `A*_n` is finite-dimensional over `ℤ₂`. -/
  milnorFinite : ∀ n : ℕ, Module.Finite (ZMod 2) (milnorDegreePiece n)
  /-- A Milnor monomial lies in the weighted piece of its degree. -/
  monomial_mem : ∀ r : ℕ+ →₀ ℕ, milnorMonomial r ∈ milnorDegreePiece (milnorExponentDeg r)
  /-- Degree-`n` Milnor monomials span `A*_n`. -/
  monomial_span : ∀ n : ℕ,
      Submodule.span (ZMod 2)
        { p : MilnorDual | ∃ r : ℕ+ →₀ ℕ, milnorExponentDeg r = n ∧ p = milnorMonomial r } =
      milnorDegreePiece n
  /-- Degree-`n` Milnor monomials are linearly independent. -/
  monomial_indep : ∀ n : ℕ,
      LinearIndependent (ZMod 2)
        (fun r : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } => milnorMonomial r.1)

/-- The `p = 2` correspondence `R ↦ I(R)` between Milnor exponents and
admissible sequences (Milnor 1958, Lemma 8). -/
structure MilnorAdmissibleCorrespondence : Prop where
  /-- `I(R)` is admissible. -/
  admissible : ∀ r : ℕ+ →₀ ℕ, IsAdmissible (milnorAdmissibleSeq r)
  /-- `I(R)` has total degree equal to the weighted degree of `R`. -/
  sum_deg : ∀ r : ℕ+ →₀ ℕ, (milnorAdmissibleSeq r).sum = milnorExponentDeg r
  /-- Distinct exponent functions give distinct admissible sequences. -/
  injective : Function.Injective milnorAdmissibleSeq
  /-- Every admissible sequence of degree `n` arises as `I(R)` for a unique
  exponent function of weighted degree `n`. -/
  hits_admissible : ∀ n : ℕ, ∀ I : AdmissibleSeq n,
      ∃ r : ℕ+ →₀ ℕ, milnorExponentDeg r = n ∧ milnorAdmissibleSeq r = I.1

/-- Milnor's triangular pairing in each degree (Milnor 1958, Lemma 8 at `p = 2`).
Rows are dual monomials `ξ^R`, columns are admissible monomials `Sq^{I(S)}`. -/
structure MilnorPairingTriangular
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) : Prop where
  /-- Diagonal pairings equal `1`. -/
  diag : ∀ r : ℕ+ →₀ ℕ,
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq r)) = 1
  /-- Pairings vanish strictly below the diagonal in the right-lex order. -/
  below : ∀ r s : ℕ+ →₀ ℕ,
      milnorExponentDeg r = milnorExponentDeg s →
      lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r) →
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq s)) = 0

end HopfInvariantOne.Specs.MilnorPairingMatrix
