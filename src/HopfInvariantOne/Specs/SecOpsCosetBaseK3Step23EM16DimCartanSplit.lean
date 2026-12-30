import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM_CARTAN`

Defines `ContractibleSerreSS B F`, a first-quadrant multiplicative mod 2 cohomology spectral
sequence with `E_2^{p,q} ≅ H^p(B; ℤ₂) ⊗ H^q(F; ℤ₂)` converging to `ℤ₂` (as for a fibration
`F → E → B` with contractible total space `E`), and splits the inductive Borel–Serre step
`IsCartanPolyRing n → IsCartanPolyRing (n + 1)` into two independent obligations:
1. `EMPathLoopSerreSS`: existence of `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)` for `n ≥ 1`.
2. `BorelTransgressionPolyStep`: purely algebraic Borel transgression theorem (Borel 1953, Thm. 13.1).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit

open scoped TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit

/-- A first-quadrant multiplicative mod 2 cohomology spectral sequence `(E_r, d_r)` (`r ≥ 2`)
with `E_2^{p,q} ≅ H^p(B; ℤ₂) ⊗ H^q(F; ℤ₂)` as bigraded algebras and `E_∞^{p,q} = 0` for
`(p, q) ≠ (0, 0)` (modelling the Serre spectral sequence of a contractible fibration `F → E → B`). -/
structure ContractibleSerreSS (B F : Type) [TopologicalSpace B] [TopologicalSpace F] : Type 1 where
  /-- The `r`-th page algebra (`r ≥ 2`), commutative over `ℤ₂`. -/
  E : ℕ → Type
  ring : ∀ r : ℕ, CommRing (E r)
  alg : ∀ r : ℕ, letI := ring r; Algebra (ZMod 2) (E r)
  /-- Bidegree `(p, q)` homogeneous piece of page `E_r`. -/
  piece : ∀ r : ℕ, ℕ → ℕ → letI := ring r; letI := alg r; Submodule (ZMod 2) (E r)
  /-- Direct-sum decomposition of `E_r` into its bidegree pieces. -/
  decomp : ∀ r : ℕ,
    letI := ring r
    letI := alg r
    DirectSum.Decomposition (fun pq : ℕ × ℕ => piece r pq.1 pq.2)
  /-- `1 ∈ E_r^{0,0}`. -/
  one_mem : ∀ r : ℕ, letI := ring r; letI := alg r; (1 : E r) ∈ piece r 0 0
  /-- Bigraded multiplication `E_r^{p₁,q₁} · E_r^{p₂,q₂} ⊆ E_r^{p₁+p₂, q₁+q₂}`. -/
  mul_mem : ∀ (r p₁ q₁ p₂ q₂ : ℕ), letI := ring r; letI := alg r;
    ∀ {x y : E r}, x ∈ piece r p₁ q₁ → y ∈ piece r p₂ q₂ →
      x * y ∈ piece r (p₁ + p₂) (q₁ + q₂)
  /-- Differential `d_r : E_r →ₗ[ℤ₂] E_r` of bidegree `(r, 1 - r)`. -/
  d : ∀ r : ℕ, letI := ring r; letI := alg r; E r →ₗ[ZMod 2] E r
  d_sq : ∀ (r : ℕ), letI := ring r; letI := alg r; ∀ x : E r, d r (d r x) = 0
  d_leibniz : ∀ (r : ℕ), letI := ring r; letI := alg r; ∀ x y : E r,
    d r (x * y) = d r x * y + x * d r y
  d_mem : ∀ (r p q : ℕ), letI := ring r; letI := alg r; ∀ {x : E r}, x ∈ piece r p q →
    if r ≤ q + 1 then d r x ∈ piece r (p + r) (q + 1 - r) else d r x = 0
  /-- Homology projection `ker(d_r) → E_{r+1}` realizing `E_{r+1} ≅ H(E_r, d_r)` as bigraded algebras. -/
  next : ∀ r : ℕ, letI := ring r; letI := alg r; { x : E r // d r x = 0 } → E (r + 1)
  next_add : ∀ (r : ℕ), letI := ring r; letI := alg r; letI := ring (r + 1);
    ∀ (x y : { z : E r // d r z = 0 }),
      next r ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩ = next r x + next r y
  next_one : ∀ r : ℕ, letI := ring r; letI := alg r; letI := ring (r + 1);
    ∃ h1 : d r 1 = 0, next r ⟨1, h1⟩ = 1
  next_mul : ∀ (r : ℕ), letI := ring r; letI := alg r; letI := ring (r + 1);
    ∀ (x y : { z : E r // d r z = 0 }),
      ∃ hm : d r (x.1 * y.1) = 0, next r ⟨x.1 * y.1, hm⟩ = next r x * next r y
  next_mem : ∀ (r p q : ℕ), letI := ring r; letI := alg r; letI := ring (r + 1); letI := alg (r + 1);
    ∀ (x : { z : E r // d r z = 0 }), x.1 ∈ piece r p q → next r x ∈ piece (r + 1) p q
  next_surj : ∀ (r p q : ℕ), letI := ring r; letI := alg r; letI := ring (r + 1); letI := alg (r + 1);
    ∀ (y : E (r + 1)), y ∈ piece (r + 1) p q →
      ∃ x : { z : E r // d r z = 0 }, x.1 ∈ piece r p q ∧ next r x = y
  next_ker : ∀ (r : ℕ), letI := ring r; letI := alg r; letI := ring (r + 1);
    ∀ (x : { z : E r // d r z = 0 }),
      next r x = 0 ↔ ∃ z : E r, d r z = x.1
  /-- Base edge algebra map `H^p(B; ℤ₂) → E_2^{p, 0}`. -/
  edgeBase : ∀ p : ℕ, letI := ring 2; letI := alg 2; SingCohomology B p →ₗ[ZMod 2] E 2
  edgeBase_mem : ∀ (p : ℕ) (b : SingCohomology B p), edgeBase p b ∈ piece 2 p 0
  edgeBase_one : letI := ring 2; edgeBase 0 (cohomologyOne B) = 1
  edgeBase_mul : ∀ (p₁ p₂ : ℕ), letI := ring 2;
    ∀ (b₁ : SingCohomology B p₁) (b₂ : SingCohomology B p₂),
      edgeBase (p₁ + p₂) (cupProduct p₁ p₂ b₁ b₂) = edgeBase p₁ b₁ * edgeBase p₂ b₂
  /-- Fiber edge algebra map `H^q(F; ℤ₂) → E_2^{0, q}`. -/
  edgeFiber : ∀ q : ℕ, letI := ring 2; letI := alg 2; SingCohomology F q →ₗ[ZMod 2] E 2
  edgeFiber_mem : ∀ (q : ℕ) (f : SingCohomology F q), edgeFiber q f ∈ piece 2 0 q
  edgeFiber_one : letI := ring 2; edgeFiber 0 (cohomologyOne F) = 1
  edgeFiber_mul : ∀ (q₁ q₂ : ℕ), letI := ring 2;
    ∀ (f₁ : SingCohomology F q₁) (f₂ : SingCohomology F q₂),
      edgeFiber (q₁ + q₂) (cupProduct q₁ q₂ f₁ f₂) = edgeFiber q₁ f₁ * edgeFiber q₂ f₂
  /-- `E_2^{p,q} ≅ H^p(B; ℤ₂) ⊗ H^q(F; ℤ₂)` via `(b, f) ↦ edgeBase p b * edgeFiber q f`. -/
  e2_tensor_bijective : ∀ (p q : ℕ),
    letI := ring 2
    letI := alg 2
    Function.Bijective
      (TensorProduct.lift
        (LinearMap.mk₂ (ZMod 2)
          (fun (b : SingCohomology B p) (f : SingCohomology F q) =>
            (⟨edgeBase p b * edgeFiber q f, by
              simpa only [add_zero, zero_add] using
                mul_mem 2 p 0 0 q (edgeBase_mem p b) (edgeFiber_mem q f)⟩ : piece 2 p q))
          (fun b₁ b₂ f => by ext; simp [map_add, add_mul])
          (fun r b f => by ext; simp [map_smul, smul_mul_assoc])
          (fun b f₁ f₂ => by ext; simp [map_add, mul_add])
          (fun r b f => by ext; simp [map_smul, mul_smul_comm])))
  /-- Convergence to `ℤ₂`: in the stable page `r = max p q + 2`, `E_r^{p,q} = 0` for `(p, q) ≠ (0, 0)`. -/
  abutment_vanish : ∀ (p q : ℕ), (p, q) ≠ (0, 0) →
    letI := ring (max p q + 2)
    letI := alg (max p q + 2)
    ∀ x : E (max p q + 2), x ∈ piece (max p q + 2) p q → x = 0

/-- Child 1 (`M10M_STEP23_EM16_CARTAN_SSS`):
Serre spectral sequence of the contractible path-loop fibration of `K(ℤ₂, n + 1)` (`n ≥ 1`). -/
def EMPathLoopSerreSS : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nonempty (ContractibleSerreSS (emSpace (n + 1)) (emSpace n))

/-- Child 2 (`M10M_STEP23_EM16_CARTAN_BOREL`):
Borel transgression theorem (Borel 1953, Theorem 13.1): if `H*(emSpace n; ℤ₂)` is a Cartan
polynomial algebra, then so is `H*(emSpace (n + 1); ℤ₂)`. -/
def BorelTransgressionPolyStep : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Nonempty (ContractibleSerreSS (emSpace (n + 1)) (emSpace n)) →
    IsCartanPolyRing n → IsCartanPolyRing (n + 1)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
