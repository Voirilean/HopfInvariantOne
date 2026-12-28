import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Mod 2 Steenrod Algebra and Milnor Dual Specifications

Strict formalization of the mod 2 Steenrod algebra `A` (Adem presentation) and
its dual polynomial Hopf algebra `A* = ℤ₂[ξ₁, ξ₂, ...]` as in
J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics, Vol. 72, No. 1 (1960), §2.4 (pp. 42–44, Theorem 2.4.1).
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Specs.SteenrodAlgebra

open scoped TensorProduct

/-- Defining relations of the mod 2 Steenrod algebra: `Sq⁰ = 1` and the Adem relations
`Sqᵃ Sqᵇ = ∑_{c=0}^{⌊a/2⌋} C(b - c - 1, a - 2c) Sq^{a+b-c} Sqᶜ` for `0 < a < 2b`. -/
inductive AdemRel : FreeAlgebra (ZMod 2) ℕ → FreeAlgebra (ZMod 2) ℕ → Prop
  | sq_zero : AdemRel (FreeAlgebra.ι (ZMod 2) 0) 1
  | adem (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
      AdemRel
        (FreeAlgebra.ι (ZMod 2) a * FreeAlgebra.ι (ZMod 2) b)
        (∑ c ∈ Finset.range (a / 2 + 1),
          ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
            (FreeAlgebra.ι (ZMod 2) (a + b - c) * FreeAlgebra.ι (ZMod 2) c)))

/-- The mod 2 Steenrod algebra `A`, defined as the quotient of the free `ℤ₂`-algebra on
generators `Sqᵏ` (`k : ℕ`) by `Sq⁰ = 1` and the Adem relations. -/
abbrev SteenrodAlgebra : Type := RingQuot AdemRel

/-- The `k`-th Steenrod square generator `Sqᵏ ∈ A`. -/
def sq (k : ℕ) : SteenrodAlgebra :=
  RingQuot.mkAlgHom (ZMod 2) AdemRel (FreeAlgebra.ι (ZMod 2) k)

/-- `Sq⁰ = 1` in `A`. -/
theorem sq_zero : sq 0 = 1 := by
  simpa [sq] using RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.sq_zero

/-- The Adem relations in `A` for `0 < a < 2b`. -/
theorem sq_adem {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) :
    sq a * sq b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (sq (a + b - c) * sq c)) := by
  have h := RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem a b ha hab)
  simpa [sq, map_mul, map_sum, map_smul] using h

/-- Augmentation homomorphism `ε : A → ℤ₂` sending `Sq⁰ ↦ 1` and `Sqᵏ ↦ 0` for `k ≥ 1`. -/
def steenrodAugmentation : SteenrodAlgebra →ₐ[ZMod 2] ZMod 2 :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) (fun k : ℕ => if k = 0 then (1 : ZMod 2) else 0), by
      intro x y hrel
      cases hrel with
      | sq_zero => simp
      | adem a b ha hab =>
        have ha0 : a ≠ 0 := Nat.ne_of_gt ha
        have hsum : ∀ c ∈ Finset.range (a / 2 + 1), a + b - c ≠ 0 := by
          intro c hc
          rw [Finset.mem_range] at hc
          omega
        simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply, if_neg ha0, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro c hc
        simp [hsum c hc]⟩

@[simp]
theorem steenrodAugmentation_sq (k : ℕ) :
    steenrodAugmentation (sq k) = if k = 0 then 1 else 0 := by
  simp [steenrodAugmentation, sq]

/-- Product `Sq^{i₁} ⋯ Sq^{iᵣ}` associated to a list of indices `I = [i₁, ..., iᵣ]`. -/
def sqMonomial (I : List ℕ) : SteenrodAlgebra :=
  (I.map sq).prod

/-- Serre–Cartan admissibility predicate for a sequence `I = [i₁, ..., iᵣ]`:
every entry is strictly positive and `i_k ≥ 2 i_{k+1}` for all adjacent pairs. -/
def IsAdmissible : List ℕ → Prop
  | [] => True
  | [a] => 0 < a
  | a :: b :: rest => a ≥ 2 * b ∧ IsAdmissible (b :: rest)

/-- Admissible sequences of total degree `n`. -/
abbrev AdmissibleSeq (n : ℕ) : Type :=
  { I : List ℕ // IsAdmissible I ∧ I.sum = n }

/-- The degree-`n` homogeneous piece `A_n ⊆ A`, spanned by monomials `Sq^I` with `∑ I = n`. -/
def steenrodDegreePiece (n : ℕ) : Submodule (ZMod 2) SteenrodAlgebra :=
  Submodule.span (ZMod 2) { x : SteenrodAlgebra | ∃ I : List ℕ, I.sum = n ∧ x = sqMonomial I }

/-- The decomposable subspace of `A_n`, spanned by products `y * Sqᵇ` with `0 < a, b` and
`a + b = n`, `y ∈ A_a` (Adams 1960, §1.2, p. 21). -/
def steenrodDecomposable (n : ℕ) : Submodule (ZMod 2) SteenrodAlgebra :=
  Submodule.span (ZMod 2)
    { x : SteenrodAlgebra |
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ ∃ y ∈ steenrodDegreePiece a, x = y * sq b }

theorem sq_mem_degreePiece (n : ℕ) : sq n ∈ steenrodDegreePiece n :=
  Submodule.subset_span ⟨[n], by simp, by simp [sqMonomial]⟩

theorem sqMonomial_mem_degreePiece (I : List ℕ) : sqMonomial I ∈ steenrodDegreePiece I.sum :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

/-! ### Milnor Dual Polynomial Hopf Algebra `A* = ℤ₂[ξ₁, ξ₂, ...]` (Adams 1960, §2.4) -/

/-- The Milnor dual algebra `A* = ℤ₂[ξ₁, ξ₂, ...]` (Adams 1960, Theorem 2.4.1(i)). -/
abbrev MilnorDual : Type := MvPolynomial ℕ+ (ZMod 2)

/-- Generators `ξ_i ∈ A*` for `i : ℕ`, with convention `ξ₀ = 1` (Adams 1960, Theorem 2.4.1(ii)). -/
noncomputable def xi (i : ℕ) : MilnorDual :=
  if h : i = 0 then 1 else MvPolynomial.X ⟨i, Nat.pos_of_ne_zero h⟩

@[simp]
theorem xi_zero : xi 0 = 1 := rfl

theorem xi_pos {i : ℕ} (hi : 0 < i) : xi i = MvPolynomial.X ⟨i, hi⟩ := by
  simp [xi, Nat.ne_of_gt hi]

/-- Grading of the Milnor generator `ξ_i`: `deg(ξ_i) = 2^i - 1` (Adams 1960, Theorem 2.4.1(i)). -/
def milnorVarDeg (i : ℕ+) : ℕ := 2 ^ (i : ℕ) - 1

/-- The degree-`n` homogeneous piece `(A*)_n ⊆ A*`. -/
noncomputable def milnorDegreePiece (n : ℕ) : Submodule (ZMod 2) MilnorDual :=
  MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) milnorVarDeg n

/-- The counit (augmentation) `ε : A* → ℤ₂` sending every `ξ_i` (`i ≥ 1`) to `0`. -/
noncomputable def milnorCounit : MilnorDual →ₐ[ZMod 2] ZMod 2 :=
  MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2))

@[simp]
theorem milnorCounit_xi_pos (k : ℕ+) : milnorCounit (MvPolynomial.X k) = 0 := by
  simp [milnorCounit]

/-- The augmentation ideal `Ā* = ker(ε : A* → ℤ₂)` used in the cobar construction `F(A*)`. -/
noncomputable def milnorAugIdeal : Submodule (ZMod 2) MilnorDual :=
  LinearMap.ker milnorCounit.toLinearMap

/-- The Milnor diagonal / coproduct `φ* : A* → A* ⊗ A*` given on generators by
`φ*(ξ_k) = ∑_{i+j=k} ξ_j^{2^i} ⊗ ξ_i` with `ξ₀ = 1` (Adams 1960, Theorem 2.4.1(ii), p. 43). -/
noncomputable def milnorComul :
    MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) MilnorDual MilnorDual :=
  MvPolynomial.aeval (fun k : ℕ+ =>
    ∑ i ∈ Finset.range ((k : ℕ) + 1),
      ((xi ((k : ℕ) - i)) ^ (2 ^ i)) ⊗ₜ[ZMod 2] (xi i))

/-- The Hopf subalgebra `A_n* = ℤ₂[ξ₁, ..., ξ_n] ⊆ A*` (dual to the quotient `Q_n` in
Adams 1960, §2.4, p. 43). -/
noncomputable def milnorSubalg (n : ℕ) : Subalgebra (ZMod 2) MilnorDual :=
  Algebra.adjoin (ZMod 2) { p : MilnorDual | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ p = xi i }

/-- Induced tensor evaluation `(p₁ ⊗ p₂) ↦ P(p₁, a) · P(p₂, b)` for a bilinear pairing
`P : A* →ₗ A →ₗ ℤ₂`, matching Adams 1960, §2.2 (p. 33) and §2.4 (p. 43). -/
noncomputable def evalTensorPairing
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun p₁ p₂ => P p₁ a * P p₂ b)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

/-! ### Positive and Negative Witnesses (Non-vacuity & Non-degeneracy) -/

/-- Positive witness: `A` is nontrivial (`1 ≠ 0`). -/
theorem steenrod_one_ne_zero : (1 : SteenrodAlgebra) ≠ 0 := by
  intro h
  have h1 : steenrodAugmentation 1 = steenrodAugmentation 0 := congrArg steenrodAugmentation h
  simp at h1

/-- Non-trivial Adem relation witness: `Sq¹ Sq¹ = 0`. -/
theorem sq_one_mul_sq_one : sq 1 * sq 1 = 0 := by
  have h := sq_adem (a := 1) (b := 1) (by omega) (by omega)
  simpa using h

/-- Non-trivial Adem relation witness: `Sq² Sq² = Sq³ Sq¹`. -/
theorem sq_two_mul_sq_two : sq 2 * sq 2 = sq 3 * sq 1 := by
  have h := sq_adem (a := 2) (b := 2) (by omega) (by omega)
  simpa [Finset.sum_range_succ] using h

/-- Positive witness for `IsAdmissible`. -/
theorem isAdmissible_pos_witness : IsAdmissible [4, 2, 1] := by
  simp [IsAdmissible]

/-- Negative witness for `IsAdmissible`. -/
theorem isAdmissible_neg_witness : ¬ IsAdmissible [1, 1] := by
  simp [IsAdmissible]

/-- Positive witness for `milnorAugIdeal`: `ξ₁ ∈ Ā*`. -/
theorem xi_one_mem_augIdeal : xi 1 ∈ milnorAugIdeal := by
  change milnorCounit (xi 1) = 0
  rw [xi_pos (by omega)]
  simp

/-- Negative witness for `milnorAugIdeal`: `1 ∉ Ā*`. -/
theorem one_not_mem_augIdeal : (1 : MilnorDual) ∉ milnorAugIdeal := by
  change milnorCounit 1 ≠ 0
  simp

/-- Direct formula witness: `ξ₁` is primitive under `milnorComul`. -/
theorem milnorComul_xi_one :
    milnorComul (xi 1) = xi 1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] xi 1 := by
  have h1 : xi 1 = MvPolynomial.X (1 : ℕ+) := xi_pos Nat.one_pos
  rw [h1]
  simp only [milnorComul, MvPolynomial.aeval_X, PNat.val_ofNat, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  simp [xi_zero, h1]

end HopfInvariantOne.Specs.SteenrodAlgebra
