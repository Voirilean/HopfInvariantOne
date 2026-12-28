import HopfInvariantOne.Specs.M2D1Aux
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Finite-Dimensional Duality for `M2D1B` (Adams 1960, Theorem 2.5.1(2))

Bridges polynomial non-membership `PolyNonMem i j` to the existence of an arithmetic
weight function `HasGoodF i j` via a separating `ℤ₂`-linear functional on the quotient
`(Fin (n + 1) → ZMod 2) ⧸ polySpan n`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2NonvanishDual

open HopfInvariantOne.Specs.M2D1Aux
open scoped BigOperators

/-- Any nonzero element of `ZMod 2` equals `1`. -/
private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- Coefficientwise expansion of `cobarVec n b` in the standard basis `e n`,
when `a + 3 * b = n`. -/
private lemma cobarVec_eq_sum {n a b : ℕ} (hab : a + 3 * b = n) :
    cobarVec n b =
      ∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ZMod 2) • e n (2 * b + r) := by
  funext k
  simp only [cobarVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  have hna : n - 3 * b = a := by omega
  rw [hna]
  by_cases hle : 2 * b ≤ (k : ℕ)
  · rw [if_pos hle]
    by_cases hlt : (k : ℕ) - 2 * b < a + 1
    · rw [Finset.sum_eq_single ((k : ℕ) - 2 * b)]
      · have hadd : (k : ℕ) = 2 * b + ((k : ℕ) - 2 * b) := by omega
        rw [if_pos hadd, mul_one]
      · intro r _ hne
        have hne' : (k : ℕ) ≠ 2 * b + r := by omega
        simp [hne']
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hlt)).elim
    · have hchoose : Nat.choose a ((k : ℕ) - 2 * b) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hchoose, Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro r hr
      have hr' : r < a + 1 := Finset.mem_range.mp hr
      have hne : (k : ℕ) ≠ 2 * b + r := by omega
      simp [hne]
  · rw [if_neg hle]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hne : (k : ℕ) ≠ 2 * b + r := by omega
    simp [hne]

/-- Finite-dimensional duality: polynomial non-membership `PolyNonMem i j` implies
the existence of a good arithmetic weight function `HasGoodF i j`. -/
theorem goodF_of_poly_nonmem (i j : ℕ) (h : PolyNonMem i j) : HasGoodF i j := by
  classical
  let n : ℕ := 2 ^ j + 2 ^ i
  let V := Fin (n + 1) → ZMod 2
  let W : Submodule (ZMod 2) V := polySpan n
  let v : V := e n (2 ^ j)
  have hv : v ∉ W := h
  have hqv : W.mkQ v ≠ 0 := by
    intro hzero
    exact hv ((Submodule.Quotient.mk_eq_zero W).mp hzero)
  let B := Basis.ofVectorSpace (ZMod 2) (V ⧸ W)
  have hrepr : B.repr (W.mkQ v) ≠ 0 := by
    intro hzero
    exact hqv (B.repr.injective (hzero.trans (map_zero B.repr).symm))
  have hex : ∃ idx, B.repr (W.mkQ v) idx ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hrepr
    ext idx
    exact hall idx
  rcases hex with ⟨idx, hidx⟩
  let L : V →ₗ[ZMod 2] ZMod 2 := (B.coord idx).comp W.mkQ
  have hL_W : ∀ w ∈ W, L w = 0 := by
    intro w hw
    change B.coord idx (W.mkQ w) = 0
    have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [h0, map_zero]
  have hL_v : L v = 1 := zmod2_eq_one_of_ne_zero hidx
  refine ⟨⟨fun k => L (e n k), ?_, ?_, hL_v, ?_⟩⟩
  · exact hL_W (e n 0) (Submodule.subset_span (Or.inl (by simp)))
  · exact hL_W (e n n) (Submodule.subset_span (Or.inl (by simp)))
  · intro a b hab
    have h3b : 3 * b ≤ n := by omega
    have hmem : cobarVec n b ∈ W :=
      Submodule.subset_span (Or.inr ⟨b, h3b, rfl⟩)
    have h0 : L (cobarVec n b) = 0 := hL_W _ hmem
    rw [cobarVec_eq_sum hab, map_sum] at h0
    simpa [map_smul, smul_eq_mul] using h0

end HopfInvariantOne.Impl.ExtCobar.Part2NonvanishDual
