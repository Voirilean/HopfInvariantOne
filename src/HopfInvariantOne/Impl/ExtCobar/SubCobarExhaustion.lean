import HopfInvariantOne.Specs.SubCobarAdams

/-!
# Cobar Exhaustion `A* = ⋃_{n ≥ 1} A_n*` for 2-Cochains (Adams 1960, §2.5, p. 49)

Proves that every 2-cochain `u : CobarTerm 2` in `F²(A*)` lies in the sub-cobar module
`subCobar2 n` associated to `A_n* = ℤ₂[ξ₁, ..., ξ_n]` for some `n ≥ 1`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

/-- Monotonicity of the Milnor subalgebras `A_m* ⊆ A_n*` for `m ≤ n`. -/
private theorem milnorSubalg_mono {m n : ℕ} (h : m ≤ n) :
    milnorSubalg m ≤ milnorSubalg n := by
  apply Algebra.adjoin_mono
  rintro p ⟨i, hi1, him, rfl⟩
  exact ⟨i, hi1, le_trans him h, rfl⟩

/-- Monotonicity of the 2-cochain sub-cobar modules `F²(A_m*) ⊆ F²(A_n*)` for `m ≤ n`. -/
private theorem subCobar2_mono {m n : ℕ} (h : m ≤ n) :
    subCobar2 m ≤ subCobar2 n := by
  apply Submodule.span_mono
  rintro x ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, milnorSubalg_mono h ha, milnorSubalg_mono h hb, rfl⟩

/-- Every polynomial `p ∈ A* = ℤ₂[ξ₁, ξ₂, ...]` lies in `A_n* = ℤ₂[ξ₁, ..., ξ_n]` for some `n`. -/
private theorem exists_milnorSubalg (p : MilnorDual) :
    ∃ n : ℕ, p ∈ milnorSubalg n := by
  induction p using MvPolynomial.induction_on with
  | h_C r =>
      exact ⟨0, Subalgebra.algebraMap_mem _ r⟩
  | h_add p q hp hq =>
      rcases hp with ⟨n₁, hn₁⟩
      rcases hq with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, Subalgebra.add_mem _ ?_ ?_⟩
      · exact milnorSubalg_mono (le_max_left n₁ n₂) hn₁
      · exact milnorSubalg_mono (le_max_right n₁ n₂) hn₂
  | h_X p k hp =>
      rcases hp with ⟨n, hn⟩
      refine ⟨max n (k : ℕ), Subalgebra.mul_mem _ ?_ ?_⟩
      · exact milnorSubalg_mono (le_max_left n (k : ℕ)) hn
      · have hk : MvPolynomial.X k = xi (k : ℕ) := (xi_pos k.pos).symm
        rw [hk]
        exact Algebra.subset_adjoin ⟨(k : ℕ), k.pos, le_max_right n (k : ℕ), rfl⟩

/-- Every 2-cochain `u : CobarTerm 2` lies in `subCobar2 n` for some `n ≥ 1`
(Adams 1960, §2.5, p. 49). -/
theorem theorem_exhaustion :
    ∀ u : CobarTerm 2, ∃ n : ℕ, 1 ≤ n ∧ u ∈ subCobar2 n := by
  intro u
  induction u using TensorProduct.induction_on with
  | zero =>
      exact ⟨1, le_rfl, Submodule.zero_mem _⟩
  | tmul x b =>
      induction x using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.zero_tmul]
          exact ⟨1, le_rfl, Submodule.zero_mem _⟩
      | tmul r a =>
          rcases exists_milnorSubalg a.1 with ⟨n₁, hn₁⟩
          rcases exists_milnorSubalg b.1 with ⟨n₂, hn₂⟩
          let n : ℕ := max 1 (max n₁ n₂)
          have h1 : 1 ≤ n := le_max_left 1 (max n₁ n₂)
          have ha : a.1 ∈ milnorSubalg n :=
            milnorSubalg_mono (le_trans (le_max_left n₁ n₂) (le_max_right 1 (max n₁ n₂))) hn₁
          have hb : b.1 ∈ milnorSubalg n :=
            milnorSubalg_mono (le_trans (le_max_right n₁ n₂) (le_max_right 1 (max n₁ n₂))) hn₂
          have hgen : (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) ∈ subCobar2 n :=
            Submodule.subset_span ⟨a, b, ha, hb, rfl⟩
          have hsmul : (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
              r • (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) := by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hsmul]
          exact ⟨n, h1, Submodule.smul_mem _ r hgen⟩
      | add x₁ x₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨n₁, h1, hu₁⟩
          rcases ih₂ with ⟨n₂, _, hu₂⟩
          rw [TensorProduct.add_tmul]
          refine ⟨max n₁ n₂, le_trans h1 (le_max_left n₁ n₂), Submodule.add_mem _ ?_ ?_⟩
          · exact subCobar2_mono (le_max_left n₁ n₂) hu₁
          · exact subCobar2_mono (le_max_right n₁ n₂) hu₂
  | add u₁ u₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, h1, hu₁⟩
      rcases ih₂ with ⟨n₂, _, hu₂⟩
      refine ⟨max n₁ n₂, le_trans h1 (le_max_left n₁ n₂), Submodule.add_mem _ ?_ ?_⟩
      · exact subCobar2_mono (le_max_left n₁ n₂) hu₁
      · exact subCobar2_mono (le_max_right n₁ n₂) hu₂

end HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion
