import HopfInvariantOne.Specs.CobarComplex

/-!
# Pure `ξ₁`-subspaces of the cobar complex `F(A*)`

Auxiliary definitions used to decompose the spanning computation
`H²(A) = span{ h_j h_i }` of Adams (1960), Theorem 2.5.1(2), p. 45.

`xi1Pow m` is the element `ξ₁^{m+1} ∈ Ā*`; `pureXi1Cochain` is the subspace of
`F¹(A*)` spanned by the pure powers `[ξ₁^n]`, and `pureXi1Pair` is the subspace of
`F²(A*)` spanned by the pure tensors `[ξ₁^a | ξ₁^b]`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Specs.CobarPart2

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex

/-- `ξ₁^{m+1} ∈ Ā*` for `m : ℕ`. -/
noncomputable def xi1Pow (m : ℕ) : milnorAugIdeal :=
  ⟨xi 1 ^ (m + 1), by
    change milnorCounit (xi 1 ^ (m + 1)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (Nat.succ_ne_zero m)⟩

/-- The subspace of `F¹(A*)` spanned by the pure `ξ₁`-powers `[ξ₁^n]`. -/
noncomputable def pureXi1Cochain : Submodule (ZMod 2) (CobarTerm 1) :=
  Submodule.span (ZMod 2)
    (Set.range (fun m : ℕ => ((1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Pow m : CobarTerm 1)))

/-- The subspace of `F²(A*)` spanned by the pure tensors `[ξ₁^a | ξ₁^b]`. -/
noncomputable def pureXi1Pair : Submodule (ZMod 2) (CobarTerm 2) :=
  Submodule.span (ZMod 2)
    (Set.range (fun p : ℕ × ℕ =>
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Pow p.1 : CobarTerm 1) ⊗ₜ[ZMod 2]
        (xi1Pow p.2 : milnorAugIdeal))))

/-- `pureXi1Pair` contains the zero element (non-vacuity witness). -/
theorem zero_mem_pureXi1Pair : (0 : CobarTerm 2) ∈ pureXi1Pair :=
  Submodule.zero_mem _

end HopfInvariantOne.Specs.CobarPart2
