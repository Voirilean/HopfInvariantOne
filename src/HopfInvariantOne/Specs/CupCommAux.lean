import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# Vertex-reversal operators for mod 2 cup-product commutativity

Shared cochain operators used to split card `M3E`. The constructions follow
A. Hatcher, *Algebraic Topology*, §3.2, Theorem 3.11 (vertex reversal `ρ` and
the dual of the prism homotopy), specialised to coefficients in `ℤ/2` so that
all orientation signs are `1`. Adams 1960, §1.1 cites Steenrod [31] for the
graded commutativity of `H^*(X; ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.CupCommAux

open HopfInvariantOne.Specs.SingularCohomology
open CategoryTheory

/-- The underlying function of vertex reversal on the standard `n`-simplex. -/
noncomputable def reverseFun (n : ℕ) (t : StdSimplex n) : StdSimplex n :=
  ⟨fun i => t.1 i.rev, by
    change ∑ i : Fin (n + 1), t.1 i.rev = 1
    have hsum :
        ∑ i : Fin (n + 1), t.1 i.rev = ∑ i : Fin (n + 1), t.1 i :=
      Fintype.sum_equiv (Fin.revPerm) (fun i => t.1 i.rev) (fun i => t.1 i)
        (fun i => by simp [Fin.revPerm_apply])
    exact hsum.trans t.2⟩

lemma continuous_reverseFun (n : ℕ) : Continuous (reverseFun n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply i.rev).comp continuous_subtype_val

/-- Vertex reversal `Δⁿ → Δⁿ`, `vᵢ ↦ vₙ₋ᵢ` (Hatcher §3.2, Theorem 3.11). -/
noncomputable def reverseMap (n : ℕ) : C(StdSimplex n, StdSimplex n) :=
  ⟨reverseFun n, continuous_reverseFun n⟩

/-- Dual cochain operator `ρⁿ : Cⁿ(X; ℤ₂) → Cⁿ(X; ℤ₂)`, `(ρⁿ φ)(σ) = φ(σ ∘ reverse)`. -/
noncomputable def reverseCochain {X : Type} [TopologicalSpace X] (n : ℕ) :
    SingCochain X n →ₗ[ZMod 2] SingCochain X n where
  toFun φ σ := φ (σ.comp (reverseMap n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ρ` is a cochain map: it commutes with the mod 2 coboundary. -/
structure ReverseChainMapBundle : Prop where
  comm_coboundary :
    ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (φ : SingCochain X n),
      coboundary X n (reverseCochain n φ) =
        reverseCochain (n + 1) (coboundary X n φ)

/-- `ρ` is cochain-homotopic to the identity (Hatcher prism operator, mod 2). -/
structure ReverseHomotopyBundle : Prop where
  homotopy :
    ∀ {X : Type} [TopologicalSpace X],
      ∃ H : ∀ n : ℕ, SingCochain X (n + 1) →ₗ[ZMod 2] SingCochain X n,
        ∀ (n : ℕ) (φ : SingCochain X (n + 1)),
          reverseCochain (n + 1) φ + φ =
            coboundary X n (H n φ) + H (n + 1) (coboundary X (n + 1) φ)

/-- Cup product intertwines with vertex reversal over `ℤ₂`. -/
structure CupReverseBundle : Prop where
  cup_reverse :
    ∀ {X : Type} [TopologicalSpace X] (p q : ℕ)
      (φ : SingCochain X p) (ψ : SingCochain X q),
      reverseCochain (p + q) (cupCochain p q φ ψ) =
        cochainCast (Nat.add_comm q p)
          (cupCochain q p (reverseCochain q ψ) (reverseCochain p φ))

end HopfInvariantOne.Specs.CupCommAux
