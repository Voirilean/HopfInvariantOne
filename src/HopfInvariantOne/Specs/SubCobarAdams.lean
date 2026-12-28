import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex

/-!
# Sub-Hopf Algebra Cobar Filtration and Adams §2.5 Inductive Invariant

Defines the sub-cobar submodules `subCobar1 n`, `subCobar2 n`, `subCobar3 n`
associated to `A_n* = ℤ₂[ξ₁, ..., ξ_n]` (`milnorSubalg n`, dual to `Q_n` in
Adams 1960, §2.4, p. 43), the explicit Adams §2.5 cocycles `g_{n,i}` and `f_{n,i}`
(Adams 1960, pp. 45–46), and the inductive invariant `AdamsQnInvariant n`
packaging Lemmas 2.5.3 and 2.5.6 (pp. 46–49).
-/

namespace HopfInvariantOne.Specs.SubCobarAdams

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

/-- The element `ξ_{m+1}^{2^i} ∈ Ā*` for `m, i : ℕ`. For `m = 0`, this is `xiOnePowTwo i`. -/
noncomputable def xiSuccPowTwo (m i : ℕ) : milnorAugIdeal :=
  ⟨xi (m + 1) ^ (2 ^ i), by
    change milnorCounit (xi (m + 1) ^ (2 ^ i)) = 0
    rw [map_pow, xi_pos (Nat.succ_pos m), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero i (by decide))⟩

/-- Multiplication on the augmentation ideal `milnorAugIdeal`. -/
noncomputable def augMul :
    milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a :=
    { toFun := fun b => ⟨a.1 * b.1, by
        change milnorCounit (a.1 * b.1) = 0
        have ha : milnorCounit a.1 = 0 := a.2
        rw [map_mul, ha, zero_mul]⟩
      map_add' := fun b₁ b₂ => by apply Subtype.ext; exact mul_add a.1 b₁.1 b₂.1
      map_smul' := fun r b => by apply Subtype.ext; exact mul_smul_comm r a.1 b.1 }
  map_add' := fun a₁ a₂ => by
    apply LinearMap.ext; intro b; apply Subtype.ext; exact add_mul a₁.1 a₂.1 b.1
  map_smul' := fun r a => by
    apply LinearMap.ext; intro b; apply Subtype.ext; exact smul_mul_assoc r a.1 b.1

/-- Linear action of `c : milnorAugIdeal` on `CobarTerm 2` via the `∪₁` product:
`[a | b] ↦ [a·c | b] + [a | b·c]` (Adams 1960, §2.2 & §2.5, p. 45). -/
noncomputable def cobarCup1Right (c : milnorAugIdeal) :
    CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map
      (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augMul.flip c))
      (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) +
    TensorProduct.map
      (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1)
      (augMul.flip c)

/-- The `∪₁` product `F²(A*) × F¹(A*) → F²(A*)` given on pure tensors by
`[a | b] ∪₁ [c] = [a·c | b] + [a | b·c]` (Adams 1960, §2.2 & §2.5, p. 45). -/
noncomputable def cobarCup1_21 (x : CobarTerm 2) (y : CobarTerm 1) : CobarTerm 2 :=
  cobarCup1Right (TensorProduct.lid (ZMod 2) milnorAugIdeal y) x

/-- Sub-cobar 1-cochains `F¹(A_n*) ⊆ F¹(A*)` with entries in `A_n* = ℤ₂[ξ₁, ..., ξ_n]`. -/
noncomputable def subCobar1 (n : ℕ) : Submodule (ZMod 2) (CobarTerm 1) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 1 | ∃ a : milnorAugIdeal, a.1 ∈ milnorSubalg n ∧
        x = ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) }

/-- Sub-cobar 2-cochains `F²(A_n*) ⊆ F²(A*)` with entries in `A_n* = ℤ₂[ξ₁, ..., ξ_n]`. -/
noncomputable def subCobar2 (n : ℕ) : Submodule (ZMod 2) (CobarTerm 2) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 2 | ∃ a b : milnorAugIdeal,
        a.1 ∈ milnorSubalg n ∧ b.1 ∈ milnorSubalg n ∧
        x = (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) }

/-- Sub-cobar 3-cochains `F³(A_n*) ⊆ F³(A*)` with entries in `A_n* = ℤ₂[ξ₁, ..., ξ_n]`. -/
noncomputable def subCobar3 (n : ℕ) : Submodule (ZMod 2) (CobarTerm 3) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 3 | ∃ a b c : milnorAugIdeal,
        a.1 ∈ milnorSubalg n ∧ b.1 ∈ milnorSubalg n ∧ c.1 ∈ milnorSubalg n ∧
        x = ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) }

/-- The 2-cocycle `[ξ₁^{2^j} | ξ₁^{2^i}] ∈ F²(A*)` representing `h_j h_i`. -/
noncomputable def hPairCocycle (i j : ℕ) : CobarTerm 2 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2)

/-- The 3-cocycle `[ξ₁^{2^k} | ξ₁^{2^j} | ξ₁^{2^i}] ∈ F³(A*)` representing `h_k h_j h_i`. -/
noncomputable def hTripleCocycle (i j k : ℕ) : CobarTerm 3 :=
  ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2]
    xiOnePowTwo i : CobarTerm 3)

/-- `hTripleCocycle i j k` is a 3-cocycle (`δ³ = 0`). -/
theorem hTripleCocycle_isCocycle (i j k : ℕ) :
    cobarDiff 3 (hTripleCocycle i j k) = 0 := by
  have h1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1) = 0 := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo k)) : CobarTerm 2) = 0
    rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
      TensorProduct.zero_tmul, add_zero]
  have h2 : cobarDiff 2 (hPairCocycle j k) = 0 := by
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1)) ⊗ₜ[ZMod 2]
        xiOnePowTwo j : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k) ⊗ₜ[ZMod 2]
          milnorBarComul (xiOnePowTwo j)) : CobarTerm 3) = 0
    rw [h1, milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      LinearEquiv.map_zero, add_zero]
  change ((cobarDiff 2 (hPairCocycle j k)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 4) +
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 2) milnorAugIdeal milnorAugIdeal).symm
      ((hPairCocycle j k) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 4) = 0
  rw [h2, milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    LinearEquiv.map_zero, add_zero]

/-- Adams (1960), §2.5 (p. 45): the transgressive 2-cocycle `g_{n,i} = δ[ξ_{n+1}^{2^i}] ∈ F²(A_n*)`. -/
noncomputable def gCocycle (n i : ℕ) : CobarTerm 2 :=
  cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 1)

/-- Adams (1960), §2.5 (p. 45): the 2-cochain `x · x + δx ∪₁ x` for `x = [ξ_{n+1}^{2^i}]`. -/
noncomputable def fWitness (n i : ℕ) : CobarTerm 2 :=
  ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 2)) +
    cobarCup1_21 (gCocycle n i) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 1)

/-- Adams (1960), §2.5 (p. 45): the transgressive 3-cocycle `f_{n,i} = δ(x · x + δx ∪₁ x) ∈ F³(A_n*)`. -/
noncomputable def fCocycle (n i : ℕ) : CobarTerm 3 :=
  cobarDiff 2 (fWitness n i)

/-- The 3-cocycle `g_{n,j} · h_i ∈ F³(A_n*)`. -/
noncomputable def gHCocycle (n j i : ℕ) : CobarTerm 3 :=
  cobarMul 2 1 (gCocycle n j) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)

/-- Index type for the basis of `H²(Q_n)` in Adams (1960), Lemmas 2.5.3(iii) & 2.5.6(ii). -/
inductive AdamsH2Idx : Type
  | g (i : ℕ)
  | hh (i j : ℕ) (hle : i ≤ j) (hne : j ≠ i + 1)

/-- Representative 2-cocycle in `F²(A_n*)` for each `AdamsH2Idx`. -/
noncomputable def adamsH2Cocycle (n : ℕ) : AdamsH2Idx → CobarTerm 2
  | .g i => gCocycle n i
  | .hh i j _ _ => hPairCocycle i j

/-- Index type for the linearly independent family in `H³(Q_n)` from Adams (1960),
Lemma 2.5.6(i) (p. 48): `{f_{n,i}}`, `{g_{n,j} h_i | j ≠ i + 1}`, and surviving triple
products `{h_k h_j h_i | (i,j,k) ∈ TripleIdx}`. -/
inductive AdamsH3Idx : Type
  | f (i : ℕ)
  | gh (j i : ℕ) (hne : j ≠ i + 1)
  | triple (t : TripleIdx)

/-- Representative 3-cocycle in `F³(A_n*)` for each `AdamsH3Idx`. -/
noncomputable def adamsH3Cocycle (n : ℕ) : AdamsH3Idx → CobarTerm 3
  | .f i => fCocycle n i
  | .gh j i _ => gHCocycle n j i
  | .triple t => hTripleCocycle t.1.1 t.1.2.1 t.1.2.2

/-- Inductive invariant for `Q_n` (dual to `A_n* = ℤ₂[ξ₁, ..., ξ_n]`), packaging
Adams (1960), Lemmas 2.5.3(iii)–(iv) and 2.5.6(i)–(ii) (pp. 46–49) for all `n ≥ 1`. -/
structure AdamsQnInvariant (n : ℕ) : Prop where
  h1_span :
    ∀ z ∈ subCobar1 n, cobarDiff 1 z = 0 →
      ∃ s : Finset ℕ, z = ∑ i ∈ s, ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)
  h2_span :
    ∀ z ∈ subCobar2 n, cobarDiff 2 z = 0 →
      ∃ s : Finset AdamsH2Idx, ∃ u ∈ subCobar1 n,
        z = (∑ x ∈ s, adamsH2Cocycle n x) + cobarDiff 1 u
  h2_indep :
    ∀ s : Finset AdamsH2Idx, s.Nonempty →
      (∑ x ∈ s, adamsH2Cocycle n x) ∉ (cobarDiff 1) '' (subCobar1 n : Set (CobarTerm 1))
  h3_indep :
    ∀ s : Finset AdamsH3Idx, s.Nonempty →
      (∑ x ∈ s, adamsH3Cocycle n x) ∉ (cobarDiff 2) '' (subCobar2 n : Set (CobarTerm 2))

/-- Positive witness: `AdamsH3Idx` is nonempty. -/
theorem adamsH3Idx_nonempty : Nonempty AdamsH3Idx :=
  ⟨.f 0⟩

/-- Positive witness: `xiSuccPowTwo 0 i = xiOnePowTwo i`. -/
theorem xiSuccPowTwo_zero (i : ℕ) : xiSuccPowTwo 0 i = xiOnePowTwo i := rfl

end HopfInvariantOne.Specs.SubCobarAdams
