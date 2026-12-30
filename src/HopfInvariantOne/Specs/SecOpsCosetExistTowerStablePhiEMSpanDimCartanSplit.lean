import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN`

Decomposes `EMSimpCartanDimBound` into the two inductive halves of the Cartan–Serre
polynomial cohomology theorem for `K(ℤ₂, n) = emSpace n`:
1. `EMSpace1CartanPoly`: base case `n = 1`, `H*(K(ℤ₂, 1); ℤ₂) ≅ ℤ₂[ι₁]`.
2. `EMSpaceCartanPolyStep`: Borel transgression step `n → n + 1`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

/-- Index type of Cartan polynomial generators for `H*(K(ℤ₂, n); ℤ₂)`. -/
abbrev CartanGen (n : ℕ) : Type :=
  Σ d : ℕ, Fin (cartanGenCount n d)

/-- Lexicographic order on `CartanGen n` used to evaluate monomials deterministically. -/
def cartanGenLE {n : ℕ} (a b : CartanGen n) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

instance instDecidableRelCartanGenLE {n : ℕ} : DecidableRel (cartanGenLE (n := n)) :=
  fun a b => by unfold cartanGenLE; infer_instance

instance instIsTransCartanGenLE {n : ℕ} : IsTrans (CartanGen n) (cartanGenLE (n := n)) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

instance instIsAntisymmCartanGenLE {n : ℕ} : IsAntisymm (CartanGen n) (cartanGenLE (n := n)) where
  antisymm a b hab hba := by
    rcases a with ⟨da, ia⟩
    rcases b with ⟨db, ib⟩
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · dsimp at h1 h3; omega
    · dsimp at h1 h3; omega
    · dsimp at h1 h3; omega
    · dsimp at h1 h2 h4
      subst h1
      have hi : ia = ib := Fin.ext (le_antisymm h2 h4)
      subst hi; rfl

instance instIsTotalCartanGenLE {n : ℕ} : IsTotal (CartanGen n) (cartanGenLE (n := n)) where
  total a b := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.2.1 b.2.1 with hle | hle
      · exact Or.inl (Or.inr ⟨h, hle⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
    · exact Or.inr (Or.inl h)

private theorem list_sum_map_sort {α : Type*} (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [IsAntisymm α r] [IsTotal α r]
    (s : Finset α) (f : α → ℕ) :
    ((s.sort r).map f).sum = ∑ x ∈ s, f x := by
  have h : ((s.sort r : List α) : Multiset α) = s.val := Finset.sort_eq r s
  calc ((s.sort r).map f).sum
      = (((s.sort r).map f : List ℕ) : Multiset ℕ).sum := (Multiset.sum_coe _).symm
    _ = (((s.sort r : List α) : Multiset α).map f).sum := by rw [Multiset.map_coe]
    _ = (s.val.map f).sum := by rw [h]
    _ = ∑ x ∈ s, f x := rfl

/-- The `e`-fold cup power `x^e ∈ H^{e * d}(X; ℤ₂)` of a cohomology class `x ∈ H^d(X; ℤ₂)`. -/
noncomputable def cupPow {X : Type} [TopologicalSpace X] {d : ℕ}
    (x : SingCohomology X d) : ∀ e : ℕ, SingCohomology X (e * d)
  | 0 => cohomologyCast (Nat.zero_mul d).symm (cohomologyOne X)
  | e + 1 => cohomologyCast (Nat.succ_mul e d).symm (cupProduct (e * d) d (cupPow x e) x)

/-- Ordered cup product of a list of homogeneous cohomology classes. -/
noncomputable def cupProdList {X : Type} [TopologicalSpace X] :
    (l : List (Σ d : ℕ, SingCohomology X d)) → SingCohomology X (l.map Sigma.fst).sum
  | [] => cohomologyOne X
  | ⟨d, x⟩ :: xs => cupProduct d (xs.map Sigma.fst).sum x (cupProdList xs)

/-- Evaluate a Cartan monomial `m : CartanMonomial n k` at a family of generators `g`. -/
noncomputable def evalCartanMonomial {n k : ℕ}
    (g : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d)
    (m : CartanMonomial n k) : SingCohomology (emSpace n) k :=
  let l := (m.1.support.sort (cartanGenLE (n := n))).map
    (fun x => (⟨m.1 x * x.1, cupPow (g x.1 x.2) (m.1 x)⟩ : Σ d : ℕ, SingCohomology (emSpace n) d))
  have hdeg : (l.map Sigma.fst).sum = k := by
    dsimp [l]
    rw [List.map_map]
    simpa [Function.comp, Finsupp.sum] using
      (list_sum_map_sort (cartanGenLE (n := n)) m.1.support (fun x => m.1 x * x.1)).trans m.2
  cohomologyCast hdeg (cupProdList l)

/-- Linear evaluation of formal `ℤ₂`-linear combinations of Cartan monomials in degree `k`. -/
noncomputable def evalCartanPoly {n : ℕ}
    (g : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d)
    (k : ℕ) :
    (CartanMonomial n k →₀ ZMod 2) →ₗ[ZMod 2] SingCohomology (emSpace n) k where
  toFun c := c.sum (fun m a => a • evalCartanMonomial g m)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r c := by
    simp only [RingHom.id_apply]
    have hadd : ∀ u v : CartanMonomial n k →₀ ZMod 2,
        (u + v).sum (fun m a => a • evalCartanMonomial g m) =
        u.sum (fun m a => a • evalCartanMonomial g m) +
        v.sum (fun m a => a • evalCartanMonomial g m) :=
      fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsingle : ∀ (m : CartanMonomial n k) (a : ZMod 2),
        (Finsupp.single m a).sum (fun m a => a • evalCartanMonomial g m) =
        a • evalCartanMonomial g m :=
      fun _ _ => Finsupp.sum_single_index (zero_smul _ _)
    refine Finsupp.induction c (by simp) (fun m a c' _ _ ih => ?_)
    rw [smul_add, hadd, hadd, smul_add, ih, Finsupp.smul_single, hsingle, hsingle,
        smul_eq_mul, mul_smul]

/-- `H*(emSpace n; ℤ₂)` is a polynomial algebra on `cartanGenCount n d` generators in each degree `d`. -/
def IsCartanPolyRing (n : ℕ) : Prop :=
  ∃ g : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d,
    ∀ k : ℕ, Function.Bijective (evalCartanPoly g k)

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN_BASE`):
base case `n = 1`. -/
def EMSpace1CartanPoly : Prop :=
  IsCartanPolyRing 1

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN_STEP`):
Borel transgression inductive step `n → n + 1`. -/
def EMSpaceCartanPolyStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsCartanPolyRing n → IsCartanPolyRing (n + 1)

end HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
