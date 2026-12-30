import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit

/-!
# Split contracts for `M10M_STEP23_EM16_CARTAN_BOREL`

Separates `BorelTransgressionPolyStep` into:
1. `BorelTransgressionSimpleSys` (`M10M_STEP23_EM16_BOREL_ALG`): the purely algebraic Borel
   transgression theorem (Borel 1953, Theorem 13.1) for a simple system of transgressive
   generators in a `ContractibleSerreSS B F` with `HasTrivialH0 B`.
2. `EMPathLoopSimpleTransgressive` (`M10M_STEP23_EM16_BOREL_TRANSG`): existence of a
   `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)` in which `H*(emSpace n; ℤ₂)` has a
   simple system of transgressive generators with degree counts `d ↦ cartanGenCount (n + 1) (d + 1)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit

/-- Index type of graded generators with count `c d` in degree `d`. -/
abbrev GenIdx (c : ℕ → ℕ) : Type :=
  Σ d : ℕ, Fin (c d)

/-- Lexicographic order on `GenIdx c`. -/
def genIdxLE {c : ℕ → ℕ} (a b : GenIdx c) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

instance instDecidableRelGenIdxLE {c : ℕ → ℕ} : DecidableRel (genIdxLE (c := c)) :=
  fun a b => by unfold genIdxLE; infer_instance

instance instIsTransGenIdxLE {c : ℕ → ℕ} : IsTrans (GenIdx c) (genIdxLE (c := c)) where
  trans a b c' hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

instance instIsAntisymmGenIdxLE {c : ℕ → ℕ} : IsAntisymm (GenIdx c) (genIdxLE (c := c)) where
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

instance instIsTotalGenIdxLE {c : ℕ → ℕ} : IsTotal (GenIdx c) (genIdxLE (c := c)) where
  total a b := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.2.1 b.2.1 with hle | hle
      · exact Or.inl (Or.inr ⟨h, hle⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
    · exact Or.inr (Or.inl h)

private theorem list_sum_map_sort' {α : Type*} (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [IsAntisymm α r] [IsTotal α r]
    (s : Finset α) (f : α → ℕ) :
    ((s.sort r).map f).sum = ∑ x ∈ s, f x := by
  have h : ((s.sort r : List α) : Multiset α) = s.val := Finset.sort_eq r s
  calc ((s.sort r).map f).sum
      = (((s.sort r).map f : List ℕ) : Multiset ℕ).sum := (Multiset.sum_coe _).symm
    _ = (((s.sort r : List α) : Multiset α).map f).sum := by rw [Multiset.map_coe]
    _ = (s.val.map f).sum := by rw [h]
    _ = ∑ x ∈ s, f x := rfl

/-- Square-free monomials of total degree `k` on generators indexed by `GenIdx c`. -/
abbrev SimpleMonomial (c : ℕ → ℕ) (k : ℕ) : Type :=
  { s : Finset (GenIdx c) // ∑ x ∈ s, x.1 = k }

/-- Evaluate a square-free monomial `s : SimpleMonomial c k` at a family of classes `g`. -/
noncomputable def evalSimpleMonomial {X : Type} [TopologicalSpace X] {c : ℕ → ℕ} {k : ℕ}
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology X d)
    (s : SimpleMonomial c k) : SingCohomology X k :=
  let l := (s.1.sort (genIdxLE (c := c))).map
    (fun x => (⟨x.1, g x.1 x.2⟩ : Σ d : ℕ, SingCohomology X d))
  have hdeg : (l.map Sigma.fst).sum = k := by
    dsimp [l]
    rw [List.map_map]
    simpa [Function.comp] using
      (list_sum_map_sort' (genIdxLE (c := c)) s.1 (fun x => x.1)).trans s.2
  cohomologyCast hdeg (cupProdList l)

/-- Linear evaluation of formal `ℤ₂`-linear combinations of square-free monomials in degree `k`. -/
noncomputable def evalSimpleSys {X : Type} [TopologicalSpace X] {c : ℕ → ℕ}
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology X d) (k : ℕ) :
    (SimpleMonomial c k →₀ ZMod 2) →ₗ[ZMod 2] SingCohomology X k where
  toFun v := v.sum (fun m a => a • evalSimpleMonomial g m)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r v := by
    simp only [RingHom.id_apply]
    have hadd : ∀ u w : SimpleMonomial c k →₀ ZMod 2,
        (u + w).sum (fun m a => a • evalSimpleMonomial g m) =
        u.sum (fun m a => a • evalSimpleMonomial g m) +
        w.sum (fun m a => a • evalSimpleMonomial g m) :=
      fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsingle : ∀ (m : SimpleMonomial c k) (a : ZMod 2),
        (Finsupp.single m a).sum (fun m a => a • evalSimpleMonomial g m) =
        a • evalSimpleMonomial g m :=
      fun _ _ => Finsupp.sum_single_index (zero_smul _ _)
    refine Finsupp.induction v (by simp) (fun m a v' _ _ ih => ?_)
    rw [smul_add, hadd, hadd, smul_add, ih, Finsupp.smul_single, hsingle, hsingle,
        smul_eq_mul, mul_smul]

/-- `g` is a simple system of generators for `H*(X; ℤ₂)`. -/
def IsSimpleSystem {X : Type} [TopologicalSpace X] {c : ℕ → ℕ}
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology X d) : Prop :=
  ∀ k : ℕ, Function.Bijective (evalSimpleSys g k)

/-- Polynomial monomials of weighted degree `k` on generators indexed by `GenIdx c`. -/
abbrev PolyMonomial (c : ℕ → ℕ) (k : ℕ) : Type :=
  { m : (GenIdx c →₀ ℕ) // m.sum (fun x e => e * x.1) = k }

/-- Evaluate a polynomial monomial `m : PolyMonomial c k` at a family of classes `g`. -/
noncomputable def evalPolyMonomial {X : Type} [TopologicalSpace X] {c : ℕ → ℕ} {k : ℕ}
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology X d)
    (m : PolyMonomial c k) : SingCohomology X k :=
  let l := (m.1.support.sort (genIdxLE (c := c))).map
    (fun x => (⟨m.1 x * x.1, cupPow (g x.1 x.2) (m.1 x)⟩ : Σ d : ℕ, SingCohomology X d))
  have hdeg : (l.map Sigma.fst).sum = k := by
    dsimp [l]
    rw [List.map_map]
    simpa [Function.comp, Finsupp.sum] using
      (list_sum_map_sort' (genIdxLE (c := c)) m.1.support (fun x => m.1 x * x.1)).trans m.2
  cohomologyCast hdeg (cupProdList l)

/-- Linear evaluation of formal `ℤ₂`-linear combinations of polynomial monomials in degree `k`. -/
noncomputable def evalPolyRing {X : Type} [TopologicalSpace X] {c : ℕ → ℕ}
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology X d) (k : ℕ) :
    (PolyMonomial c k →₀ ZMod 2) →ₗ[ZMod 2] SingCohomology X k where
  toFun v := v.sum (fun m a => a • evalPolyMonomial g m)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r v := by
    simp only [RingHom.id_apply]
    have hadd : ∀ u w : PolyMonomial c k →₀ ZMod 2,
        (u + w).sum (fun m a => a • evalPolyMonomial g m) =
        u.sum (fun m a => a • evalPolyMonomial g m) +
        w.sum (fun m a => a • evalPolyMonomial g m) :=
      fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsingle : ∀ (m : PolyMonomial c k) (a : ZMod 2),
        (Finsupp.single m a).sum (fun m a => a • evalPolyMonomial g m) =
        a • evalPolyMonomial g m :=
      fun _ _ => Finsupp.sum_single_index (zero_smul _ _)
    refine Finsupp.induction v (by simp) (fun m a v' _ _ ih => ?_)
    rw [smul_add, hadd, hadd, smul_add, ih, Finsupp.smul_single, hsingle, hsingle,
        smul_eq_mul, mul_smul]

/-- `H*(X; ℤ₂)` is a polynomial algebra on `c d` generators in each degree `d`. -/
def IsPolyRing (X : Type) [TopologicalSpace X] (c : ℕ → ℕ) : Prop :=
  ∃ g : ∀ d : ℕ, Fin (c d) → SingCohomology X d,
    ∀ k : ℕ, Function.Bijective (evalPolyRing g k)

/-- A fiber cohomology class `x ∈ H^q(F; ℤ₂)` is transgressive in `ss` if `edgeFiber q x`
survives to page `E_{q+1}` (i.e. `d_r = 0` for all `2 ≤ r ≤ q`). -/
def IsTransgressive {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : ContractibleSerreSS B F) (q : ℕ) (x : SingCohomology F q) : Prop :=
  ∃ z : ∀ r : ℕ, ss.E r,
    z 2 = ss.edgeFiber q x ∧
    ∀ r : ℕ, 2 ≤ r → r ≤ q →
      ∃ hz : (letI := ss.ring r; letI := ss.alg r; ss.d r (z r) = 0),
        z (r + 1) = ss.next r ⟨z r, hz⟩

/-- `H^0(X; ℤ₂) ≅ ℤ₂`, spanned by `cohomologyOne X`. -/
def HasTrivialH0 (X : Type) [TopologicalSpace X] : Prop :=
  cohomologyOne X ≠ 0 ∧ ∀ x : SingCohomology X 0, x = 0 ∨ x = cohomologyOne X

/-- Child 1 (`M10M_STEP23_EM16_BOREL_ALG`):
Purely algebraic Borel transgression theorem (Borel 1953, Theorem 13.1). -/
def BorelTransgressionSimpleSys : Prop :=
  ∀ {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : ContractibleSerreSS B F) (c : ℕ → ℕ),
    HasTrivialH0 B →
    c 0 = 0 →
    (∃ g : ∀ d : ℕ, Fin (c d) → SingCohomology F d,
      IsSimpleSystem g ∧ ∀ d (i : Fin (c d)), IsTransgressive ss d (g d i)) →
    IsPolyRing B (fun d => if d < 2 then 0 else c (d - 1))

/-- Child 2 (`M10M_STEP23_EM16_BOREL_TRANSG`):
Existence of a path-loop Serre spectral sequence for `K(ℤ₂, n+1)` in which `H*(K(ℤ₂, n); ℤ₂)`
admits a simple system of transgressive generators with degree counts `d ↦ cartanGenCount (n+1) (d+1)`. -/
def EMPathLoopSimpleTransgressive : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsCartanPolyRing n →
    ∃ (ss : ContractibleSerreSS (emSpace (n + 1)) (emSpace n))
      (g : ∀ d : ℕ, Fin (cartanGenCount (n + 1) (d + 1)) → SingCohomology (emSpace n) d),
      IsSimpleSystem g ∧
        ∀ d (i : Fin (cartanGenCount (n + 1) (d + 1))), IsTransgressive ss d (g d i)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
