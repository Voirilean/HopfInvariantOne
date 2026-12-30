import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN_STEP`

Decomposes the Borel transgression inductive step `EMSpaceCartanPolyStep` into two flat
parallel proof obligations:
1. `BorelTransgressionTheorem` (`M10M_CARTAN_STEP_BOREL`):
   Borel's transgression theorem for a first-quadrant multiplicative mod 2 cohomology
   spectral sequence with contractible total space.
2. `EMPathLoopSerreTransgression` (`M10M_CARTAN_STEP_SERRE`):
   Existence of the path-loop Serre spectral sequence for `K(ℤ₂, n) → PK(ℤ₂, n+1) → K(ℤ₂, n+1)`
   together with a simple system of transgressive generators of `H*(K(ℤ₂, n); ℤ₂)` of count
   `pow2Count (cartanGenCount n)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanStepSplit

open scoped TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit

/-! ### General Polynomial Rings and Simple Systems of Generators -/

/-- Index type of graded generators with count `cnt d` in degree `d`. -/
abbrev GenIdx (cnt : ℕ → ℕ) : Type :=
  Σ d : ℕ, Fin (cnt d)

/-- Lexicographic order on `GenIdx cnt`. -/
def genLE {cnt : ℕ → ℕ} (a b : GenIdx cnt) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

instance instDecidableRelGenLE {cnt : ℕ → ℕ} : DecidableRel (genLE (cnt := cnt)) :=
  fun a b => by unfold genLE; infer_instance

instance instIsTransGenLE {cnt : ℕ → ℕ} : IsTrans (GenIdx cnt) (genLE (cnt := cnt)) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

instance instIsAntisymmGenLE {cnt : ℕ → ℕ} : IsAntisymm (GenIdx cnt) (genLE (cnt := cnt)) where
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

instance instIsTotalGenLE {cnt : ℕ → ℕ} : IsTotal (GenIdx cnt) (genLE (cnt := cnt)) where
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

/-- Monomials of weighted degree `k` on generators indexed by `cnt`. -/
abbrev GenMonomial (cnt : ℕ → ℕ) (k : ℕ) : Type :=
  { m : GenIdx cnt →₀ ℕ // m.sum (fun x e => e * x.1) = k }

/-- Squarefree monomials of weighted degree `k` (for simple systems of generators). -/
abbrev SimpleMonomial (cnt : ℕ → ℕ) (k : ℕ) : Type :=
  { m : GenMonomial cnt k // ∀ x : GenIdx cnt, m.1 x ≤ 1 }

/-- Evaluate a monomial `m : GenMonomial cnt k` at generators `g` in `H*(X; ℤ₂)`. -/
noncomputable def evalGenMonomial {X : Type} [TopologicalSpace X] {cnt : ℕ → ℕ} {k : ℕ}
    (g : ∀ d : ℕ, Fin (cnt d) → SingCohomology X d)
    (m : GenMonomial cnt k) : SingCohomology X k :=
  let l := (m.1.support.sort (genLE (cnt := cnt))).map
    (fun x => (⟨m.1 x * x.1, cupPow (g x.1 x.2) (m.1 x)⟩ : Σ d : ℕ, SingCohomology X d))
  have hdeg : (l.map Sigma.fst).sum = k := by
    dsimp [l]
    rw [List.map_map]
    simpa [Function.comp, Finsupp.sum] using
      (list_sum_map_sort' (genLE (cnt := cnt)) m.1.support (fun x => m.1 x * x.1)).trans m.2
  cohomologyCast hdeg (cupProdList l)

/-- Linear evaluation of formal polynomial combinations in degree `k`. -/
noncomputable def evalGenPoly {X : Type} [TopologicalSpace X] {cnt : ℕ → ℕ}
    (g : ∀ d : ℕ, Fin (cnt d) → SingCohomology X d) (k : ℕ) :
    (GenMonomial cnt k →₀ ZMod 2) →ₗ[ZMod 2] SingCohomology X k where
  toFun c := c.sum (fun m a => a • evalGenMonomial g m)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r c := by
    simp only [RingHom.id_apply]
    have hadd : ∀ u v : GenMonomial cnt k →₀ ZMod 2,
        (u + v).sum (fun m a => a • evalGenMonomial g m) =
        u.sum (fun m a => a • evalGenMonomial g m) +
        v.sum (fun m a => a • evalGenMonomial g m) :=
      fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsingle : ∀ (m : GenMonomial cnt k) (a : ZMod 2),
        (Finsupp.single m a).sum (fun m a => a • evalGenMonomial g m) =
        a • evalGenMonomial g m :=
      fun _ _ => Finsupp.sum_single_index (zero_smul _ _)
    refine Finsupp.induction c (by simp) (fun m a c' _ _ ih => ?_)
    rw [smul_add, hadd, hadd, smul_add, ih, Finsupp.smul_single, hsingle, hsingle,
        smul_eq_mul, mul_smul]

/-- Linear evaluation of formal squarefree combinations in degree `k`. -/
noncomputable def evalSimpleSystem {X : Type} [TopologicalSpace X] {cnt : ℕ → ℕ}
    (h : ∀ d : ℕ, Fin (cnt d) → SingCohomology X d) (k : ℕ) :
    (SimpleMonomial cnt k →₀ ZMod 2) →ₗ[ZMod 2] SingCohomology X k where
  toFun c := c.sum (fun m a => a • evalGenMonomial h m.1)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r c := by
    simp only [RingHom.id_apply]
    have hadd : ∀ u v : SimpleMonomial cnt k →₀ ZMod 2,
        (u + v).sum (fun m a => a • evalGenMonomial h m.1) =
        u.sum (fun m a => a • evalGenMonomial h m.1) +
        v.sum (fun m a => a • evalGenMonomial h m.1) :=
      fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsingle : ∀ (m : SimpleMonomial cnt k) (a : ZMod 2),
        (Finsupp.single m a).sum (fun m a => a • evalGenMonomial h m.1) =
        a • evalGenMonomial h m.1 :=
      fun _ _ => Finsupp.sum_single_index (zero_smul _ _)
    refine Finsupp.induction c (by simp) (fun m a c' _ _ ih => ?_)
    rw [smul_add, hadd, hadd, smul_add, ih, Finsupp.smul_single, hsingle, hsingle,
        smul_eq_mul, mul_smul]

/-- `H*(X; ℤ₂)` is a polynomial algebra on `cnt d` generators in each degree `d`. -/
def IsPolyRing (cnt : ℕ → ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ g : ∀ d : ℕ, Fin (cnt d) → SingCohomology X d,
    ∀ k : ℕ, Function.Bijective (evalGenPoly g k)

/-- `h` is a simple system of generators for `H*(X; ℤ₂)`. -/
def IsSimpleSystem {X : Type} [TopologicalSpace X] (cnt : ℕ → ℕ)
    (h : ∀ d : ℕ, Fin (cnt d) → SingCohomology X d) : Prop :=
  ∀ k : ℕ, Function.Bijective (evalSimpleSystem h k)

/-- Generator-degree count after taking `2^r`-th powers (`r ≥ 0`) of polynomial generators. -/
def pow2Count (cnt : ℕ → ℕ) (d : ℕ) : ℕ :=
  if d = 0 then 0
  else ∑ r ∈ Finset.range d, if 2 ^ r ∣ d then cnt (d / 2 ^ r) else 0

/-- Degree-shifted generator count (`d ↦ d + 1`) corresponding to transgression. -/
def shiftCount (cnt : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => cnt d

/-! ### Multiplicative Mod 2 Cohomology Spectral Sequences with Contractible Total Space -/

/-- Underlying pages `E_r^{p,q}` of a mod 2 cohomology spectral sequence. -/
structure BorelSSPages (B F : Type) [TopologicalSpace B] [TopologicalSpace F] : Type 1 where
  E : ℕ → ℕ → ℕ → Type
  instAddCommGroup : ∀ r p q, AddCommGroup (E r p q)
  instModule : ∀ r p q, Module (ZMod 2) (E r p q)

instance instAddCommGroupBorelSSPages {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (P : BorelSSPages B F) (r p q : ℕ) : AddCommGroup (P.E r p q) :=
  P.instAddCommGroup r p q

instance instModuleBorelSSPages {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (P : BorelSSPages B F) (r p q : ℕ) : Module (ZMod 2) (P.E r p q) :=
  P.instModule r p q

/-- Cast an element of `P.E r p₁ q₁` along degree equalities `p₁ = p₂` and `q₁ = q₂`. -/
def BorelSSPages.eCast {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (P : BorelSSPages B F) {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    P.E r p₁ q₁ ≃ₗ[ZMod 2] P.E r p₂ q₂ :=
  hp ▸ hq ▸ LinearEquiv.refl (ZMod 2) (P.E r p₁ q₁)

/-- A first-quadrant multiplicative mod 2 cohomology spectral sequence
`E_2^{p,q} ≅ H^p(B; ℤ₂) ⊗ H^q(F; ℤ₂)` converging to a contractible total space. -/
structure BorelSS (B F : Type) [TopologicalSpace B] [TopologicalSpace F]
    extends BorelSSPages B F : Type 1 where
  /-- Unit element `1 ∈ E_r^{0,0}`. -/
  unit : ∀ r, E r 0 0
  /-- Bigraded product `E_r^{p₁,q₁} ⊗ E_r^{p₂,q₂} → E_r^{p₁+p₂, q₁+q₂}`. -/
  mul : ∀ r p₁ q₁ p₂ q₂, E r p₁ q₁ →ₗ[ZMod 2] E r p₂ q₂ →ₗ[ZMod 2] E r (p₁ + p₂) (q₁ + q₂)
  /-- Differential `d_r : E_r^{p,q} → E_r^{p+r, q+1-r}` (zero when `q < r - 1` for `r ≥ 2`). -/
  d : ∀ r p q, E r p q →ₗ[ZMod 2] E r (p + r) (q + 1 - r)
  d_eq_zero_of_lt : ∀ r p q, 2 ≤ r → q < r - 1 → d r p q = 0
  d_comp_d : ∀ r p q, 2 ≤ r → r - 1 ≤ q → (d r (p + r) (q + 1 - r)).comp (d r p q) = 0
  /-- Leibniz rule for `d_r` on products. -/
  d_mul : ∀ (r p₁ q₁ p₂ q₂ : ℕ) (x : E r p₁ q₁) (y : E r p₂ q₂)
    (_hr : 2 ≤ r) (_hq₁ : r - 1 ≤ q₁) (_hq₂ : r - 1 ≤ q₂),
    d r (p₁ + p₂) (q₁ + q₂) (mul r p₁ q₁ p₂ q₂ x y) =
      toBorelSSPages.eCast (by omega) (by omega)
        (mul r (p₁ + r) (q₁ + 1 - r) p₂ q₂ (d r p₁ q₁ x) y) +
      toBorelSSPages.eCast (by omega) (by omega)
        (mul r p₁ q₁ (p₂ + r) (q₂ + 1 - r) x (d r p₂ q₂ y))
  d_mul_left_low : ∀ (r p₁ q₁ p₂ q₂ : ℕ) (x : E r p₁ q₁) (y : E r p₂ q₂)
    (_hr : 2 ≤ r) (_hq₁ : q₁ < r - 1) (_hq₂ : r - 1 ≤ q₂),
    d r (p₁ + p₂) (q₁ + q₂) (mul r p₁ q₁ p₂ q₂ x y) =
      toBorelSSPages.eCast (by omega) (by omega)
        (mul r p₁ q₁ (p₂ + r) (q₂ + 1 - r) x (d r p₂ q₂ y))
  d_mul_right_low : ∀ (r p₁ q₁ p₂ q₂ : ℕ) (x : E r p₁ q₁) (y : E r p₂ q₂)
    (_hr : 2 ≤ r) (_hq₁ : r - 1 ≤ q₁) (_hq₂ : q₂ < r - 1),
    d r (p₁ + p₂) (q₁ + q₂) (mul r p₁ q₁ p₂ q₂ x y) =
      toBorelSSPages.eCast (by omega) (by omega)
        (mul r (p₁ + r) (q₁ + 1 - r) p₂ q₂ (d r p₁ q₁ x) y)
  d_mul_both_low : ∀ (r p₁ q₁ p₂ q₂ : ℕ) (x : E r p₁ q₁) (y : E r p₂ q₂),
    2 ≤ r → q₁ < r - 1 → q₂ < r - 1 →
    d r (p₁ + p₂) (q₁ + q₂) (mul r p₁ q₁ p₂ q₂ x y) = 0
  /-- Page transition map `ker(d_r^{p,q}) → E_{r+1}^{p,q}` inducing `H(E_r, d_r) ≅ E_{r+1}`. -/
  step : ∀ r p q, LinearMap.ker (d r p q) →ₗ[ZMod 2] E (r + 1) p q
  step_surjective : ∀ r p q, 2 ≤ r → Function.Surjective (step r p q)
  step_eq_zero_iff : ∀ (r p q : ℕ) (x : LinearMap.ker (d r p q)) (_hr : 2 ≤ r),
    (step r p q x = 0 ↔
      ∃ (p' : ℕ) (hp : p' + r = p) (y : E r p' (q + r - 1)),
        toBorelSSPages.eCast hp (by omega) (d r p' (q + r - 1) y) = x.1)
  step_unit : ∀ r, 2 ≤ r →
    ∃ hu : d r 0 0 (unit r) = 0, step r 0 0 ⟨unit r, hu⟩ = unit (r + 1)
  step_mul : ∀ r p₁ q₁ p₂ q₂ (x : LinearMap.ker (d r p₁ q₁)) (y : LinearMap.ker (d r p₂ q₂))
    (hxy : d r (p₁ + p₂) (q₁ + q₂) (mul r p₁ q₁ p₂ q₂ x.1 y.1) = 0), 2 ≤ r →
    step r (p₁ + p₂) (q₁ + q₂) ⟨mul r p₁ q₁ p₂ q₂ x.1 y.1, hxy⟩ =
      mul (r + 1) p₁ q₁ p₂ q₂ (step r p₁ q₁ x) (step r p₂ q₂ y)
  /-- `E_2` edge and tensor-product identifications. -/
  baseIso : ∀ p, SingCohomology B p ≃ₗ[ZMod 2] E 2 p 0
  fiberIso : ∀ q, SingCohomology F q ≃ₗ[ZMod 2] E 2 0 q
  baseIso_one : baseIso 0 (cohomologyOne B) = unit 2
  fiberIso_one : fiberIso 0 (cohomologyOne F) = unit 2
  baseIso_mul : ∀ p₁ p₂ x y,
    baseIso (p₁ + p₂) (cupProduct p₁ p₂ x y) = mul 2 p₁ 0 p₂ 0 (baseIso p₁ x) (baseIso p₂ y)
  fiberIso_mul : ∀ q₁ q₂ x y,
    fiberIso (q₁ + q₂) (cupProduct q₁ q₂ x y) = mul 2 0 q₁ 0 q₂ (fiberIso q₁ x) (fiberIso q₂ y)
  e2TensorIso : ∀ p q, (SingCohomology B p ⊗[ZMod 2] SingCohomology F q) ≃ₗ[ZMod 2] E 2 p q
  e2TensorIso_tmul : ∀ p q x y,
    e2TensorIso p q (x ⊗ₜ[ZMod 2] y) =
      toBorelSSPages.eCast (Nat.add_zero p) (Nat.zero_add q)
        (mul 2 p 0 0 q (baseIso p x) (fiberIso q y))
  /-- Convergence to a contractible total space. -/
  e2_zero_zero_ne : unit 2 ≠ 0
  e2_zero_zero_dichotomy : ∀ x : E 2 0 0, x = 0 ∨ x = unit 2
  eInf_vanish : ∀ p q, 0 < p + q → Subsingleton (E (max p q + 2) p q)

/-- `SurvivesTo ss p q r x y` means `x ∈ E_2^{p,q}` survives to `y ∈ E_r^{p,q}` (`r ≥ 2`). -/
inductive SurvivesTo {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : BorelSS B F) (p q : ℕ) : ∀ r : ℕ, ss.E 2 p q → ss.E r p q → Prop
  | base (x : ss.E 2 p q) : SurvivesTo ss p q 2 x x
  | succ {r : ℕ} {x : ss.E 2 p q} {y : ss.E r p q} (hr : 2 ≤ r)
      (hprev : SurvivesTo ss p q r x y) (hker : ss.d r p q y = 0) :
      SurvivesTo ss p q (r + 1) x (ss.step r p q ⟨y, hker⟩)

/-- A fiber cohomology class `x ∈ H^d(F; ℤ₂)` is transgressive in `ss` if it survives
to `E_{d+1}^{0,d}` (so `d_{d+1}(x) ∈ E_{d+1}^{d+1, 0}` is defined). -/
def IsTransgressive {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (ss : BorelSS B F) (d : ℕ) (x : SingCohomology F d) : Prop :=
  ∃ y : ss.E (d + 1) 0 d, SurvivesTo ss 0 d (d + 1) (ss.fiberIso d x) y

/-! ### Child Obligations -/

/-- Child 1 (`M10M_CARTAN_STEP_BOREL`): Borel's transgression theorem. -/
def BorelTransgressionTheorem : Prop :=
  ∀ (B F : Type) [TopologicalSpace B] [TopologicalSpace F]
    (ss : BorelSS B F) (cnt : ℕ → ℕ),
    cnt 0 = 0 →
    (∃ h : ∀ d : ℕ, Fin (cnt d) → SingCohomology F d,
      IsSimpleSystem cnt h ∧ ∀ d i, IsTransgressive ss d (h d i)) →
    IsPolyRing (shiftCount cnt) B

/-- Child 2 (`M10M_CARTAN_STEP_SERRE`): Path-loop Serre spectral sequence and
transgressive simple system for `K(ℤ₂, n) = emSpace n`. -/
def EMPathLoopSerreTransgression : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsCartanPolyRing n →
    ∃ ss : BorelSS (emSpace (n + 1)) (emSpace n),
      ∃ h : ∀ d : ℕ, Fin (pow2Count (cartanGenCount n) d) → SingCohomology (emSpace n) d,
        IsSimpleSystem (pow2Count (cartanGenCount n)) h ∧
        ∀ d i, IsTransgressive ss d (h d i)

end HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanStepSplit
