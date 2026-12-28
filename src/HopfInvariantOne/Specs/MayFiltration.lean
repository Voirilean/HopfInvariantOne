import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import Mathlib.Data.Sym.Sym2

/-!
# May Filtration and May `E_1` Complex for `H^*(A)` (`s ≤ 3`)

Shared specification for the May weight filtration on the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, ...]`
and the low-degree May `E_1` differential `(MayE1_1, MayE1_2, MayE1_3, mayD1_1_sym2, mayD1_2)`
following J. P. May (1964) and J. F. Adams (1960, §2.5).
-/

namespace HopfInvariantOne.Specs.MayFiltration

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

/-! ### Binary Popcount and May Weight Filtration on `A*` and `F^2(A*)` -/

/-- Number of `1`-bits in the binary expansion of `n : ℕ`. -/
def bitPopcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + bitPopcount (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- May weight `W'(∏ ξ_n^{e_n}) = ∑_n (2n - 1) · popcount(e_n)` of a monomial exponent vector. -/
def mayWeightMon (e : ℕ+ →₀ ℕ) : ℕ :=
  e.sum (fun n k => (2 * (n : ℕ) - 1) * bitPopcount k)

/-- The `p`-th May filtration piece `F_p(Ā*) ⊆ milnorAugIdeal`. -/
noncomputable def mayFiltAug (p : ℕ) : Submodule (ZMod 2) milnorAugIdeal where
  carrier := { x : milnorAugIdeal | ∀ e ∈ x.1.support, mayWeightMon e ≤ p }
  zero_mem' := by intro e he; simp at he
  add_mem' := by
    intro x y hx hy e he
    have hsub := MvPolynomial.support_add (p := x.1) (q := y.1) he
    rcases Finset.mem_union.mp hsub with h | h
    · exact hx e h
    · exact hy e h
  smul_mem' := by
    intro c x hx e he
    have hsub : e ∈ x.1.support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      intro h0
      apply he
      rw [Submodule.coe_smul, MvPolynomial.coeff_smul, h0, smul_zero]
    exact hx e hsub

/-- The `p`-th May filtration piece `F_p(F^2(A*)) ⊆ CobarTerm 2`. -/
noncomputable def mayFiltTerm2 (p : ℕ) : Submodule (ZMod 2) (CobarTerm 2) :=
  Submodule.span (ZMod 2)
    { z : CobarTerm 2 |
      ∃ (a b : milnorAugIdeal) (pa pb : ℕ),
        pa + pb ≤ p ∧ a ∈ mayFiltAug pa ∧ b ∈ mayFiltAug pb ∧
        z = (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) }

/-- Explicit 3-cocycle representative `[ξ₁^{2^k} | ξ₁^{2^j} | ξ₁^{2^i}] ∈ F^3(A*)`
of `tripleClass t`. -/
noncomputable def tripleCocycle (t : TripleIdx) : CobarTerm 3 :=
  ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1) ⊗ₜ[ZMod 2]
    xiOnePowTwo t.1.1 : CobarTerm 3)

/-! ### Abstract May `E_1` Complex in Homological Degrees `1, 2, 3` -/

/-- May `E_1` algebra generator `h_{n, r}` (`n : ℕ+`, `r : ℕ`), representing `[ξ_n^{2^r}]`. -/
abbrev MayGen : Type := ℕ+ × ℕ

/-- May weight `2n - 1` of the generator `h_{n, r}`. -/
def mayGenWeight (g : MayGen) : ℕ :=
  2 * (g.1 : ℕ) - 1

/-- Internal degree `(2^n - 1) · 2^r` of the generator `h_{n, r}`. -/
def mayGenDeg (g : MayGen) : ℕ :=
  (2 ^ (g.1 : ℕ) - 1) * 2 ^ g.2

/-- Homological degree 1 of the May `E_1` page: `ℤ₂`-span of `{h_{n, r}}`. -/
abbrev MayE1_1 : Type := MayGen →₀ ZMod 2

/-- Homological degree 2 of the May `E_1` page: `ℤ₂`-span of unordered pairs `h_{a, r} h_{b, s}`. -/
abbrev MayE1_2 : Type := Sym2 MayGen →₀ ZMod 2

/-- Ambient polynomial module for homological degree 3 of the May `E_1` page. -/
abbrev MayE1_3 : Type := Multiset MayGen →₀ ZMod 2

/-- May weight of a degree-2 basis element `s(g₁, g₂)`. -/
def mayWeightPair : Sym2 MayGen → ℕ :=
  Sym2.lift ⟨fun g₁ g₂ => mayGenWeight g₁ + mayGenWeight g₂, fun _ _ => add_comm _ _⟩

/-- Internal degree of a degree-2 basis element `s(g₁, g₂)`. -/
def mayDegPair : Sym2 MayGen → ℕ :=
  Sym2.lift ⟨fun g₁ g₂ => mayGenDeg g₁ + mayGenDeg g₂, fun _ _ => add_comm _ _⟩

/-- Differential `d_1(h_{n, r}) = ∑_{a=1}^{n-1} h_{a, n-a+r} h_{n-a, r}` in `MayE1_2`. -/
noncomputable def mayD1GenSym2 (g : MayGen) : MayE1_2 :=
  ∑ a ∈ Finset.Ioo 0 (g.1 : ℕ),
    if h : 0 < a ∧ a < (g.1 : ℕ) then
      Finsupp.single
        (s((⟨a, h.1⟩, (g.1 : ℕ) - a + g.2), (⟨(g.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩, g.2)))
        (1 : ZMod 2)
    else 0

/-- Differential `d_1(h_{n, r})` viewed in `Multiset MayGen →₀ ZMod 2`. -/
noncomputable def mayD1GenMs (g : MayGen) : MayE1_3 :=
  ∑ a ∈ Finset.Ioo 0 (g.1 : ℕ),
    if h : 0 < a ∧ a < (g.1 : ℕ) then
      Finsupp.single
        ({(⟨a, h.1⟩, (g.1 : ℕ) - a + g.2), (⟨(g.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩, g.2)} :
          Multiset MayGen)
        (1 : ZMod 2)
    else 0

/-- Linear differential `d_1 : E_1^1 → E_1^2`. -/
noncomputable def mayD1_1_sym2 : MayE1_1 →ₗ[ZMod 2] MayE1_2 :=
  Finsupp.lsum (ZMod 2) (fun g =>
    (LinearMap.toSpanSingleton (ZMod 2) MayE1_2 (mayD1GenSym2 g)))

/-- Linear differential `d_1 : E_1^2 → E_1^3`, extending `d_1` as a derivation. -/
noncomputable def mayD1_2 : MayE1_2 →ₗ[ZMod 2] MayE1_3 :=
  Finsupp.lsum (ZMod 2) (fun p =>
    LinearMap.toSpanSingleton (ZMod 2) MayE1_3
      (Sym2.lift
        ⟨fun g₁ g₂ =>
            (mayD1GenMs g₁).mapDomain (fun m => g₂ ::ₘ m) +
            (mayD1GenMs g₂).mapDomain (fun m => g₁ ::ₘ m),
         fun _ _ => add_comm _ _⟩ p))

/-- The class `h_k h_j h_i = h_{1, k} h_{1, j} h_{1, i}` in `MayE1_3`. -/
noncomputable def mayTripleClass (t : TripleIdx) : MayE1_3 :=
  Finsupp.single
    ({((1 : ℕ+), t.1.2.2), ((1 : ℕ+), t.1.2.1), ((1 : ℕ+), t.1.1)} : Multiset MayGen)
    (1 : ZMod 2)

/-! ### Interface Bundles for Flat Parallel Sub-Cards -/

/-- Bundle for `M2E3C1`: May filtration descent from `F(A*)` to the May `E_1` page. -/
structure MayDescentBundle : Prop where
  no_coboundary_le3 :
    ∀ (t : TripleIdx) (w : CobarTerm 2),
      w ∈ mayFiltTerm2 3 → cobarDiff 2 w ≠ tripleCocycle t
  weight4_to_mayD1 :
    ∀ (t : TripleIdx) (w : CobarTerm 2),
      w ∈ mayFiltTerm2 4 → cobarDiff 2 w = tripleCocycle t →
      ∃ z : MayE1_2, (∀ q ∈ z.support, mayWeightPair q = 4) ∧ mayD1_2 z = mayTripleClass t
  descent_ge5 :
    ∀ (t : TripleIdx) (p : ℕ), 5 ≤ p →
      ∀ (w : CobarTerm 2),
        w ∈ mayFiltTerm2 p → cobarDiff 2 w = tripleCocycle t →
        ∃ z : MayE1_2,
          (∀ q ∈ z.support, mayWeightPair q = p ∧ mayDegPair q = tripleWeight t) ∧
          mayD1_2 z = 0 ∧
          ((∃ u : MayE1_1,
              (∀ g ∈ u.support, mayGenWeight g = p + 1 ∧ mayGenDeg g = tripleWeight t) ∧
              mayD1_1_sym2 u = z) →
            ∃ w' : CobarTerm 2, w' ∈ mayFiltTerm2 (p - 1) ∧ cobarDiff 2 w' = tripleCocycle t)

/-- Bundle for `M2E3C2`: vanishing of May `E_2^{s=2}` in internal degrees `2^i + 2^j + 2^k`
for admissible triples with `j ≥ i + 3`. -/
structure MayE2VanishingBundle : Prop where
  not_mem_range_weight4 :
    ∀ (t : TripleIdx), t.1.1 + 3 ≤ t.1.2.1 →
      ∀ z : MayE1_2,
        (∀ q ∈ z.support, mayWeightPair q = 4) →
        mayD1_2 z ≠ mayTripleClass t
  exact_at_weight_ge5 :
    ∀ (t : TripleIdx), t.1.1 + 3 ≤ t.1.2.1 →
      ∀ (p : ℕ), 5 ≤ p →
      ∀ z : MayE1_2,
        (∀ q ∈ z.support, mayWeightPair q = p ∧ mayDegPair q = tripleWeight t) →
        mayD1_2 z = 0 →
        ∃ u : MayE1_1,
          (∀ g ∈ u.support, mayGenWeight g = p + 1 ∧ mayGenDeg g = tripleWeight t) ∧
          mayD1_1_sym2 u = z

/-! ### Positive and Negative Witnesses (Non-vacuity & Formula Verification) -/

theorem bitPopcount_zero : bitPopcount 0 = 0 := by
  simp [bitPopcount]

theorem bitPopcount_one : bitPopcount 1 = 1 := by
  rw [bitPopcount, dif_neg (by decide)]
  simp [bitPopcount]

theorem bitPopcount_two_pow : ∀ r : ℕ, bitPopcount (2 ^ r) = 1
  | 0 => by simpa using bitPopcount_one
  | r + 1 => by
      have hne : 2 ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (by decide)
      rw [bitPopcount, dif_neg hne]
      have hmod : 2 ^ (r + 1) % 2 = 0 := by rw [pow_succ]; omega
      have hdiv : 2 ^ (r + 1) / 2 = 2 ^ r := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
      rw [hmod, zero_add, hdiv, bitPopcount_two_pow r]

theorem mayGenWeight_h1 (r : ℕ) : mayGenWeight ((1 : ℕ+), r) = 1 := rfl

theorem mayGenWeight_h2 (r : ℕ) : mayGenWeight (⟨2, by omega⟩, r) = 3 := rfl

theorem mayD1GenSym2_h1_eq_zero (r : ℕ) : mayD1GenSym2 ((1 : ℕ+), r) = 0 := by
  have hIoo : Finset.Ioo 0 1 = ∅ := by decide
  simp [mayD1GenSym2, hIoo]

theorem mayD1GenSym2_h2_ne_zero (r : ℕ) : mayD1GenSym2 (⟨2, by omega⟩, r) ≠ 0 := by
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  simp only [mayD1GenSym2, PNat.mk_coe, hIoo, Finset.sum_singleton]
  have hcond : 0 < 1 ∧ 1 < 2 := by omega
  rw [dif_pos hcond]
  intro h
  have h1 := congrArg (fun f : MayE1_2 =>
    f s((⟨1, hcond.1⟩, 2 - 1 + r), (⟨2 - 1, Nat.sub_pos_of_lt hcond.2⟩, r))) h
  simp at h1

end HopfInvariantOne.Specs.MayFiltration
