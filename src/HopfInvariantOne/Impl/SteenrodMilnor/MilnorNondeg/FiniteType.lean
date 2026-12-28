import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan

/-!
# Finite type of `A_n`, `A*_n` and the bijection `R ↦ I(R)` (card `M1D1`)

J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) **67** (1958), Theorem 2,
Lemma 8 and Appendix 1 (the case `p = 2`), as quoted in J. F. Adams, Ann. of Math. (2) **72**
(1960), §2.4, Theorem 2.4.1.

## Proof outline

1. `milnorVarDeg_pos`, `le_milnorVarDeg`: the weight `deg(ξ_i) = 2^i - 1` is at least `1`, and
   `i ≤ deg(ξ_i)`.
2. `finite_milnorExponentDeg`: for fixed `n` there are only finitely many Milnor exponent
   functions `R` with `∑_i r_i (2^i - 1) = n`; they are encoded by their values on the finite
   set `{1, …, n}`, each of which is at most `n`.
3. `milnorDegreePiece_eq_span`: the weighted homogeneous piece `A*_n` is exactly the span of the
   monomials `ξ^R` of weighted degree `n` (Milnor 1958, Theorem 2 at `p = 2`); this gives both
   `Module.Finite (ZMod 2) (milnorDegreePiece n)` and the field `monomial_span`.
4. `milnorMonomial_linearIndependent`: monomials are linearly independent, being distinct basis
   vectors of the polynomial algebra (`monomial_indep`).
5. `steenrodDegreePiece_finite`: `A_n` is spanned by the admissible monomials `Sq^I`
   (`steenrod_admissible_span`, card `M1B`), and `AdmissibleSeq n` is finite because it is the
   image of the finite set of exponent functions of degree `n` under the correspondence `I ↦ R(I)`.
6. `milnorAdmissibleSeq_admissible`, `milnorAdmissibleSeq_sum`, `milnorAdmissibleSeq_injective`
   and `milnorAdmissibleSeq_surjective`: the map `R ↦ I(R)`, `I_k(R) = ∑_{j ≥ 0} 2^j r_{k+j}`,
   is a bijection between Milnor exponents and admissible sequences, with inverse
   `r_k = I_k - 2 I_{k+1}` (Milnor 1958, Lemma 8 and Appendix 1; Adams 1960, Theorem 2.4.1).
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType

open HopfInvariantOne.Specs.MilnorPairingMatrix
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-! ### The weight of a Milnor generator -/

/-- `deg(ξ_i) = 2^i - 1 ≥ 1`. -/
theorem milnorVarDeg_pos (p : ℕ+) : 0 < milnorVarDeg p := by
  have hp : 1 ≤ (p : ℕ) := p.2
  have h2 : 2 ≤ 2 ^ (p : ℕ) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p : ℕ) := Nat.pow_le_pow_right (by norm_num) hp
  unfold milnorVarDeg
  omega

/-- `i ≤ deg(ξ_i)`. -/
theorem le_milnorVarDeg (p : ℕ+) : (p : ℕ) ≤ milnorVarDeg p := by
  have hlt : (p : ℕ) < 2 ^ (p : ℕ) := Nat.lt_two_pow_self
  unfold milnorVarDeg
  omega

/-- `milnorExponentDeg` is the weight used to grade `A*`. -/
theorem milnorExponentDeg_eq_weight (r : ℕ+ →₀ ℕ) :
    milnorExponentDeg r = Finsupp.weight milnorVarDeg r := by
  simp [milnorExponentDeg, Finsupp.weight_apply, smul_eq_mul]

/-! ### Finitely many Milnor exponents in each degree -/

/-- Each term of the weighted degree is bounded by the total weighted degree. -/
theorem milnorExponentDeg_term_le {n : ℕ} {r : ℕ+ →₀ ℕ} (hr : milnorExponentDeg r = n)
    (p : ℕ+) : r p * milnorVarDeg p ≤ n := by
  have h1 : r p * milnorVarDeg p ≤ milnorExponentDeg r := by
    unfold milnorExponentDeg
    rw [Finsupp.sum]
    by_cases hmem : p ∈ r.support
    · exact Finset.single_le_sum (f := fun a => r a * milnorVarDeg a)
        (fun _ _ => Nat.zero_le _) hmem
    · rw [Finsupp.not_mem_support_iff.mp hmem]
      simp
  rw [hr] at h1
  exact h1

/-- A Milnor exponent function of weighted degree `n` takes values at most `n`. -/
theorem milnorExponentDeg_value_le {n : ℕ} {r : ℕ+ →₀ ℕ} (hr : milnorExponentDeg r = n)
    (p : ℕ+) : r p ≤ n := by
  have h1 := milnorExponentDeg_term_le hr p
  have hpos := milnorVarDeg_pos p
  calc r p = r p * 1 := (Nat.mul_one _).symm
    _ ≤ r p * milnorVarDeg p := Nat.mul_le_mul_left _ hpos
    _ ≤ n := h1

/-- A Milnor exponent function of weighted degree `n` vanishes above index `n`. -/
theorem milnorExponentDeg_eq_zero_of_lt {n : ℕ} {r : ℕ+ →₀ ℕ} (hr : milnorExponentDeg r = n)
    (p : ℕ+) (hp : n < (p : ℕ)) : r p = 0 := by
  by_contra hne
  have h1 := milnorExponentDeg_term_le hr p
  have hpos : 1 ≤ r p := Nat.pos_of_ne_zero hne
  have hdeg : (p : ℕ) ≤ milnorVarDeg p := le_milnorVarDeg p
  have h2 : 1 * milnorVarDeg p ≤ r p * milnorVarDeg p := Nat.mul_le_mul_right _ hpos
  have hle : (p : ℕ) ≤ n := by omega
  omega

/-- **Finite type of the set of Milnor exponents**: for fixed `n`, the set of exponent
functions of weighted degree `n` is finite (they are determined by their values on
`{1, …, n}`, each at most `n`). -/
theorem finite_milnorExponentDeg (n : ℕ) :
    Finite { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } := by
  let emb : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } → (Fin n → Fin (n + 1)) :=
    fun r j =>
      ⟨r.1 ⟨(j : ℕ) + 1, Nat.succ_pos _⟩, by
        have h := milnorExponentDeg_value_le r.2 ⟨(j : ℕ) + 1, Nat.succ_pos _⟩
        omega⟩
  refine Finite.of_injective emb ?_
  intro r₁ r₂ h
  apply Subtype.ext
  ext p
  by_cases hp : (p : ℕ) ≤ n
  · have hj : (p : ℕ) - 1 < n := by
      have hp1 : 1 ≤ (p : ℕ) := p.2
      omega
    have hval := congrArg (fun f : Fin n → Fin (n + 1) => (f ⟨(p : ℕ) - 1, hj⟩ : Fin (n + 1))) h
    have hpeq : (⟨((p : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = p := by
      have hp1 : 1 ≤ (p : ℕ) := p.2
      apply Subtype.ext
      show ((p : ℕ) - 1) + 1 = (p : ℕ)
      omega
    have hval' : r₁.1 ⟨(p : ℕ) - 1 + 1, Nat.succ_pos _⟩ = r₂.1 ⟨(p : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
      congrArg (fun x : Fin (n + 1) => (x : ℕ)) hval
    rw [hpeq] at hval'
    exact hval'
  · have hz : ∀ r : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n }, r.1 p = 0 := by
      intro r
      exact milnorExponentDeg_eq_zero_of_lt r.2 p (by omega)
    rw [hz r₁, hz r₂]

/-! ### The monomial `ξ^R` and the span of the degree piece -/

/-- A Milnor monomial lies in the weighted homogeneous piece of its degree. -/
theorem milnorMonomial_mem (r : ℕ+ →₀ ℕ) :
    milnorMonomial r ∈ milnorDegreePiece (milnorExponentDeg r) := by
  rw [milnorDegreePiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_monomial milnorVarDeg r 1 (milnorExponentDeg_eq_weight r)

/-- **Milnor 1958, Theorem 2 at `p = 2`**: the degree-`n` piece of `A*` is spanned by the
monomials `ξ^R` with `∑ r_i (2^i - 1) = n`. -/
theorem milnorDegreePiece_eq_span (n : ℕ) :
    Submodule.span (ZMod 2)
        { p : MilnorDual | ∃ r : ℕ+ →₀ ℕ, milnorExponentDeg r = n ∧ p = milnorMonomial r }
      = milnorDegreePiece n := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro p ⟨r, hr, rfl⟩
    rw [← hr]
    exact milnorMonomial_mem r
  · intro p hp
    have hom : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p n := by
      rw [milnorDegreePiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
      exact hp
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem _ ?_
    intro d hd
    have hne : p.coeff d ≠ 0 := by
      rw [MvPolynomial.mem_support_iff] at hd
      exact hd
    have hdg : milnorExponentDeg d = n := by
      rw [milnorExponentDeg_eq_weight]
      exact hom hne
    have hmon : MvPolynomial.monomial d (p.coeff d) = (p.coeff d) • milnorMonomial d := by
      have h1 : MvPolynomial.monomial d ((p.coeff d) • (1 : ZMod 2))
          = (p.coeff d) • MvPolynomial.monomial d 1 := map_smul _ _ _
      rw [smul_eq_mul, mul_one] at h1
      rw [milnorMonomial]
      exact h1
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hdg, rfl⟩)

/-- **Finite type of `A*_n`** (Adams 1960, §2.4; Milnor 1958, Theorem 2 at `p = 2`). -/
theorem milnorDegreePiece_finite (n : ℕ) : Module.Finite (ZMod 2) (milnorDegreePiece n) := by
  classical
  haveI : Finite { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } := finite_milnorExponentDeg n
  haveI : Fintype { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } := Fintype.ofFinite _
  let v : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } → milnorDegreePiece n :=
    fun r => ⟨milnorMonomial r.1, by
      have h := milnorMonomial_mem r.1
      rw [r.2] at h
      exact h⟩
  have hset : (milnorDegreePiece n).subtype '' Set.range v
      = { p : MilnorDual | ∃ r : ℕ+ →₀ ℕ, milnorExponentDeg r = n ∧ p = milnorMonomial r } := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r.1, r.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨milnorMonomial r, ?_⟩, ⟨⟨r, hr⟩, rfl⟩, rfl⟩
      have h := milnorMonomial_mem r
      rw [hr] at h
      exact h
  have hv : Submodule.map (milnorDegreePiece n).subtype (Submodule.span (ZMod 2) (Set.range v))
      = milnorDegreePiece n := by
    rw [Submodule.map_span, hset, milnorDegreePiece_eq_span n]
  have hinj : Function.Injective ⇑(milnorDegreePiece n).subtype := by
    intro a b h
    exact Subtype.ext h
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    refine Submodule.map_injective_of_injective hinj ?_
    rw [hv, Submodule.map_subtype_top]
  rw [Module.finite_def]
  refine ⟨Finset.univ.image v, ?_⟩
  simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan

/-! ### Linear independence of the monomials -/

/-- Coefficients of a finite linear combination of polynomials. -/
private theorem coeff_finset_sum_smul {ι : Type*} (d : ℕ+ →₀ ℕ) (s : Finset ι)
    (g : ι → ZMod 2) (w : ι → MilnorDual) :
    MvPolynomial.coeff d (∑ j ∈ s, g j • w j) = ∑ j ∈ s, g j * MvPolynomial.coeff d (w j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, MvPolynomial.coeff_add, ih,
      MvPolynomial.coeff_smul, smul_eq_mul]

/-- The Milnor monomials of weighted degree `n` are linearly independent over `ZMod 2`. -/
theorem milnorMonomial_linearIndependent (n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun r : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } => milnorMonomial r.1) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hcoeff : ∀ j : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n },
      MvPolynomial.coeff i.1 (milnorMonomial j.1) = if j.1 = i.1 then (1 : ZMod 2) else 0 := by
    intro j
    rw [milnorMonomial, MvPolynomial.coeff_monomial]
  have h : ∑ j ∈ s, g j * MvPolynomial.coeff i.1 (milnorMonomial j.1) = 0 := by
    rw [← coeff_finset_sum_smul i.1 s g (fun j => milnorMonomial j.1), hsum,
      MvPolynomial.coeff_zero]
  simp only [hcoeff] at h
  rw [Finset.sum_eq_single i] at h
  · rw [if_pos rfl, mul_one] at h
    exact h
  · intro j _ hj
    have hne : j.1 ≠ i.1 := fun he => hj (Subtype.ext he)
    simp [hne]
  · intro hne
    exact absurd hi hne


/-! ### A list accessor -/

/-- The `k`-th entry of a list of natural numbers, read as `0` past the end. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, k + 1 => nth t k

@[simp] theorem nth_nil (k : ℕ) : nth [] k = 0 := rfl

@[simp] theorem nth_cons_zero (a : ℕ) (t : List ℕ) : nth (a :: t) 0 = a := rfl

@[simp] theorem nth_cons_succ (a : ℕ) (t : List ℕ) (k : ℕ) :
    nth (a :: t) (k + 1) = nth t k := rfl

theorem nth_eq_zero_of_length_le {I : List ℕ} {k : ℕ} (hk : I.length ≤ k) : nth I k = 0 := by
  induction I generalizing k with
  | nil => rfl
  | cons a t ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih (by simpa using hk)

theorem nth_pos_of_mem {I : List ℕ} (h : ∀ x ∈ I, 0 < x) {k : ℕ} (hk : k < I.length) :
    0 < nth I k := by
  induction I generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simpa using h a (List.mem_cons_self a t)
    | succ k => exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) (by simpa using hk)

private theorem nth_append_singleton : ∀ (l : List ℕ) (x : ℕ) (j : ℕ),
    nth (l ++ [x]) j = if j < l.length then nth l j else if j = l.length then x else 0 := by
  intro l
  induction l with
  | nil => intro x j; cases j with | zero => simp | succ j => simp
  | cons a t ih =>
    intro x j
    cases j with
    | zero => simp
    | succ j =>
      rw [List.cons_append, nth_cons_succ, ih, List.length_cons]
      by_cases h : j < t.length
      · rw [if_pos h, if_pos (by omega : j + 1 < t.length + 1)]
        rfl
      · rw [if_neg h, if_neg (by omega : ¬ (j + 1 < t.length + 1))]
        by_cases h2 : j = t.length
        · rw [if_pos h2, if_pos (by omega : j + 1 = t.length + 1)]
        · rw [if_neg h2, if_neg (by omega : ¬ (j + 1 = t.length + 1))]

private theorem nth_map_range (f : ℕ → ℕ) : ∀ (m j : ℕ), j < m →
    nth ((List.range m).map f) j = f j := by
  intro m
  induction m with
  | zero => intro j hj; simp at hj
  | succ m ih =>
    intro j hj
    rw [List.range_succ, List.map_append, List.map_singleton, nth_append_singleton,
      List.length_map, List.length_range]
    by_cases h : j < m
    · rw [if_pos h, ih j h]
    · have hjm : j = m := by omega
      subst hjm
      simp

/-- The list `I` is recovered from its entries. -/
private theorem map_range_nth (I : List ℕ) : (List.range I.length).map (fun k => nth I k) = I := by
  induction I with
  | nil => simp
  | cons a t ih =>
    have h1 : ∀ m : ℕ, (List.range (m + 1)).map (fun k => nth (a :: t) k)
        = a :: (List.range m).map (fun k => nth t k) := by
      intro m
      induction m with
      | zero =>
        show (List.range (0 + 1)).map (fun k => nth (a :: t) k) = [a]
        rw [List.range_succ]
        simp
      | succ m ih' =>
        rw [List.range_succ, List.map_append, ih', List.range_succ, List.map_append]
        simp
    have h2 := h1 t.length
    rw [List.length_cons]
    exact h2.trans (by rw [ih])

/-! ### Admissible sequences -/

/-- Criterion for admissibility in terms of the entries of the sequence. -/
private theorem isAdmissible_of_nth : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) →
    (∀ k, k + 1 < l.length → 2 * nth l (k + 1) ≤ nth l k) → IsAdmissible l := by
  intro l
  induction l with
  | nil => intro _ _; exact True.intro
  | cons a t ih =>
    intro hpos hpair
    cases t with
    | nil => exact hpos a (List.mem_cons_self a [])
    | cons b u =>
      have hab : 2 * b ≤ a := by
        have h := hpair 0 (by simp)
        simpa [nth] using h
      refine ⟨hab, ih (fun x hx => hpos x (List.mem_cons_of_mem a hx)) ?_⟩
      intro k hk
      have h := hpair (k + 1) (by simpa using hk)
      simpa [nth] using h

theorem isAdmissible_iff_nth {l : List ℕ} :
    IsAdmissible l ↔ ((∀ x ∈ l, 0 < x) ∧ ∀ k, k + 1 < l.length → 2 * nth l (k + 1) ≤ nth l k) := by
  induction l with
  | nil => simp [IsAdmissible]
  | cons a t ih =>
    cases t with
    | nil =>
      constructor
      · intro h
        refine ⟨fun x hx => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · simp at hx
        · simp at hk
      · rintro ⟨h, _⟩
        exact h a (List.mem_cons_self a [])
    | cons b u =>
      rw [show IsAdmissible (a :: b :: u) = (2 * b ≤ a ∧ IsAdmissible (b :: u)) from rfl, ih]
      constructor
      · rintro ⟨hab, h1, h2⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have hb := h1 b (List.mem_cons_self b u)
            omega
          · exact h1 x hx
        · intro k hk
          cases k with
          | zero => simpa [nth] using hab
          | succ k =>
            have hk' : k + 1 < (b :: u).length := by simpa using hk
            simpa [nth] using h2 k hk'
      · rintro ⟨hpos, hp⟩
        have hab : 2 * b ≤ a := by
          have h := hp 0 (by simp)
          simpa [nth] using h
        refine ⟨hab, fun x hx => hpos x (List.mem_cons_of_mem a hx), ?_⟩
        intro k hk
        have h := hp (k + 1) (by simpa using hk)
        simpa [nth] using h

/-! ### The maximal index of a Milnor exponent -/

theorem milnorMaxIndex_eq_zero_iff {r : ℕ+ →₀ ℕ} : milnorMaxIndex r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hr
    have hle : (p : ℕ) ≤ milnorMaxIndex r := by
      unfold milnorMaxIndex
      exact Finset.le_sup (f := fun i : ℕ+ => (i : ℕ)) hp
    have h1 : 1 ≤ (p : ℕ) := p.2
    omega
  · rintro rfl
    simp [milnorMaxIndex]

theorem exists_mem_support_eq_milnorMaxIndex {r : ℕ+ →₀ ℕ} (hr : r ≠ 0) :
    ∃ p : ℕ+, p ∈ r.support ∧ (p : ℕ) = milnorMaxIndex r := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hr
  obtain ⟨q, hq, hqeq⟩ :=
    Finset.exists_mem_eq_sup r.support (⟨p, hp⟩ : r.support.Nonempty) (fun i : ℕ+ => (i : ℕ))
  exact ⟨q, hq, by unfold milnorMaxIndex; exact hqeq.symm⟩

theorem apply_eq_zero_of_lt_milnorMaxIndex {r : ℕ+ →₀ ℕ} {p : ℕ+}
    (h : milnorMaxIndex r < (p : ℕ)) : r p = 0 := by
  by_contra hne
  have hmem : p ∈ r.support := Finsupp.mem_support_iff.mpr hne
  have hle : (p : ℕ) ≤ milnorMaxIndex r := by
    unfold milnorMaxIndex
    exact Finset.le_sup (f := fun i : ℕ+ => (i : ℕ)) hmem
  omega

/-! ### The admissible entries `I_k(R) = ∑_{j ≥ 0} 2^j r_{k+j}` -/

theorem milnorAdmissibleEntry_eq_zero_of_lt {r : ℕ+ →₀ ℕ} {k : ℕ}
    (h : milnorMaxIndex r < k) : milnorAdmissibleEntry r k = 0 := by
  unfold milnorAdmissibleEntry
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [if_neg]
  intro hik
  have hle : (i : ℕ) ≤ milnorMaxIndex r := by
    unfold milnorMaxIndex
    exact Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hi
  omega

theorem two_mul_milnorAdmissibleEntry_le (r : ℕ+ →₀ ℕ) (k : ℕ) :
    2 * milnorAdmissibleEntry r (k + 1) ≤ milnorAdmissibleEntry r k := by
  unfold milnorAdmissibleEntry
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · have h2 : (i : ℕ) - k = ((i : ℕ) - (k + 1)) + 1 := by omega
    rw [if_pos h, if_pos (show k ≤ (i : ℕ) by omega)]
    have hpow : 2 ^ ((i : ℕ) - k) = 2 * 2 ^ ((i : ℕ) - (k + 1)) := by rw [h2, pow_succ']
    rw [hpow]
    exact Nat.le_of_eq (by ring)
  · rw [if_neg h]
    simp

theorem milnorAdmissibleEntry_anti (r : ℕ+ →₀ ℕ) (k : ℕ) : ∀ k' : ℕ, k ≤ k' →
    milnorAdmissibleEntry r k' ≤ milnorAdmissibleEntry r k := by
  intro k'
  induction k' with
  | zero => intro h; have hk : k = 0 := Nat.le_zero.mp h; subst hk; exact le_rfl
  | succ k' ih =>
    intro h
    by_cases hlt : k ≤ k'
    · have h1 : milnorAdmissibleEntry r (k' + 1) ≤ milnorAdmissibleEntry r k' := by
        have := two_mul_milnorAdmissibleEntry_le r k'
        omega
      exact le_trans h1 (ih hlt)
    · have hk : k = k' + 1 := by omega
      subst hk
      exact le_rfl

theorem milnorAdmissibleEntry_pos_of_max {r : ℕ+ →₀ ℕ} (hr : r ≠ 0) :
    0 < milnorAdmissibleEntry r (milnorMaxIndex r) := by
  obtain ⟨p, hp, hpv⟩ := exists_mem_support_eq_milnorMaxIndex hr
  unfold milnorAdmissibleEntry
  rw [Finsupp.sum]
  have hterm : 0 < (if milnorMaxIndex r ≤ (p : ℕ)
      then r p * 2 ^ ((p : ℕ) - milnorMaxIndex r) else 0) := by
    rw [if_pos (by omega : milnorMaxIndex r ≤ (p : ℕ))]
    have hp0 : 0 < r p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    rw [show (p : ℕ) - milnorMaxIndex r = 0 by omega]
    simpa using hp0
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun a : ℕ+ => if milnorMaxIndex r ≤ (a : ℕ)
      then r a * 2 ^ ((a : ℕ) - milnorMaxIndex r) else 0) (fun _ _ => Nat.zero_le _) hp)

/-- **Milnor 1958, Lemma 8 at `p = 2`**: the inversion formula
`I_k = r_k + 2 I_{k+1}` for the admissible entries. -/
theorem milnorAdmissibleEntry_add_two_succ (r : ℕ+ →₀ ℕ) (p : ℕ+) :
    milnorAdmissibleEntry r (p : ℕ) = r p + 2 * milnorAdmissibleEntry r ((p : ℕ) + 1) := by
  unfold milnorAdmissibleEntry
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  have hterm : ∀ i ∈ r.support,
      (if (p : ℕ) ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (p : ℕ)) else 0)
        = (if i = p then r p else 0)
            + 2 * (if (p : ℕ) + 1 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - ((p : ℕ) + 1)) else 0) := by
    intro i _
    by_cases hip : i = p
    · subst hip
      simp
    · by_cases h : (p : ℕ) + 1 ≤ (i : ℕ)
      · have h1 : (p : ℕ) ≤ (i : ℕ) := by omega
        have h2 : (i : ℕ) - (p : ℕ) = ((i : ℕ) - ((p : ℕ) + 1)) + 1 := by omega
        rw [if_pos h1, if_neg (show ¬ (i = p) from hip), if_pos h, h2, pow_succ']
        ring
      · have hip' : (i : ℕ) ≠ (p : ℕ) := fun he => hip (Subtype.ext he)
        have h3 : ¬ (p : ℕ) ≤ (i : ℕ) := by omega
        simp [h3, hip, h]
  have hs : (∑ i ∈ r.support,
      (if (p : ℕ) ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (p : ℕ)) else 0))
      = ∑ i ∈ r.support, ((if i = p then r p else 0)
          + 2 * (if (p : ℕ) + 1 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - ((p : ℕ) + 1)) else 0)) :=
    Finset.sum_congr rfl hterm
  rw [hs, Finset.sum_add_distrib]
  by_cases hmem : p ∈ r.support
  · rw [Finset.sum_ite_eq' r.support p (fun _ => r p)]
    simp [hmem]
  · have h0 : r p = 0 := Finsupp.not_mem_support_iff.mp hmem
    rw [Finset.sum_ite_eq' r.support p (fun _ => r p)]
    simp [hmem, h0]

private theorem milnorAdmissibleEntry_add (r s : ℕ+ →₀ ℕ) (j : ℕ) :
    milnorAdmissibleEntry (r + s) j = milnorAdmissibleEntry r j + milnorAdmissibleEntry s j := by
  unfold milnorAdmissibleEntry
  refine Finsupp.sum_add_index (fun a _ => ?_) (fun a _ b₁ b₂ => ?_)
  · simp
  · by_cases h : j ≤ (a : ℕ)
    · simp [h]; ring
    · simp [h]

private theorem milnorAdmissibleEntry_sum {ι : Type*} (s : Finset ι)
    (f : ι → (ℕ+ →₀ ℕ)) (j : ℕ) :
    milnorAdmissibleEntry (∑ i ∈ s, f i) j = ∑ i ∈ s, milnorAdmissibleEntry (f i) j := by
  classical
  induction s using Finset.induction with
  | empty => simp [milnorAdmissibleEntry]
  | @insert a s h ih =>
    rw [Finset.sum_insert h, milnorAdmissibleEntry_add, ih, Finset.sum_insert h]

private theorem milnorAdmissibleEntry_single (p : ℕ+) (c : ℕ) (j : ℕ) :
    milnorAdmissibleEntry (Finsupp.single p c) j =
      if j ≤ (p : ℕ) then c * 2 ^ ((p : ℕ) - j) else 0 := by
  unfold milnorAdmissibleEntry
  refine Finsupp.sum_single_index ?_
  simp

/-! ### The admissible sequence `I(R)` -/

theorem milnorAdmissibleSeq_length (r : ℕ+ →₀ ℕ) :
    (milnorAdmissibleSeq r).length = milnorMaxIndex r := by
  simp [milnorAdmissibleSeq]

theorem milnorAdmissibleSeq_nth (r : ℕ+ →₀ ℕ) (k : ℕ) :
    nth (milnorAdmissibleSeq r) k = milnorAdmissibleEntry r (k + 1) := by
  by_cases hk : k < milnorMaxIndex r
  · rw [milnorAdmissibleSeq]
    exact nth_map_range _ _ _ hk
  · rw [nth_eq_zero_of_length_le (by rw [milnorAdmissibleSeq_length]; omega),
      milnorAdmissibleEntry_eq_zero_of_lt (show milnorMaxIndex r < k + 1 by omega)]

private theorem sum_map_range (g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

theorem milnorAdmissibleSeq_sum_eq (r : ℕ+ →₀ ℕ) :
    (milnorAdmissibleSeq r).sum
      = ∑ k ∈ Finset.range (milnorMaxIndex r), milnorAdmissibleEntry r (k + 1) := by
  rw [milnorAdmissibleSeq, sum_map_range]

private theorem telescoping (a v : ℕ) :
    (∑ k ∈ Finset.range v, a * 2 ^ (v - (k + 1))) + a = a * 2 ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ]
    have hterm : a * 2 ^ (v + 1 - (v + 1)) = a := by simp
    rw [hterm]
    have h1 : ∀ k ∈ Finset.range v, a * 2 ^ (v + 1 - (k + 1)) = 2 * (a * 2 ^ (v - (k + 1))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h2 : v + 1 - (k + 1) = (v - (k + 1)) + 1 := by omega
      rw [h2, pow_succ']
      ring
    have hs : (∑ k ∈ Finset.range v, a * 2 ^ (v + 1 - (k + 1)))
        = ∑ k ∈ Finset.range v, 2 * (a * 2 ^ (v - (k + 1))) := Finset.sum_congr rfl h1
    rw [hs, ← Finset.mul_sum]
    have h3 : a * (2 * 2 ^ v) = 2 * (a * 2 ^ v) := by ring
    rw [pow_succ', h3]
    omega

private theorem inner_sum (a v m : ℕ) (hvm : v ≤ m) :
    (∑ k ∈ Finset.range m, (if k + 1 ≤ v then a * 2 ^ (v - (k + 1)) else 0)) + a
      = a * 2 ^ v := by
  have step1 : ∑ k ∈ Finset.range m, (if k + 1 ≤ v then a * 2 ^ (v - (k + 1)) else 0)
      = ∑ k ∈ Finset.range v, (if k + 1 ≤ v then a * 2 ^ (v - (k + 1)) else 0) := by
    refine (Finset.sum_subset (Finset.range_subset.2 hvm) ?_).symm
    intro x _ hx'
    rw [if_neg]
    rw [Finset.mem_range] at hx'
    omega
  have step2 : ∑ k ∈ Finset.range v, (if k + 1 ≤ v then a * 2 ^ (v - (k + 1)) else 0)
      = ∑ k ∈ Finset.range v, a * 2 ^ (v - (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos]
    rw [Finset.mem_range] at hk
    omega
  rw [step1, step2]
  exact telescoping a v

/-- **Milnor 1958, Lemma 8**: the total degree of `I(R)` equals the weighted degree of `R`. -/
theorem milnorAdmissibleSeq_sum (r : ℕ+ →₀ ℕ) :
    (milnorAdmissibleSeq r).sum = milnorExponentDeg r := by
  have hinner : ∀ i ∈ r.support,
      (∑ k ∈ Finset.range (milnorMaxIndex r),
          (if k + 1 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (k + 1)) else 0)) + r i
        = r i * 2 ^ (i : ℕ) := by
    intro i hi
    have him : (i : ℕ) ≤ milnorMaxIndex r := by
      unfold milnorMaxIndex
      exact Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hi
    exact inner_sum (r i) (i : ℕ) (milnorMaxIndex r) him
  have hstep1 : (milnorAdmissibleSeq r).sum
      = ∑ k ∈ Finset.range (milnorMaxIndex r), ∑ i ∈ r.support,
          (if k + 1 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (k + 1)) else 0) := by
    rw [milnorAdmissibleSeq_sum_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold milnorAdmissibleEntry
    rw [Finsupp.sum]
  have hstep2 : (milnorAdmissibleSeq r).sum
      = ∑ i ∈ r.support, ∑ k ∈ Finset.range (milnorMaxIndex r),
          (if k + 1 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (k + 1)) else 0) := by
    rw [hstep1, Finset.sum_comm]
  have h1 : (milnorAdmissibleSeq r).sum + ∑ i ∈ r.support, r i
      = ∑ i ∈ r.support, r i * 2 ^ (i : ℕ) := by
    rw [hstep2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hinner i hi
  have h2 : milnorExponentDeg r + ∑ i ∈ r.support, r i
      = ∑ i ∈ r.support, r i * 2 ^ (i : ℕ) := by
    unfold milnorExponentDeg
    rw [Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1pow : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_two_pow
    show r i * milnorVarDeg i + r i = r i * 2 ^ (i : ℕ)
    have key : r i * (2 ^ (i : ℕ) - 1) + r i = r i * 2 ^ (i : ℕ) := by
      calc r i * (2 ^ (i : ℕ) - 1) + r i = r i * (2 ^ (i : ℕ) - 1) + r i * 1 := by
            rw [Nat.mul_one]
        _ = r i * ((2 ^ (i : ℕ) - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = r i * 2 ^ (i : ℕ) := by rw [Nat.sub_add_cancel h1pow]
    unfold milnorVarDeg
    exact key
  rw [← h2] at h1
  omega

/-- **Milnor 1958, Lemma 8**: `I(R)` is admissible. -/
theorem milnorAdmissibleSeq_admissible (r : ℕ+ →₀ ℕ) : IsAdmissible (milnorAdmissibleSeq r) := by
  by_cases hr : r = 0
  · subst hr
    simp [milnorAdmissibleSeq, milnorMaxIndex, IsAdmissible]
  rw [milnorAdmissibleSeq]
  refine isAdmissible_of_nth _ ?_ ?_
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hk
    have h1 : 0 < milnorAdmissibleEntry r (milnorMaxIndex r) := milnorAdmissibleEntry_pos_of_max hr
    have h2 : milnorAdmissibleEntry r (milnorMaxIndex r) ≤ milnorAdmissibleEntry r (k + 1) :=
      milnorAdmissibleEntry_anti r (k + 1) (milnorMaxIndex r) (by omega)
    omega
  · intro k hk
    have hlen : ((List.range (milnorMaxIndex r)).map
        (fun j => milnorAdmissibleEntry r (j + 1))).length = milnorMaxIndex r := by simp
    rw [hlen] at hk
    have e1 : nth ((List.range (milnorMaxIndex r)).map (fun j => milnorAdmissibleEntry r (j + 1)))
        (k + 1) = milnorAdmissibleEntry r (k + 1 + 1) := nth_map_range _ _ _ (by omega)
    have e2 : nth ((List.range (milnorMaxIndex r)).map (fun j => milnorAdmissibleEntry r (j + 1)))
        k = milnorAdmissibleEntry r (k + 1) := nth_map_range _ _ _ (by omega)
    rw [e1, e2]
    exact two_mul_milnorAdmissibleEntry_le r (k + 1)

/-- **Milnor 1958, Lemma 8**: distinct Milnor exponents give distinct admissible sequences. -/
theorem milnorAdmissibleSeq_injective : Function.Injective milnorAdmissibleSeq := by
  intro r s h
  have hlen : milnorMaxIndex r = milnorMaxIndex s := by
    have h1 := congrArg List.length h
    rw [milnorAdmissibleSeq_length, milnorAdmissibleSeq_length] at h1
    exact h1
  have hnth : ∀ k : ℕ, milnorAdmissibleEntry r (k + 1) = milnorAdmissibleEntry s (k + 1) := by
    intro k
    have h1 : nth (milnorAdmissibleSeq r) k = nth (milnorAdmissibleSeq s) k := by rw [h]
    rw [milnorAdmissibleSeq_nth, milnorAdmissibleSeq_nth] at h1
    exact h1
  have hentry : ∀ k : ℕ, 1 ≤ k → milnorAdmissibleEntry r k = milnorAdmissibleEntry s k := by
    intro k hk
    have h1 := hnth (k - 1)
    rw [Nat.sub_add_cancel hk] at h1
    exact h1
  ext p
  by_cases hp : (p : ℕ) ≤ milnorMaxIndex r
  · have e1 := hentry (p : ℕ) p.2
    have e2 : milnorAdmissibleEntry r ((p : ℕ) + 1) = milnorAdmissibleEntry s ((p : ℕ) + 1) := by
      by_cases hle : (p : ℕ) + 1 ≤ milnorMaxIndex r
      · exact hentry _ (by omega)
      · rw [milnorAdmissibleEntry_eq_zero_of_lt (show milnorMaxIndex r < (p : ℕ) + 1 by omega),
          milnorAdmissibleEntry_eq_zero_of_lt (show milnorMaxIndex s < (p : ℕ) + 1 by omega)]
    have q1 := milnorAdmissibleEntry_add_two_succ r p
    have q2 := milnorAdmissibleEntry_add_two_succ s p
    rw [e1, e2] at q1
    omega
  · rw [apply_eq_zero_of_lt_milnorMaxIndex (p := p) (show milnorMaxIndex r < (p : ℕ) by omega),
      apply_eq_zero_of_lt_milnorMaxIndex (p := p) (show milnorMaxIndex s < (p : ℕ) by omega)]

/-! ### The inverse construction `R(I)` -/

/-- The Milnor exponent attached to a sequence `I`: `r_k = I_k - 2 I_{k+1}`
(Milnor 1958, Lemma 8 and Appendix 1). -/
noncomputable def invSeq (I : List ℕ) : ℕ+ →₀ ℕ :=
  ∑ k ∈ Finset.range I.length,
    Finsupp.single (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) (nth I k - 2 * nth I (k + 1))

theorem invSeq_apply (I : List ℕ) (j : ℕ) :
    invSeq I ⟨j + 1, Nat.succ_pos j⟩
      = if j < I.length then nth I j - 2 * nth I (j + 1) else 0 := by
  unfold invSeq
  rw [Finsupp.finset_sum_apply]
  have hterm : ∀ k ∈ Finset.range I.length,
      (Finsupp.single (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) (nth I k - 2 * nth I (k + 1)))
          ⟨j + 1, Nat.succ_pos j⟩
        = if k = j then nth I j - 2 * nth I (j + 1) else 0 := by
    intro k _
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨j + 1, Nat.succ_pos j⟩ := by
        intro he
        have hval : (k : ℕ) + 1 = (j : ℕ) + 1 := congrArg Subtype.val he
        exact hkj (by omega)
      rw [Finsupp.single_apply, if_neg hne, if_neg hkj]
  have hs : (∑ k ∈ Finset.range I.length,
      (Finsupp.single (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) (nth I k - 2 * nth I (k + 1)))
        ⟨j + 1, Nat.succ_pos j⟩)
      = ∑ k ∈ Finset.range I.length, (if k = j then nth I j - 2 * nth I (j + 1) else 0) :=
    Finset.sum_congr rfl hterm
  have hfinal : (∑ k ∈ Finset.range I.length,
      (Finsupp.single (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) (nth I k - 2 * nth I (k + 1)))
        ⟨j + 1, Nat.succ_pos j⟩)
      = if j < I.length then nth I j - 2 * nth I (j + 1) else 0 := by
    rw [hs, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  exact hfinal

private theorem telescoping3 (f : ℕ → ℕ) (hf : ∀ u, 2 * f (u + 1) ≤ f u) :
    ∀ (L k : ℕ), k ≤ L →
      (∑ k' ∈ Finset.range L, (if k ≤ k' then (f k' - 2 * f (k' + 1)) * 2 ^ (k' - k) else 0))
        + f L * 2 ^ (L - k) = f k := by
  intro L
  induction L with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  | succ L ih =>
    intro k hk
    by_cases hkle : k ≤ L
    · rw [Finset.sum_range_succ, if_pos hkle]
      have ih' := ih k hkle
      have hsub : (f L - 2 * f (L + 1)) * 2 ^ (L - k)
          = f L * 2 ^ (L - k) - 2 * (f (L + 1) * 2 ^ (L - k)) := by
        rw [Nat.sub_mul]
        have heq : 2 * f (L + 1) * 2 ^ (L - k) = 2 * (f (L + 1) * 2 ^ (L - k)) := by ring
        rw [heq]
      have hpow : f (L + 1) * 2 ^ (L + 1 - k) = 2 * (f (L + 1) * 2 ^ (L - k)) := by
        have h1 : L + 1 - k = (L - k) + 1 := by omega
        rw [h1, pow_succ']
        ring
      have hle0 : 2 * f (L + 1) * 2 ^ (L - k) ≤ f L * 2 ^ (L - k) :=
        Nat.mul_le_mul_right (2 ^ (L - k)) (hf L)
      have hle : 2 * (f (L + 1) * 2 ^ (L - k)) ≤ f L * 2 ^ (L - k) := by
        have heq : 2 * (f (L + 1) * 2 ^ (L - k)) = 2 * f (L + 1) * 2 ^ (L - k) := by ring
        rw [heq]
        exact hle0
      rw [hsub, hpow]
      omega
    · have hkL : k = L + 1 := by omega
      subst hkL
      have hzero : ∀ k' ∈ Finset.range (L + 1),
          (if L + 1 ≤ k' then (f k' - 2 * f (k' + 1)) * 2 ^ (k' - (L + 1)) else 0) = 0 := by
        intro k' hk'
        rw [if_neg]
        rw [Finset.mem_range] at hk'
        omega
      rw [Finset.sum_eq_zero hzero]
      simp

theorem milnorAdmissibleEntry_invSeq {I : List ℕ}
    (hpair : ∀ k, k + 1 < I.length → 2 * nth I (k + 1) ≤ nth I k) (k : ℕ) :
    milnorAdmissibleEntry (invSeq I) (k + 1) = nth I k := by
  have hf : ∀ u, 2 * nth I (u + 1) ≤ nth I u := by
    intro u
    by_cases hu : u + 1 < I.length
    · exact hpair u hu
    · have hz : nth I (u + 1) = 0 := nth_eq_zero_of_length_le (by omega)
      rw [hz]
      omega
  have hstep1 : milnorAdmissibleEntry (invSeq I) (k + 1)
      = ∑ k' ∈ Finset.range I.length,
          (if k + 1 ≤ ((⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) : ℕ)
            then (nth I k' - 2 * nth I (k' + 1))
              * 2 ^ (((⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) : ℕ) - (k + 1))
            else 0) := by
    unfold invSeq
    rw [milnorAdmissibleEntry_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    exact milnorAdmissibleEntry_single _ _ _
  have hstep2 : ∀ k' ∈ Finset.range I.length,
      (if k + 1 ≤ ((⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) : ℕ)
        then (nth I k' - 2 * nth I (k' + 1))
          * 2 ^ (((⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) : ℕ) - (k + 1))
        else 0)
        = (if k ≤ k' then (nth I k' - 2 * nth I (k' + 1)) * 2 ^ (k' - k) else 0) := by
    intro k' _
    show (if k + 1 ≤ k' + 1 then (nth I k' - 2 * nth I (k' + 1)) * 2 ^ (k' + 1 - (k + 1)) else 0)
        = _
    by_cases h : k ≤ k'
    · rw [if_pos (by omega : k + 1 ≤ k' + 1), if_pos h]
      congr 2
      omega
    · rw [if_neg (by omega : ¬ (k + 1 ≤ k' + 1)), if_neg h]
  have hs : (∑ k' ∈ Finset.range I.length,
      (if k + 1 ≤ ((⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) : ℕ)
        then (nth I k' - 2 * nth I (k' + 1))
          * 2 ^ (((⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) : ℕ) - (k + 1))
        else 0))
      = ∑ k' ∈ Finset.range I.length,
          (if k ≤ k' then (nth I k' - 2 * nth I (k' + 1)) * 2 ^ (k' - k) else 0) :=
    Finset.sum_congr rfl hstep2
  rw [hstep1, hs]
  by_cases hk : k ≤ I.length
  · have h := telescoping3 (nth I) hf I.length k hk
    rw [nth_eq_zero_of_length_le (Nat.le_refl I.length)] at h
    simpa using h
  · have hzero : ∀ k' ∈ Finset.range I.length,
        (if k ≤ k' then (nth I k' - 2 * nth I (k' + 1)) * 2 ^ (k' - k) else 0) = 0 := by
      intro k' hk'
      rw [if_neg]
      rw [Finset.mem_range] at hk'
      omega
    rw [Finset.sum_eq_zero hzero]
    exact (nth_eq_zero_of_length_le (by omega)).symm

theorem milnorMaxIndex_invSeq {I : List ℕ} (hpos : ∀ x ∈ I, 0 < x) :
    milnorMaxIndex (invSeq I) = I.length := by
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro p hp
    by_contra hgt
    have h1 : I.length < (p : ℕ) := by omega
    have h2 : invSeq I p = 0 := by
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (p : ℕ) = j + 1 := ⟨(p : ℕ) - 1, by have := p.2; omega⟩
      have hp' : p = ⟨j + 1, Nat.succ_pos j⟩ := by
        apply Subtype.ext
        show (p : ℕ) = j + 1
        omega
      rw [hp', invSeq_apply, if_neg (by omega)]
    exact (Finsupp.mem_support_iff.mp hp) h2
  · by_cases hnil : I = []
    · subst hnil
      simp [milnorMaxIndex]
    · have hlen : 0 < I.length := List.length_pos.mpr hnil
      have hlast : 0 < nth I (I.length - 1) := nth_pos_of_mem hpos (by omega)
      have hmem : (⟨I.length, hlen⟩ : ℕ+) ∈ (invSeq I).support := by
        apply Finsupp.mem_support_iff.mpr
        have hp : (⟨I.length, hlen⟩ : ℕ+)
            = ⟨(I.length - 1) + 1, Nat.succ_pos (I.length - 1)⟩ := by
          apply Subtype.ext
          show (I.length : ℕ) = (I.length - 1) + 1
          omega
        rw [hp]
        have hval := invSeq_apply I (I.length - 1)
        rw [if_pos (by omega : (I.length - 1) < I.length)] at hval
        have hz : nth I ((I.length - 1) + 1) = 0 := by
          rw [show (I.length - 1) + 1 = I.length by omega]
          exact nth_eq_zero_of_length_le (Nat.le_refl I.length)
        rw [hz] at hval
        omega
      have hle : (I.length : ℕ) ≤ milnorMaxIndex (invSeq I) := by
        unfold milnorMaxIndex
        exact Finset.le_sup (f := fun p : ℕ+ => (p : ℕ)) hmem
      exact hle

/-- **Milnor 1958, Lemma 8 and Appendix 1**: every admissible sequence of degree `n` is
`I(R)` for a Milnor exponent `R` of weighted degree `n`. -/
theorem milnorAdmissibleSeq_surjective {n : ℕ} (I : AdmissibleSeq n) :
    ∃ r : ℕ+ →₀ ℕ, milnorExponentDeg r = n ∧ milnorAdmissibleSeq r = I.1 := by
  obtain ⟨hI, hsum⟩ := I.2
  obtain ⟨hpos, hpair⟩ := (isAdmissible_iff_nth).mp hI
  have hseq : milnorAdmissibleSeq (invSeq I.1) = I.1 := by
    rw [milnorAdmissibleSeq, milnorMaxIndex_invSeq hpos]
    have h1 : (List.range I.1.length).map (fun k => milnorAdmissibleEntry (invSeq I.1) (k + 1))
        = (List.range I.1.length).map (fun k => nth I.1 k) :=
      List.map_congr_left fun k _ => milnorAdmissibleEntry_invSeq hpair k
    rw [h1, map_range_nth]
  refine ⟨invSeq I.1, ?_, hseq⟩
  rw [← milnorAdmissibleSeq_sum, hseq]
  exact hsum

/-! ### Finite type of `A_n` -/

/-- The set of admissible sequences of degree `n` is finite: it is the image of the finite set of
Milnor exponents of weighted degree `n` under the correspondence `R ↦ I(R)`. -/
theorem finite_admissibleSeq (n : ℕ) : Finite (AdmissibleSeq n) := by
  haveI : Finite { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } := finite_milnorExponentDeg n
  refine Finite.of_surjective
    (fun r : { r : ℕ+ →₀ ℕ // milnorExponentDeg r = n } =>
      (⟨milnorAdmissibleSeq r.1, milnorAdmissibleSeq_admissible r.1,
        by rw [milnorAdmissibleSeq_sum r.1]; exact r.2⟩ : AdmissibleSeq n)) ?_
  intro I
  obtain ⟨r, hr, hseq⟩ := milnorAdmissibleSeq_surjective I
  exact ⟨⟨r, hr⟩, Subtype.ext hseq⟩

/-- **Finite type of `A_n`** (Adams 1960, §2.4, p. 42): the degree pieces of the Steenrod algebra
are finite-dimensional over `ZMod 2`, being spanned by the admissible monomials `Sq^I`
(`steenrod_admissible_span`) indexed by the finite set `AdmissibleSeq n`. -/
theorem steenrodDegreePiece_finite (n : ℕ) : Module.Finite (ZMod 2) (steenrodDegreePiece n) := by
  classical
  haveI : Finite (AdmissibleSeq n) := finite_admissibleSeq n
  haveI : Fintype (AdmissibleSeq n) := Fintype.ofFinite _
  let v : AdmissibleSeq n → steenrodDegreePiece n := fun I =>
    ⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ :=
    HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan.steenrod_admissible_span n
  rw [Module.finite_def]
  refine ⟨Finset.univ.image v, ?_⟩
  simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan

/-! ### Main statements of card `M1D1` -/

/-- Card `M1D1` (Adams 1960, §2.4; Milnor 1958, Theorem 2 at `p = 2`): the degree pieces of `A`
and `A*` are finite-dimensional over `ZMod 2`, and the degree-`n` Milnor monomials form a basis
of `A*_n`. -/
theorem milnor_degree_finite : MilnorDegreeFinite where
  steenrodFinite := steenrodDegreePiece_finite
  milnorFinite := milnorDegreePiece_finite
  monomial_mem := milnorMonomial_mem
  monomial_span := milnorDegreePiece_eq_span
  monomial_indep := milnorMonomial_linearIndependent

/-- Card `M1D1` (Milnor 1958, Lemma 8 at `p = 2`; Adams 1960, Theorem 2.4.1): the
correspondence `R ↦ I(R)` between Milnor exponents and admissible sequences. -/
theorem milnor_admissible_correspondence : MilnorAdmissibleCorrespondence where
  admissible := milnorAdmissibleSeq_admissible
  sum_deg := milnorAdmissibleSeq_sum
  injective := milnorAdmissibleSeq_injective
  hits_admissible := fun _ I => milnorAdmissibleSeq_surjective I

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType
