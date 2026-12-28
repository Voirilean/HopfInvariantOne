import HopfInvariantOne.Specs.MayFiltration
import HopfInvariantOne.Impl.ExtCobar.MayDescent.Infra
import Mathlib.Data.List.Permutation

set_option maxHeartbeats 800000

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.ExtCobar.MayDescent.Main

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.MayFiltration
open HopfInvariantOne.Impl.ExtCobar.MayDescent.Infra

/-! ### Bridge between the spec's `bitPopcount` and the helper `popcount` -/

lemma bitPopcount_eq_popcount : ∀ n : ℕ, bitPopcount n = popcount n
  | 0 => by simp [bitPopcount, popcount]
  | n + 1 => by
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      rw [bitPopcount, dif_neg hne, popcount]
      exact congrArg ((n + 1) % 2 + ·) (bitPopcount_eq_popcount ((n + 1) / 2))

lemma mayWt_eq_mayWeightMon (e : ℕ+ →₀ ℕ) : mayWt e = mayWeightMon e := by
  unfold mayWt mayWeightMon
  apply Finsupp.sum_congr
  intro n hn
  rw [bitPopcount_eq_popcount (e n)]

lemma MayDescent_mayWeightMon_eq (e : ℕ+ →₀ ℕ) : mayWeightMon e = mayWt e :=
  (mayWt_eq_mayWeightMon e).symm

/-! ### Weights of monomials and generators -/

lemma mayWt_monOfBitSet (S : Finset (ℕ+ × ℕ)) :
    mayWt (monOfBitSet S) = ∑ p ∈ S, (2 * (p.1 : ℕ) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monOfBitSet, mayWt_zero]
  | @insert p S hp ih =>
      have hsum : monOfBitSet (insert p S) =
          Finsupp.single p.1 (2 ^ p.2) + monOfBitSet S := by
        unfold monOfBitSet
        rw [Finset.sum_insert hp]
      rw [hsum, Finset.sum_insert hp]
      have hdisj : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2)))
          (monBitSet (monOfBitSet S)) := by
        rw [monBitSet_single_two_pow, monBitSet_monOfBitSet]
        exact Finset.disjoint_singleton_left.mpr hp
      rw [(mayWt_add_eq_iff _ _).mpr hdisj, mayWt_single_two_pow, ih]

lemma monDeg_monOfBitSet (S : Finset (ℕ+ × ℕ)) :
    monDeg (monOfBitSet S) = ∑ p ∈ S, (2 ^ (p.1 : ℕ) - 1) * 2 ^ p.2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monOfBitSet, monDeg_zero]
  | @insert p S hp ih =>
      have hsum : monOfBitSet (insert p S) =
          Finsupp.single p.1 (2 ^ p.2) + monOfBitSet S := by
        unfold monOfBitSet
        rw [Finset.sum_insert hp]
      rw [hsum, Finset.sum_insert hp, monDeg_add, monDeg_single, ih]
      ring

@[simp] lemma mayWt_genAug (p : ℕ+ × ℕ) : mayWt (genMon p) = 2 * (p.1 : ℕ) - 1 :=
  mayWt_genMon p

@[simp] lemma mayWeightMon_genMon (p : ℕ+ × ℕ) : mayWeightMon (genMon p) = 2 * (p.1 : ℕ) - 1 := by
  rw [← mayWt_eq_mayWeightMon]
  exact mayWt_genMon p

@[simp] lemma monDeg_genAug' (p : ℕ+ × ℕ) :
    monDeg (genMon p) = 2 ^ p.2 * (2 ^ (p.1 : ℕ) - 1) :=
  monDeg_genMon p

@[simp] lemma mayGenDeg_eq_monDeg_genMon (p : MayGen) :
    mayGenDeg p = monDeg (genMon p) := by
  change (2 ^ (p.1 : ℕ) - 1) * 2 ^ p.2 = monDeg (genMon p)
  rw [monDeg_genMon, mul_comm]

@[simp] lemma mayGenWeight_eq_mayWt_genMon (p : MayGen) :
    mayGenWeight p = mayWt (genMon p) := by
  change 2 * (p.1 : ℕ) - 1 = mayWt (genMon p)
  rw [mayWt_genMon]

@[simp] lemma mayWeightPair_sym2 (g₁ g₂ : MayGen) :
    mayWeightPair s(g₁, g₂) = mayWt (genMon g₁) + mayWt (genMon g₂) := by
  rw [mayWeightPair, Sym2.lift_mk]
  change (2 * (g₁.1 : ℕ) - 1) + (2 * (g₂.1 : ℕ) - 1) = _
  rw [mayWt_genMon, mayWt_genMon]

@[simp] lemma mayDegPair_sym2 (g₁ g₂ : MayGen) :
    mayDegPair s(g₁, g₂) = monDeg (genMon g₁) + monDeg (genMon g₂) := by
  rw [mayDegPair, Sym2.lift_mk]
  change (2 ^ (g₁.1 : ℕ) - 1) * 2 ^ g₁.2 + (2 ^ (g₂.1 : ℕ) - 1) * 2 ^ g₂.2 = _
  rw [monDeg_genMon, monDeg_genMon]
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

/-! ### Coefficient characterization of the May filtration on `CobarTerm 2` -/

lemma coeff2_eq_zero_of_mayFiltAug {pa : ℕ} {a : milnorAugIdeal}
    (ha : a ∈ mayFiltAug pa) {e : ℕ+ →₀ ℕ} (he : coeffAug e a ≠ 0) :
    mayWt e ≤ pa := by
  have he' : MvPolynomial.coeff e a.1 ≠ 0 := he
  have hmem : e ∈ a.1.support := (MvPolynomial.mem_support_iff).mpr he'
  have hle := ha e hmem
  rwa [mayWt_eq_mayWeightMon]

lemma mem_mayFiltTerm2_iff (q : ℕ) (w : CobarTerm 2) :
    w ∈ mayFiltTerm2 q ↔
      ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ > q → coeff2 e₁ e₂ w = 0 := by
  constructor
  · intro hw
    let Q : Submodule (ZMod 2) (CobarTerm 2) :=
      { carrier := {x | ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ > q → coeff2 e₁ e₂ x = 0}
        zero_mem' := by intro e₁ e₂ _; simp
        add_mem' := by
          intro x y hx hy e₁ e₂ hgt
          rw [map_add, hx e₁ e₂ hgt, hy e₁ e₂ hgt, add_zero]
        smul_mem' := by
          intro c x hx e₁ e₂ hgt
          rw [map_smul, hx e₁ e₂ hgt, smul_zero] }
    have hsub : mayFiltTerm2 q ≤ Q := by
      rw [mayFiltTerm2]
      apply Submodule.span_le.mpr
      rintro z ⟨a, b, pa, pb, hsum, ha, hb, rfl⟩ e₁ e₂ hgt
      change coeff2 e₁ e₂ (bar2 a b) = 0
      rw [coeff2_bar2]
      by_contra hne
      have hne1 : coeffAug e₁ a ≠ 0 := fun h1 => hne (by rw [h1, zero_mul])
      have hne2 : coeffAug e₂ b ≠ 0 := fun h2 => hne (by rw [h2, mul_zero])
      have h1 := coeff2_eq_zero_of_mayFiltAug ha hne1
      have h2 := coeff2_eq_zero_of_mayFiltAug hb hne2
      omega
    exact hsub hw
  · intro h
    obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
    rw [hw]
    refine Submodule.sum_mem _ (fun p hp => ?_)
    have hne := hs_ne p hp
    have hle : mayWt p.1 + mayWt p.2 ≤ q := by
      by_contra hgt
      push_neg at hgt
      have h0 := h p.1 p.2 (by omega)
      have hc := coeff2_sum_monAug0 s hs_ne p.1 p.2
      rw [hw, hc] at h0
      have hp' : (p.1, p.2) ∈ s := by simpa using hp
      rw [if_pos hp'] at h0
      exact one_ne_zero h0
    have hmon_mem : ∀ e : ℕ+ →₀ ℕ, e ≠ 0 → monAug0 e ∈ mayFiltAug (mayWt e) := by
      intro e he0 m hm
      rw [monAug0, dif_neg he0] at hm
      change m ∈ (MvPolynomial.monomial e (1 : ZMod 2)).support at hm
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero] at hm
      rw [Finset.mem_singleton.mp hm, mayWt_eq_mayWeightMon]
    exact Submodule.subset_span ⟨monAug0 p.1, monAug0 p.2, mayWt p.1, mayWt p.2,
      by omega, hmon_mem p.1 hne.1, hmon_mem p.2 hne.2, rfl⟩

/-! ### From the May filtration to `MayWtLe2` -/

lemma mayWtLe2_of_mem_mayFiltTerm2 {q W : ℕ} {w : CobarTerm 2}
    (hw : w ∈ mayFiltTerm2 q) (hq : q ≤ W) : MayWtLe2 W w := by
  intro e₁ e₂ hne
  have h0 := (mem_mayFiltTerm2_iff q w).mp hw e₁ e₂
  by_contra hgt
  push_neg at hgt
  exact hne (h0 (by omega))

/-! ### The weight-one generator `h_{1, r} = ξ₁^{2^r}` -/

def hGen (r : ℕ) : Gen := ((1 : ℕ+), r)

@[simp] lemma hGen_mayWt (r : ℕ) : mayWt (genMon (hGen r)) = 1 := by
  rw [mayWt_genMon]
  simp [hGen]

@[simp] lemma hGen_mayGenWeight (r : ℕ) : mayGenWeight (hGen r) = 1 := by
  change 2 * ((1 : ℕ+) : ℕ) - 1 = 1
  norm_num

lemma xiOnePowTwo_eq_genAug_hGen (k : ℕ) : xiOnePowTwo k = genAug (hGen k) := by
  apply Subtype.ext
  change xi 1 ^ (2 ^ k) = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)
  rw [xi_pow_eq_monomial 1 (2 ^ k), dif_neg one_ne_zero]
  rfl

lemma tripleCocycle_eq_bar3 (t : TripleIdx) :
    tripleCocycle t = bar3 (genAug (hGen t.1.2.2)) (genAug (hGen t.1.2.1)) (genAug (hGen t.1.1)) := by
  rw [tripleCocycle, xiOnePowTwo_eq_genAug_hGen, xiOnePowTwo_eq_genAug_hGen,
    xiOnePowTwo_eq_genAug_hGen]
  rfl

lemma coeff3_bar3_genAug (u v w x y z : Gen) :
    coeff3 (genMon x) (genMon y) (genMon z)
        (bar3 (genAug u) (genAug v) (genAug w)) =
      if x = u ∧ y = v ∧ z = w then 1 else 0 := by
  classical
  rw [coeff3_bar3]
  simp only [genAug,
    coeffAug_monAug (genMon x) (genMon u) (genMon_ne_zero u),
    coeffAug_monAug (genMon y) (genMon v) (genMon_ne_zero v),
    coeffAug_monAug (genMon z) (genMon w) (genMon_ne_zero w)]
  have hiff : ∀ a b : Gen, genMon a = genMon b ↔ b = a :=
    fun a b => ⟨fun h => (genMon_inj h).symm, fun h => by rw [h]⟩
  by_cases h1 : x = u <;> by_cases h2 : y = v <;> by_cases h3 : z = w <;>
    simp [h1, h2, h3, hiff]

lemma pi3_target (x y z : Gen) (t : TripleIdx) :
    pi3 x y z (tripleCocycle t) =
      if (hGen t.1.2.2, hGen t.1.2.1, hGen t.1.1) ∈ permSet x y z then 1 else 0 := by
  classical
  unfold pi3
  have hterm : ∀ p ∈ permSet x y z,
      coeff3 (genMon p.1) (genMon p.2.1) (genMon p.2.2) (tripleCocycle t) =
        if p = (hGen t.1.2.2, hGen t.1.2.1, hGen t.1.1) then 1 else 0 := by
    intro p hp
    rw [tripleCocycle_eq_bar3, coeff3_bar3_genAug]
    by_cases h : p = (hGen t.1.2.2, hGen t.1.2.1, hGen t.1.1)
    · subst h; simp
    · rw [if_neg h]
      by_cases hc : p.1 = hGen t.1.2.2 ∧ p.2.1 = hGen t.1.2.1 ∧ p.2.2 = hGen t.1.1
      · exfalso; apply h; rcases hc with ⟨a,b,c⟩; exact Prod.ext a (Prod.ext b c)
      · rw [if_neg hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

lemma no_coboundary_le3_aux (t : TripleIdx) (w : CobarTerm 2)
    (hw : w ∈ mayFiltTerm2 3) (hdiff : cobarDiff 2 w = tripleCocycle t) : False := by
  have hW : MayWtLe2 3 w := mayWtLe2_of_mem_mayFiltTerm2 hw (le_refl 3)
  let p := hGen t.1.2.2
  let q := hGen t.1.2.1
  let r := hGen t.1.1
  have hzero : pi3 p q r (cobarDiff 2 w) = 0 := by
    apply pi3_cobarDiff2_sameWt_eq_zero
    simpa [p, q, r] using hW
  rw [hdiff] at hzero
  rw [pi3_target] at hzero
  have hmem : (hGen t.1.2.2, hGen t.1.2.1, hGen t.1.1) ∈ permSet p q r := by
    simp [permSet, p, q, r]
  rw [if_pos hmem] at hzero
  exact one_ne_zero hzero

/-! ### The symmetrized singleton-pair map `CobarTerm 2 → MayE1_2` -/

lemma exists_eq_bar1 (u : CobarTerm 1) : ∃ a : milnorAugIdeal, u = bar1 a := by
  refine ⟨(TensorProduct.lid (ZMod 2) milnorAugIdeal) u, ?_⟩
  have h : bar1 ((TensorProduct.lid (ZMod 2) milnorAugIdeal) u) = u := by
    change (TensorProduct.lid (ZMod 2) milnorAugIdeal).symm
      ((TensorProduct.lid (ZMod 2) milnorAugIdeal) u) = u
    exact LinearEquiv.symm_apply_apply _ u
  exact h.symm

lemma coeff1_bar1_eq (e : ℕ+ →₀ ℕ) (a : milnorAugIdeal) :
    coeff1 e (bar1 a) = coeffAug e a :=
  coeff1_bar1 e a

/-! #### Support of `symPairAll` -/

noncomputable def isSingleDigit (e : ℕ+ →₀ ℕ) : Prop := ∃ g : Gen, monBitSet e = {g}

noncomputable def singleDigitOf (e : ℕ+ →₀ ℕ) (h : isSingleDigit e) : Gen :=
  Classical.choose h

lemma singleDigitOf_spec {e : ℕ+ →₀ ℕ} (h : isSingleDigit e) :
    monBitSet e = {singleDigitOf e h} :=
  Classical.choose_spec h

noncomputable def supp2 (w : CobarTerm 2) : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :=
  Classical.choose (cobarTerm2_eq_sum w)

lemma supp2_spec (w : CobarTerm 2) :
    (∀ p ∈ supp2 w, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
      w = ∑ p ∈ supp2 w, bar2 (monAug0 p.1) (monAug0 p.2) :=
  Classical.choose_spec (cobarTerm2_eq_sum w)

lemma coeff2_supp2 (w : CobarTerm 2) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ w = if (e₁, e₂) ∈ supp2 w then 1 else 0 := by
  obtain ⟨hsne, hw⟩ := supp2_spec w
  have h := coeff2_sum_monAug0 (supp2 w) hsne e₁ e₂
  conv_lhs => rw [hw]
  exact h

lemma mem_supp2_iff {w : CobarTerm 2} {e₁ e₂ : ℕ+ →₀ ℕ} :
    (e₁, e₂) ∈ supp2 w ↔ coeff2 e₁ e₂ w ≠ 0 := by
  rw [coeff2_supp2]
  split_ifs with h <;> simp [h]

noncomputable def symSupport (w : CobarTerm 2) : Finset (Sym2 Gen) := by
  classical
  exact (supp2 w).biUnion (fun p =>
    if h1 : isSingleDigit p.1 then
      if h2 : isSingleDigit p.2 then
        {s(singleDigitOf p.1 h1, singleDigitOf p.2 h2)}
      else ∅
    else ∅)

noncomputable def symCoeff (w : CobarTerm 2) (q : Sym2 Gen) : ZMod 2 :=
  Sym2.lift ⟨fun g₁ g₂ =>
    if g₁ = g₂ then coeff2 (genMon g₁) (genMon g₂) w
    else coeff2 (genMon g₁) (genMon g₂) w + coeff2 (genMon g₂) (genMon g₁) w,
    by
      intro g₁ g₂
      by_cases h : g₁ = g₂
      · subst h; rfl
      · have h' : g₂ ≠ g₁ := Ne.symm h
        simp only [h, h', if_false]
        exact add_comm _ _⟩ q

lemma isSingleDigit_genMon (g : Gen) : isSingleDigit (genMon g) :=
  ⟨g, monBitSet_genMon g⟩

lemma singleDigitOf_genMon (g : Gen) (h : isSingleDigit (genMon g)) :
    singleDigitOf (genMon g) h = g := by
  have hspec := singleDigitOf_spec h
  rw [monBitSet_genMon] at hspec
  have hmem : g ∈ ({singleDigitOf (genMon g) h} : Finset Gen) :=
    hspec ▸ Finset.mem_singleton_self g
  exact (Finset.mem_singleton.mp hmem).symm

lemma mem_symSupport_of_coeff_ne_zero (w : CobarTerm 2) (g₁ g₂ : Gen)
    (h : symCoeff w s(g₁, g₂) ≠ 0) : s(g₁, g₂) ∈ symSupport w := by
  classical
  have hval : (if g₁ = g₂ then coeff2 (genMon g₁) (genMon g₂) w
      else coeff2 (genMon g₁) (genMon g₂) w + coeff2 (genMon g₂) (genMon g₁) w) ≠ 0 := by
    rw [symCoeff, Sym2.lift_mk] at h
    exact h
  by_cases hgg : g₁ = g₂
  · subst hgg
    rw [if_pos rfl] at hval
    have hpair : (genMon g₁, genMon g₁) ∈ supp2 w := (mem_supp2_iff).mpr hval
    rw [symSupport]
    refine Finset.mem_biUnion.mpr ⟨(genMon g₁, genMon g₁), hpair, ?_⟩
    simp only [dif_pos (isSingleDigit_genMon g₁), Finset.mem_singleton,
      singleDigitOf_genMon]
  · rw [if_neg hgg] at hval
    have hsome : coeff2 (genMon g₁) (genMon g₂) w ≠ 0 ∨
        coeff2 (genMon g₂) (genMon g₁) w ≠ 0 := by
      by_contra hc
      push_neg at hc
      rw [hc.1, hc.2, add_zero] at hval
      exact hval rfl
    rcases hsome with h1 | h2
    · have hpair : (genMon g₁, genMon g₂) ∈ supp2 w := (mem_supp2_iff).mpr h1
      rw [symSupport]
      refine Finset.mem_biUnion.mpr ⟨(genMon g₁, genMon g₂), hpair, ?_⟩
      simp only [dif_pos (isSingleDigit_genMon g₁), dif_pos (isSingleDigit_genMon g₂),
        Finset.mem_singleton, singleDigitOf_genMon]
    · have hpair : (genMon g₂, genMon g₁) ∈ supp2 w := (mem_supp2_iff).mpr h2
      rw [symSupport]
      refine Finset.mem_biUnion.mpr ⟨(genMon g₂, genMon g₁), hpair, ?_⟩
      simp only [dif_pos (isSingleDigit_genMon g₂), dif_pos (isSingleDigit_genMon g₁),
        Finset.mem_singleton, singleDigitOf_genMon]
      exact Sym2.eq_swap

noncomputable def symPairAll (w : CobarTerm 2) : MayE1_2 :=
  Finsupp.onFinset (symSupport w) (symCoeff w)
    (fun q hq => by
      induction q using Sym2.ind with
      | h g₁ g₂ => exact mem_symSupport_of_coeff_ne_zero w g₁ g₂ hq)

lemma symPairAll_apply (w : CobarTerm 2) (g₁ g₂ : Gen) :
    symPairAll w s(g₁, g₂) =
      if g₁ = g₂ then coeff2 (genMon g₁) (genMon g₂) w
      else coeff2 (genMon g₁) (genMon g₂) w + coeff2 (genMon g₂) (genMon g₁) w := by
  rw [symPairAll, Finsupp.onFinset_apply, symCoeff, Sym2.lift_mk]

def SymZeroWeight (W : ℕ) (w : CobarTerm 2) : Prop :=
  ∀ g₁ g₂ : Gen, mayWt (genMon g₁) + mayWt (genMon g₂) = W →
    (if g₁ = g₂ then coeff2 (genMon g₁) (genMon g₂) w
     else coeff2 (genMon g₁) (genMon g₂) w + coeff2 (genMon g₂) (genMon g₁) w) = 0

lemma symZeroWeight_of_symPairAll_eq_zero {W : ℕ} {w : CobarTerm 2}
    (h : symPairAll w = 0) : SymZeroWeight W w := by
  intro g₁ g₂ _
  have hval := congrArg (fun f : MayE1_2 => f s(g₁, g₂)) h
  simpa [symPairAll_apply] using hval

lemma SymZeroWeight.add {W : ℕ} {w₁ w₂ : CobarTerm 2}
    (h1 : SymZeroWeight W w₁) (h2 : SymZeroWeight W w₂) :
    SymZeroWeight W (w₁ + w₂) := by
  intro g₁ g₂ hwt
  have a1 := h1 g₁ g₂ hwt
  have a2 := h2 g₁ g₂ hwt
  by_cases hgg : g₁ = g₂
  · subst hgg
    have a1' : coeff2 (genMon g₁) (genMon g₁) w₁ = 0 := by simpa using a1
    have a2' : coeff2 (genMon g₁) (genMon g₁) w₂ = 0 := by simpa using a2
    simp [a1', a2']
  · simp only [if_neg hgg, map_add] at a1 a2 ⊢
    have h := congrArg₂ (· + ·) a1 a2
    calc
      (coeff2 (genMon g₁) (genMon g₂)) w₁ + (coeff2 (genMon g₁) (genMon g₂)) w₂ +
          ((coeff2 (genMon g₂) (genMon g₁)) w₁ + (coeff2 (genMon g₂) (genMon g₁)) w₂)
        = ((coeff2 (genMon g₁) (genMon g₂)) w₁ +
              (coeff2 (genMon g₂) (genMon g₁)) w₁) +
            ((coeff2 (genMon g₁) (genMon g₂)) w₂ +
              (coeff2 (genMon g₂) (genMon g₁)) w₂) := by abel
      _ = 0 := by rw [a1, a2, add_zero]

/-! ### Coboundary coefficients and symmetry -/

def MayWtLe1 (W : ℕ) (u : CobarTerm 1) : Prop :=
  ∀ e : ℕ+ →₀ ℕ, coeff1 e u ≠ 0 → mayWt e ≤ W

lemma coeff2_cobarDiff1_eq {W : ℕ} {u : CobarTerm 1}
    (hu : MayWtLe1 W u)
    {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (hwt : mayWt e₁ + mayWt e₂ = W) :
    coeff2 e₁ e₂ (cobarDiff 1 u) =
      if Disjoint (monBitSet e₁) (monBitSet e₂) then coeff1 (e₁ + e₂) u else 0 := by
  classical
  obtain ⟨a, rfl⟩ := exists_eq_bar1 u
  have hua : ∀ e, MvPolynomial.coeff e a.1 ≠ 0 → mayWt e ≤ W := by
    intro e he
    exact hu e (by rwa [coeff1_bar1])
  rw [coeff2_cobarDiff1 he₁ he₂ a]
  have ha_sum : a.1 = ∑ e ∈ a.1.support, MvPolynomial.monomial e (1 : ZMod 2) := by
    have h := congrArg Subtype.val (aug_eq_sum_monAug0 a)
    rw [AddSubmonoidClass.coe_finset_sum] at h
    conv_lhs => rw [h]
    apply Finset.sum_congr rfl
    intro e he
    have he0 : e ≠ 0 := by
      intro h0
      subst h0
      exact (Finsupp.mem_support_iff.mp he) (coeff_zero_of_mem_aug a)
    rw [monAug0, dif_neg he0, monAug_coe]
  have hlin : coeffTensor e₁ e₂ (milnorComul a.1) =
      ∑ e ∈ a.1.support,
        coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial e (1 : ZMod 2))) := by
    conv_lhs => rw [ha_sum]
    rw [map_sum]
    exact map_sum (coeffTensor e₁ e₂) (fun e => milnorComul (MvPolynomial.monomial e (1 : ZMod 2)))
      a.1.support
  rw [hlin]
  by_cases hdisj : Disjoint (monBitSet e₁) (monBitSet e₂)
  · rw [if_pos hdisj]
    have hterm : ∀ e ∈ a.1.support,
        coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial e (1 : ZMod 2))) =
          if e = e₁ + e₂ then 1 else 0 := by
      intro e he
      have hcoeff_e : MvPolynomial.coeff e a.1 ≠ 0 := Finsupp.mem_support_iff.mp he
      have hle : mayWt e ≤ W := hua e hcoeff_e
      by_cases hwt_e : mayWt e = W
      · rw [milnorComul_mayWt_eq e e₁ e₂ (by omega)]
        congr 1
        apply propext
        constructor
        · rintro ⟨_, hu_eq⟩
          have h1 : monOfBitSet (monBitSet e) = monOfBitSet (monBitSet e₁ ∪ monBitSet e₂) := by
            rw [hu_eq]
          rw [monOfBitSet_monBitSet, ← monBitSet_add_of_disjoint hdisj,
            monOfBitSet_monBitSet] at h1
          exact h1
        · rintro rfl
          exact ⟨hdisj, (monBitSet_add_of_disjoint hdisj).symm⟩
      · have hzero : coeffTensor e₁ e₂
            (milnorComul (MvPolynomial.monomial e (1 : ZMod 2))) = 0 := by
          by_contra hne
          have := (milnorComul_monDeg_and_mayWt e e₁ e₂ hne).2
          omega
        rw [hzero]
        have hne : e ≠ e₁ + e₂ := by
          intro h
          subst h
          rw [(mayWt_add_eq_iff e₁ e₂).mpr hdisj] at hwt_e
          exact hwt_e hwt
        rw [if_neg hne]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_ite_eq']
    rw [coeff1_bar1]
    have hcoeff_ind : ∀ e : ℕ+ →₀ ℕ,
        MvPolynomial.coeff e a.1 = if e ∈ a.1.support then 1 else 0 := by
      intro e
      by_cases hmem : e ∈ a.1.support
      · rw [if_pos hmem]
        exact zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      · rw [if_neg hmem]
        exact Finsupp.not_mem_support_iff.mp hmem
    change _ = MvPolynomial.coeff (e₁ + e₂) a.1
    rw [hcoeff_ind]
  · rw [if_neg hdisj]
    apply Finset.sum_eq_zero
    intro e he
    have hcoeff_e : MvPolynomial.coeff e a.1 ≠ 0 := Finsupp.mem_support_iff.mp he
    have hle : mayWt e ≤ W := hua e hcoeff_e
    by_cases hwt_e : mayWt e = W
    · rw [milnorComul_mayWt_eq e e₁ e₂ (by omega)]
      simp [hdisj]
    · have hzero : coeffTensor e₁ e₂
          (milnorComul (MvPolynomial.monomial e (1 : ZMod 2))) = 0 := by
        by_contra hne
        have := (milnorComul_monDeg_and_mayWt e e₁ e₂ hne).2
        omega
      exact hzero

lemma symZeroWeight_cobarDiff1 {W : ℕ} {u : CobarTerm 1}
    (hu : MayWtLe1 W u) : SymZeroWeight W (cobarDiff 1 u) := by
  intro g₁ g₂ hwt
  by_cases hgg : g₁ = g₂
  · subst hgg
    rw [if_pos rfl]
    rw [coeff2_cobarDiff1_eq hu (genMon_ne_zero g₁) (genMon_ne_zero g₁) hwt]
    have hn : ¬ Disjoint (monBitSet (genMon g₁)) (monBitSet (genMon g₁)) := by
      simp [monBitSet_genMon]
    rw [if_neg hn]
  · rw [if_neg hgg]
    have hwt' : mayWt (genMon g₂) + mayWt (genMon g₁) = W := by rw [add_comm]; exact hwt
    rw [coeff2_cobarDiff1_eq hu (genMon_ne_zero g₁) (genMon_ne_zero g₂) hwt,
      coeff2_cobarDiff1_eq hu (genMon_ne_zero g₂) (genMon_ne_zero g₁) hwt']
    have hd : Disjoint (monBitSet (genMon g₁)) (monBitSet (genMon g₂)) := by
      rw [monBitSet_genMon, monBitSet_genMon, Finset.disjoint_singleton]
      exact fun h => hgg h
    have hd' : Disjoint (monBitSet (genMon g₂)) (monBitSet (genMon g₁)) := hd.symm
    rw [if_pos hd, if_pos hd']
    have hsum : genMon g₂ + genMon g₁ = genMon g₁ + genMon g₂ := add_comm _ _
    rw [hsum]
    exact add_self_zmod2 _

lemma exists_lower_weight_of_sym {D W : ℕ} {w : CobarTerm 2}
    (hD : HomogDeg2 D w) (hW : MayWtLe2 W w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0)
    (hsym : SymZeroWeight W w) :
    ∃ u : CobarTerm 1,
      HomogDeg2 D (w + cobarDiff 1 u) ∧
      MayWtLe2 (W - 1) (w + cobarDiff 1 u) ∧
      cobarDiff 2 (w + cobarDiff 1 u) = cobarDiff 2 w := by
  obtain ⟨w', u, hw'eq, hD', hW', hLe1, hdiff', hsing⟩ :=
    exists_reduced_top_weight hD hW htop
  have hv_sym : SymZeroWeight W w' := by
    rw [hw'eq]
    exact hsym.add (symZeroWeight_cobarDiff1 hLe1)
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [← hw'eq]; exact hD'
  · intro e₁ e₂ hne
    have hle : mayWt e₁ + mayWt e₂ ≤ W := hW' e₁ e₂ (by rwa [hw'eq])
    by_contra hnot
    push_neg at hnot
    have hwt : mayWt e₁ + mayWt e₂ = W := by omega
    obtain ⟨p, q, rfl, rfl, hle_pq⟩ := hsing e₁ e₂ hwt (by rwa [hw'eq])
    have hwtpq : mayWt (genMon p) + mayWt (genMon q) = W := hwt
    have hzero := hv_sym p q hwtpq
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl] at hzero
      have hne' : coeff2 (genMon p) (genMon p) w' ≠ 0 := by
        rw [hw'eq]; exact hne
      exact hne' hzero
    · rw [if_neg hpq] at hzero
      have heq : coeff2 (genMon p) (genMon q) w' = coeff2 (genMon q) (genMon p) w' :=
        zmod2_eq_of_add_eq_zero hzero
      have hne_qp : coeff2 (genMon q) (genMon p) w' ≠ 0 := by
        rwa [← heq, hw'eq]
      have hwt' : mayWt (genMon q) + mayWt (genMon p) = W := by rw [add_comm]; exact hwtpq
      obtain ⟨p', q', hp', hq', hle_qp⟩ := hsing (genMon q) (genMon p) hwt' hne_qp
      have hpp' : p' = q := genMon_inj hp'.symm
      have hqq' : q' = p := genMon_inj hq'.symm
      subst hpp'; subst hqq'
      exact hpq (genLe_antisymm hle_pq hle_qp)
  · rw [← hw'eq]; exact hdiff'

/-! ### Monomial decomposition and extensionality for `CobarTerm 3` -/

abbrev TripleExp : Type := ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) × (ℕ+ →₀ ℕ)

lemma cobarTerm3_eq_sum (z : CobarTerm 3) :
    ∃ s : Finset TripleExp,
      (∀ p ∈ s, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ p.2 ≠ 0) ∧
      z = ∑ p ∈ s, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2) := by
  classical
  have hsingle : ∀ (u : CobarTerm 2) (c : milnorAugIdeal),
      ∃ s : Finset TripleExp,
        (∀ p ∈ s, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ p.2 ≠ 0) ∧
        u ⊗ₜ[ZMod 2] c = ∑ p ∈ s, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2) := by
    intro u c
    obtain ⟨s2, hs2, hu⟩ := cobarTerm2_eq_sum u
    refine ⟨s2 ×ˢ c.1.support, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨(hs2 p.1 hp.1).1, (hs2 p.1 hp.1).2, ?_⟩
      intro h0
      exact (Finsupp.mem_support_iff.mp hp.2) (h0 ▸ coeff_zero_of_mem_aug c)
    · have hc : c = ∑ e ∈ c.1.support, monAug0 e := aug_eq_sum_monAug0 c
      rw [hu, TensorProduct.sum_tmul]
      conv_lhs =>
        enter [2, p]
        rw [hc, TensorProduct.tmul_sum]
      rw [Finset.sum_product]
      rfl
  have hadd : ∀ z₁ z₂ : CobarTerm 3,
      (∃ s₁ : Finset TripleExp, (∀ p ∈ s₁, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ p.2 ≠ 0) ∧
        z₁ = ∑ p ∈ s₁, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)) →
      (∃ s₂ : Finset TripleExp, (∀ p ∈ s₂, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ p.2 ≠ 0) ∧
        z₂ = ∑ p ∈ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)) →
      ∃ s : Finset TripleExp, (∀ p ∈ s, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ p.2 ≠ 0) ∧
        z₁ + z₂ = ∑ p ∈ s, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2) := by
    intro z₁ z₂ ⟨s₁, hs₁, hz₁⟩ ⟨s₂, hs₂, hz₂⟩
    refine ⟨(s₁ \ s₂) ∪ (s₂ \ s₁), ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hs₁ p (Finset.sdiff_subset h1)
      · exact hs₂ p (Finset.sdiff_subset h2)
    · have hdisj_sd : Disjoint (s₁ \ s₂) (s₂ \ s₁) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      rw [hz₁, hz₂, Finset.sum_union hdisj_sd]
      have h1 : ∑ p ∈ s₁, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2) =
          (∑ p ∈ s₁ \ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)) +
          (∑ p ∈ s₁ ∩ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s₁ s₂), Finset.sdiff_union_inter]
      have h2 : ∑ p ∈ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2) =
          (∑ p ∈ s₂ \ s₁, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)) +
          (∑ p ∈ s₁ ∩ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)) := by
        rw [Finset.inter_comm,
          ← Finset.sum_union (Finset.disjoint_sdiff_inter s₂ s₁), Finset.sdiff_union_inter]
      rw [h1, h2]
      set A := ∑ p ∈ s₁ \ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)
      set B := ∑ p ∈ s₂ \ s₁, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)
      set C := ∑ p ∈ s₁ ∩ s₂, bar3 (monAug0 p.1.1) (monAug0 p.1.2) (monAug0 p.2)
      calc (A + C) + (B + C) = A + B + (C + C) := by abel
        _ = A + B + 0 := by rw [add_self_zmod2]
        _ = A + B := add_zero _
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp, by simp⟩
  | add z₁ z₂ ih₁ ih₂ => exact hadd z₁ z₂ ih₁ ih₂
  | tmul u c => exact hsingle u c

lemma coeff3_bar3_monAug0 (e₁ e₂ e₃ : ℕ+ →₀ ℕ)
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) :
    coeff3 e₁ e₂ e₃ (bar3 (monAug0 e₁) (monAug0 e₂) (monAug0 e₃)) = 1 := by
  rw [coeff3_bar3]
  simp [monAug0, dif_neg he₁, dif_neg he₂, dif_neg he₃, coeffAug_monAug]

lemma coeff3_bar3_monAug0_eq (e₁ e₂ e₃ a₁ a₂ a₃ : ℕ+ →₀ ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    coeff3 e₁ e₂ e₃ (bar3 (monAug0 a₁) (monAug0 a₂) (monAug0 a₃)) =
      if (e₁, e₂, e₃) = (a₁, a₂, a₃) then 1 else 0 := by
  classical
  rw [coeff3_bar3]
  simp only [monAug0, dif_neg ha₁, dif_neg ha₂, dif_neg ha₃, monAug_coe, coeffAug_monAug]
  by_cases h1 : e₁ = a₁ <;> by_cases h2 : e₂ = a₂ <;> by_cases h3 : e₃ = a₃ <;>
    simp_all [Prod.mk.injEq, eq_comm]

lemma coeff3_finset_sum {ι : Type*} (s : Finset ι) (f : ι → CobarTerm 3)
    (e₁ e₂ e₃ : ℕ+ →₀ ℕ) :
    coeff3 e₁ e₂ e₃ (∑ i ∈ s, f i) = ∑ i ∈ s, coeff3 e₁ e₂ e₃ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, ih]

lemma coeff3_eq_zero_imp (z : CobarTerm 3)
    (h : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, coeff3 e₁ e₂ e₃ z = 0) : z = 0 := by
  classical
  obtain ⟨s, hs_ne, hz⟩ := cobarTerm3_eq_sum z
  have hsum_zero : (∑ q ∈ s, bar3 (monAug0 q.1.1) (monAug0 q.1.2) (monAug0 q.2)) = 0 := by
    by_cases hne : s.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hcoeff := h p.1.1 p.1.2 p.2
      rw [hz] at hcoeff
      have hsumcoeff := coeff3_finset_sum s
        (fun q => bar3 (monAug0 q.1.1) (monAug0 q.1.2) (monAug0 q.2)) p.1.1 p.1.2 p.2
      have hterm : ∀ q ∈ s,
          coeff3 p.1.1 p.1.2 p.2
              (bar3 (monAug0 q.1.1) (monAug0 q.1.2) (monAug0 q.2)) =
            if q = p then 1 else 0 := by
        intro q hq
        have hqne := hs_ne q hq
        rw [coeff3_bar3_monAug0_eq p.1.1 p.1.2 p.2 q.1.1 q.1.2 q.2 hqne.1 hqne.2.1 hqne.2.2]
        by_cases hqp : q = p
        · subst hqp; simp
        · rw [if_neg hqp]
          have hkey : Function.Injective (fun p : TripleExp => (p.1.1, p.1.2, p.2)) := by
            intro p q hpq
            rcases p with ⟨⟨p1, p2⟩, p3⟩
            rcases q with ⟨⟨q1, q2⟩, q3⟩
            simp only [Prod.mk.injEq] at hpq
            exact Prod.ext (Prod.ext hpq.1 hpq.2.1) hpq.2.2
          have hne' : (p.1.1, p.1.2, p.2) ≠ (q.1.1, q.1.2, q.2) := by
            intro heq
            exact hqp (hkey heq).symm
          rw [if_neg hne']
      rw [hsumcoeff, Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
      rw [if_pos hp] at hcoeff
      exact (one_ne_zero hcoeff).elim
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      rw [Finset.sum_empty]
  rw [hz, hsum_zero]

lemma cobarTerm3_ext {x y : CobarTerm 3}
    (h : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, coeff3 e₁ e₂ e₃ x = coeff3 e₁ e₂ e₃ y) : x = y := by
  have hz : x + y = 0 := by
    apply coeff3_eq_zero_imp
    intro e₁ e₂ e₃
    rw [map_add, h e₁ e₂ e₃]
    exact add_self_zmod2 _
  exact (eq_neg_of_add_eq_zero_left hz).trans (by
    have : -y = y := (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm
    rw [this])

/-! ### Explicit coefficients of `mayD1_2` and comparison with `pi3` -/

noncomputable def d1Split (g : MayGen) (a : ℕ) : Multiset MayGen :=
  if h : 0 < a ∧ a < (g.1 : ℕ) then
    ({((⟨a, h.1⟩ : ℕ+), (g.1 : ℕ) - a + g.2),
      ((⟨(g.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩ : ℕ+), g.2)} : Multiset MayGen)
  else 0

lemma mayD1GenMs_eq_sum (g : MayGen) :
    mayD1GenMs g = ∑ a ∈ Finset.Ioo 0 (g.1 : ℕ), Finsupp.single (d1Split g a) (1 : ZMod 2) := by
  unfold mayD1GenMs
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_Ioo] at ha
  simp [d1Split, ha.1, ha.2]

lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M] [DecidableEq α]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

lemma mapDomain_cons_mayD1GenMs_apply (p q : MayGen) (M : Multiset MayGen) :
    ((mayD1GenMs p).mapDomain (fun m : Multiset MayGen => q ::ₘ m)) M =
      ∑ a ∈ Finset.Ioo 0 (p.1 : ℕ),
        if q ::ₘ d1Split p a = M then (1 : ZMod 2) else 0 := by
  classical
  have hsum : ∀ s : Finset ℕ,
      Finsupp.mapDomain (fun m : Multiset MayGen => q ::ₘ m)
          (∑ a ∈ s, Finsupp.single (d1Split p a) (1 : ZMod 2)) =
        ∑ a ∈ s, Finsupp.single (q ::ₘ d1Split p a) (1 : ZMod 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add,
          ih, Finsupp.mapDomain_single]
  rw [mayD1GenMs_eq_sum, hsum, finset_sum_finsupp_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finsupp.single_apply]

lemma mayD1_2_single_apply (p q : MayGen) (M : Multiset MayGen) :
    (mayD1_2 (Finsupp.single s(p, q) (1 : ZMod 2))) M =
      (∑ a ∈ Finset.Ioo 0 (p.1 : ℕ),
        if q ::ₘ d1Split p a = M then (1 : ZMod 2) else 0) +
      (∑ a ∈ Finset.Ioo 0 (q.1 : ℕ),
        if p ::ₘ d1Split q a = M then (1 : ZMod 2) else 0) := by
  have hsingle : mayD1_2 (Finsupp.single s(p, q) (1 : ZMod 2)) =
      ((mayD1GenMs p).mapDomain (fun m : Multiset MayGen => q ::ₘ m)) +
      ((mayD1GenMs q).mapDomain (fun m : Multiset MayGen => p ::ₘ m)) := by
    unfold mayD1_2
    rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Sym2.lift_mk]
    simp
  rw [hsingle, Finsupp.add_apply, mapDomain_cons_mayD1GenMs_apply,
    mapDomain_cons_mayD1GenMs_apply]

lemma mayD1_1_sym2_single (g : MayGen) :
    mayD1_1_sym2 (Finsupp.single g (1 : ZMod 2)) = mayD1GenSym2 g := by
  unfold mayD1_1_sym2
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  simp

lemma listPerm_pair {a b x y : Gen} (h : [a, b].Perm [x, y]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  classical
  have ha : a = x ∨ a = y := by
    have hmem := h.mem_iff.mp (by simp : a ∈ [a, b])
    simpa using hmem
  rcases ha with ha | ha
  · left
    refine ⟨ha, ?_⟩
    rw [ha] at h
    have h1 : [b].Perm [y] := List.Perm.cons_inv h
    have h2 : [b] = [y] := List.perm_singleton.mp h1
    simpa using h2
  · right
    refine ⟨ha, ?_⟩
    rw [ha] at h
    have h1 : [y, b].Perm [y, x] :=
      h.trans (List.Perm.swap x y []).symm
    have h2 : [b].Perm [x] := List.Perm.cons_inv h1
    have h3 : [b] = [x] := List.perm_singleton.mp h2
    simpa using h3

lemma permSet_to_listPerm (a b c x y z : Gen)
    (h : (a, b, c) ∈ permSet x y z) : [a, b, c].Perm [x, y, z] := by
  classical
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2, h3]
  · rw [h1, h2, h3]; exact List.Perm.cons x (List.Perm.swap y z [])
  · rw [h1, h2, h3]; exact List.Perm.swap x y [z]
  · rw [h1, h2, h3]
    exact (List.Perm.cons y (List.Perm.swap z x []).symm).trans (List.Perm.swap x y [z])
  · rw [h1, h2, h3]
    exact ((List.Perm.cons x (List.Perm.swap y z []).symm).trans
      (List.Perm.swap z x [y])).symm
  · rw [h1, h2, h3]
    exact (List.Perm.swap z y [x]).symm |>.trans
      ((List.Perm.cons y (List.Perm.swap z x []).symm).trans (List.Perm.swap x y [z]))

lemma listPerm_to_permSet (a b c x y z : Gen)
    (h : [a, b, c].Perm [x, y, z]) : (a, b, c) ∈ permSet x y z := by
  classical
  have hamem : a ∈ [x, y, z] := h.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hamem
  rcases hamem with ha | ha | ha
  · rw [ha] at h ⊢
    have hbc : [b, c].Perm [y, z] := List.Perm.cons_inv h
    rcases listPerm_pair hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]; simp [permSet]
    · rw [hb, hc]; simp [permSet]
  · rw [ha] at h ⊢
    have h1 : [y, b, c].Perm [y, x, z] :=
      h.trans (List.Perm.swap x y [z]).symm
    have hbc : [b, c].Perm [x, z] := List.Perm.cons_inv h1
    rcases listPerm_pair hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]; simp [permSet]
    · rw [hb, hc]; simp [permSet]
  · rw [ha] at h ⊢
    have hrot : [x, y, z].Perm [z, x, y] :=
      (List.Perm.cons x (List.Perm.swap y z []).symm).trans (List.Perm.swap z x [y])
    have h1 : [z, b, c].Perm [z, x, y] := h.trans hrot
    have hbc : [b, c].Perm [x, y] := List.Perm.cons_inv h1
    rcases listPerm_pair hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]; simp [permSet]
    · rw [hb, hc]; simp [permSet]

lemma permSet_iff_multiset (a b c x y z : Gen) :
    (a, b, c) ∈ permSet x y z ↔
      a ::ₘ b ::ₘ c ::ₘ (0 : Multiset Gen) = x ::ₘ y ::ₘ z ::ₘ 0 := by
  have hm : (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset Gen)) = (x ::ₘ y ::ₘ z ::ₘ 0) ↔
      ([a, b, c] : List Gen).Perm [x, y, z] := Multiset.coe_eq_coe
  rw [hm]
  exact ⟨permSet_to_listPerm a b c x y z, listPerm_to_permSet a b c x y z⟩

noncomputable def splitTriple (p q : MayGen) (a : ℕ) : Gen × Gen × Gen :=
  if h : 0 < a ∧ a < (p.1 : ℕ) then
    (((⟨a, h.1⟩ : ℕ+), (p.1 : ℕ) - a + p.2),
     ((⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩ : ℕ+), p.2), q)
  else (p, q, q)

lemma cons3_rotate (x y z : Gen) :
    x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen) = z ::ₘ x ::ₘ y ::ₘ 0 := by
  rw [Multiset.cons_swap y z, Multiset.cons_swap x z]

lemma splitTriple_mem_Ioo_spec (p q : MayGen) {a : ℕ} (ha : a ∈ Finset.Ioo 0 (p.1 : ℕ)) :
   0 < a ∧ a < (p.1 : ℕ) := by
  rwa [Finset.mem_Ioo] at ha

lemma splitTriple_split1 (p q : MayGen) {a : ℕ} (ha : a ∈ Finset.Ioo 0 (p.1 : ℕ)) :
    Split1 p (splitTriple p q a).1 (splitTriple p q a).2.1 ∧
      (splitTriple p q a).2.2 = q := by
  have h := splitTriple_mem_Ioo_spec p q ha
  have hspec : splitTriple p q a =
      (((⟨a, h.1⟩ : ℕ+), (p.1 : ℕ) - a + p.2),
       ((⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩ : ℕ+), p.2), q) := by
    simp only [splitTriple, dif_pos h]
  rw [hspec]
  constructor
  · unfold Split1
    refine ⟨?_, rfl, rfl⟩
    simp only [PNat.mk_coe]
    omega
  · rfl

lemma splitTriple_multiset (p q : MayGen) {a : ℕ} (ha : a ∈ Finset.Ioo 0 (p.1 : ℕ)) :
    (splitTriple p q a).1 ::ₘ (splitTriple p q a).2.1 ::ₘ
        (splitTriple p q a).2.2 ::ₘ (0 : Multiset Gen) =
      q ::ₘ d1Split p a := by
  have h := splitTriple_mem_Ioo_spec p q ha
  simp only [splitTriple, d1Split, dif_pos h]
  change ((⟨a, h.1⟩ : ℕ+), (p.1 : ℕ) - a + p.2) ::ₘ
      (((⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩ : ℕ+), p.2) ::ₘ
        q ::ₘ (0 : Multiset Gen)) =
    q ::ₘ (((⟨a, h.1⟩ : ℕ+), (p.1 : ℕ) - a + p.2) ::ₘ
      (((⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩ : ℕ+), p.2) ::ₘ 0))
  rw [cons3_rotate]

lemma mem_permSet_splitTriple_iff (p q x y z : Gen) {a : ℕ}
    (ha : a ∈ Finset.Ioo 0 (p.1 : ℕ)) :
    splitTriple p q a ∈ permSet x y z ↔
      q ::ₘ d1Split p a = x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen) := by
  rw [permSet_iff_multiset, splitTriple_multiset p q ha]

lemma sum_d1Split_eq_pi3 (p q x y z : Gen) :
    (∑ a ∈ Finset.Ioo 0 (p.1 : ℕ),
        if q ::ₘ d1Split p a = x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)
        then (1 : ZMod 2) else 0) =
      ∑ t ∈ permSet x y z,
        if Split1 p t.1 t.2.1 ∧ t.2.2 = q then (1 : ZMod 2) else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hleft : ((Finset.Ioo 0 (p.1 : ℕ)).filter fun a =>
      q ::ₘ d1Split p a = x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)) =
      (Finset.Ioo 0 (p.1 : ℕ)).filter (fun a => splitTriple p q a ∈ permSet x y z) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, heq⟩
      exact ⟨ha, (mem_permSet_splitTriple_iff p q x y z ha).mpr heq⟩
    · rintro ⟨ha, hmem⟩
      exact ⟨ha, (mem_permSet_splitTriple_iff p q x y z ha).mp hmem⟩
  rw [hleft]
  refine Finset.sum_bij (fun a ha => splitTriple p q a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.2, splitTriple_split1 p q ha.1⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : (splitTriple p q a₁).1.1 = (splitTriple p q a₂).1.1 :=
      congrArg (fun t : Gen × Gen × Gen => t.1.1) heq
    have ha1 := (Finset.mem_filter.mp ha₁).1
    have ha2 := (Finset.mem_filter.mp ha₂).1
    have hspec1 := splitTriple_mem_Ioo_spec p q ha1
    have hspec2 := splitTriple_mem_Ioo_spec p q ha2
    simp only [splitTriple, dif_pos hspec1, dif_pos hspec2] at h1
    have := congrArg (fun x : ℕ+ => (x : ℕ)) h1
    simpa using this
  · intro t ht
    rw [Finset.mem_filter] at ht
    have hsplit := ht.2.1
    have htq := ht.2.2
    rcases hsplit with ⟨hsum, hy2, hx2⟩
    let a : ℕ := (t.1.1 : ℕ)
    have ha_pos : 0 < a := t.1.1.pos
    have ha_lt : a < (p.1 : ℕ) := by
      have hpos : 0 < (t.2.1.1 : ℕ) := t.2.1.1.pos
      omega
    have ha_mem : a ∈ Finset.Ioo 0 (p.1 : ℕ) := Finset.mem_Ioo.mpr ⟨ha_pos, ha_lt⟩
    have ht1 : t.1 = (((⟨a, ha_pos⟩ : ℕ+), (p.1 : ℕ) - a + p.2)) := by
      have hpn : t.1.1 = (⟨a, ha_pos⟩ : ℕ+) := PNat.eq rfl
      have h2 : (p.1 : ℕ) - a + p.2 = t.1.2 := by
        have h3 : (t.1.2 : ℕ) = (t.2.1.1 : ℕ) + p.2 := hx2
        have h4 : (p.1 : ℕ) - a = (t.2.1.1 : ℕ) := by
          have := hsum; simp only [PNat.val_ofNat] at *; omega
        omega
      exact Prod.ext hpn h2.symm
    have ht2 : t.2.1 = (((⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt ha_lt⟩ : ℕ+), p.2)) := by
      have hpn : t.2.1.1 = (⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt ha_lt⟩ : ℕ+) := by
        apply PNat.eq
        simp only [PNat.mk_coe]
        omega
      exact Prod.ext hpn hy2
    have ht3 : t.2.2 = q := htq
    have htEq : splitTriple p q a = (t.1, t.2.1, t.2.2) := by
      have hsp : splitTriple p q a =
          (((⟨a, ha_pos⟩ : ℕ+), (p.1 : ℕ) - a + p.2),
           ((⟨(p.1 : ℕ) - a, Nat.sub_pos_of_lt ha_lt⟩ : ℕ+), p.2), q) := by
        simp only [splitTriple, dif_pos (show 0 < a ∧ a < (p.1 : ℕ) from ⟨ha_pos, ha_lt⟩)]
      rw [hsp]
      exact Prod.ext ht1.symm (Prod.ext ht2.symm ht3.symm)
    refine ⟨a, ?_, htEq⟩
    rw [Finset.mem_filter]
    refine ⟨ha_mem, ?_⟩
    apply (mem_permSet_splitTriple_iff p q x y z ha_mem).mpr
    rw [← splitTriple_multiset p q ha_mem, htEq]
    exact (permSet_iff_multiset t.1 t.2.1 t.2.2 x y z).mp ht.1
  · intro a ha
    rfl

lemma permSet_cyclic_mem (x y z : Gen) {t : Gen × Gen × Gen}
    (ht : t ∈ permSet x y z) : (t.2.1, t.2.2, t.1) ∈ permSet x y z := by
  classical
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma permSet_cyclic_inv_mem (x y z : Gen) {t : Gen × Gen × Gen}
    (ht : t ∈ permSet x y z) : (t.2.2, t.1, t.2.1) ∈ permSet x y z := by
  classical
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma sum_permSet_cyclic (f : Gen × Gen × Gen → ZMod 2) (x y z : Gen) :
    (∑ t ∈ permSet x y z, f (t.2.1, t.2.2, t.1)) =
      ∑ t ∈ permSet x y z, f t := by
  classical
  refine Finset.sum_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_ ?_
  · intro t ht; exact permSet_cyclic_mem x y z ht
  · intro a ha b hb heq
    have h1 : a.2.1 = b.2.1 := congrArg (fun t : Gen × Gen × Gen => t.1) heq
    have h2 : a.2.2 = b.2.2 := congrArg (fun t : Gen × Gen × Gen => t.2.1) heq
    have h3 : a.1 = b.1 := congrArg (fun t : Gen × Gen × Gen => t.2.2) heq
    exact Prod.ext h3 (Prod.ext h1 h2)
  · intro t ht
    refine ⟨(t.2.2, t.1, t.2.1), permSet_cyclic_inv_mem x y z ht, ?_⟩
    exact Prod.ext rfl (Prod.ext rfl rfl)
  · intro t ht; rfl

lemma pi3_cobarDiff2_genAug_pair (x y z p q : Gen) :
    pi3 x y z (cobarDiff 2 (bar2 (genAug p) (genAug q))) =
      (mayD1_2 (Finsupp.single s(p, q) (1 : ZMod 2)))
        (x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)) := by
  classical
  unfold pi3
  have hterm : ∀ t ∈ permSet x y z,
      coeff3 (genMon t.1) (genMon t.2.1) (genMon t.2.2)
        (cobarDiff 2 (bar2 (genAug p) (genAug q))) =
        (if Split1 p t.1 t.2.1 ∧ t.2.2 = q then (1 : ZMod 2) else 0) +
        (if t.1 = p ∧ Split1 q t.2.1 t.2.2 then (1 : ZMod 2) else 0) := by
    intro t ht
    rw [coeff3_cobarDiff2_genAug p q t.1 t.2.1 t.2.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [← sum_d1Split_eq_pi3 p q x y z]
  rw [mayD1_2_single_apply]
  congr 1
  have hcyc := sum_permSet_cyclic
    (fun t : Gen × Gen × Gen =>
      if Split1 q t.1 t.2.1 ∧ t.2.2 = p then (1 : ZMod 2) else 0) x y z
  calc
    (∑ x ∈ permSet x y z, if x.1 = p ∧ Split1 q x.2.1 x.2.2 then (1 : ZMod 2) else 0)
        = ∑ t ∈ permSet x y z,
            (if Split1 q t.2.1 t.2.2 ∧ t.1 = p then (1 : ZMod 2) else 0) := by
          apply Finset.sum_congr rfl
          intro t ht
          by_cases h : t.1 = p ∧ Split1 q t.2.1 t.2.2 <;>
            simp [h, and_comm]
    _ = ∑ t ∈ permSet x y z,
          (if Split1 q t.1 t.2.1 ∧ t.2.2 = p then (1 : ZMod 2) else 0) := hcyc
    _ = ∑ a ∈ Finset.Ioo 0 (q.1 : ℕ),
          if p ::ₘ d1Split q a = x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)
          then (1 : ZMod 2) else 0 := (sum_d1Split_eq_pi3 q p x y z).symm

/-! ### Vanishing conventions for coefficients -/

lemma coeff1_zero_exp (u : CobarTerm 1) : coeff1 0 u = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_bar1 u
  rw [coeff1_bar1]
  exact coeff_zero_of_mem_aug a

lemma coeff2_zero_left (e₂ : ℕ+ →₀ ℕ) (w : CobarTerm 2) : coeff2 0 e₂ w = 0 := by
  classical
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  rw [hw, coeff2_sum_monAug0 s hs_ne]
  rw [if_neg]
  intro hmem
  exact (hs_ne (0, e₂) hmem).1 rfl

lemma coeff2_zero_right (e₁ : ℕ+ →₀ ℕ) (w : CobarTerm 2) : coeff2 e₁ 0 w = 0 := by
  classical
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  rw [hw, coeff2_sum_monAug0 s hs_ne]
  rw [if_neg]
  intro hmem
  exact (hs_ne (e₁, 0) hmem).2 rfl

lemma coeff3_zero_left (e₂ e₃ : ℕ+ →₀ ℕ) (z : CobarTerm 3) :
    coeff3 0 e₂ e₃ z = 0 := by
  classical
  obtain ⟨s, hs_ne, hz⟩ := cobarTerm3_eq_sum z
  rw [hz, coeff3_finset_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hpne := hs_ne p hp
  rw [coeff3_bar3_monAug0_eq 0 e₂ e₃ p.1.1 p.1.2 p.2 hpne.1 hpne.2.1 hpne.2.2]
  rw [if_neg]
  intro h
  have h1 : p.1.1 = 0 := by
    have := congrArg (fun t => t.1) h
    exact this.symm
  exact hpne.1 h1

lemma coeff3_zero_mid (e₁ e₃ : ℕ+ →₀ ℕ) (z : CobarTerm 3) :
    coeff3 e₁ 0 e₃ z = 0 := by
  classical
  obtain ⟨s, hs_ne, hz⟩ := cobarTerm3_eq_sum z
  rw [hz, coeff3_finset_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hpne := hs_ne p hp
  rw [coeff3_bar3_monAug0_eq e₁ 0 e₃ p.1.1 p.1.2 p.2 hpne.1 hpne.2.1 hpne.2.2]
  rw [if_neg]
  intro h
  have h1 : p.1.2 = 0 := by
    have := congrArg (fun t => t.2.1) h
    exact this.symm
  exact hpne.2.1 h1

lemma coeff3_zero_right (e₁ e₂ : ℕ+ →₀ ℕ) (z : CobarTerm 3) :
    coeff3 e₁ e₂ 0 z = 0 := by
  classical
  obtain ⟨s, hs_ne, hz⟩ := cobarTerm3_eq_sum z
  rw [hz, coeff3_finset_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hpne := hs_ne p hp
  rw [coeff3_bar3_monAug0_eq e₁ e₂ 0 p.1.1 p.1.2 p.2 hpne.1 hpne.2.1 hpne.2.2]
  rw [if_neg]
  intro h
  have h1 : p.2 = 0 := by
    have := congrArg (fun t => t.2.2) h
    exact this.symm
  exact hpne.2.2 h1

/-! ### May-weight support bound for `cobarDiff 2` -/

lemma coeff3_cobarDiff2_bar2_mayWt_zero {a b e₁ e₂ e₃ : ℕ+ →₀ ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (hgt : mayWt e₁ + mayWt e₂ + mayWt e₃ > mayWt a + mayWt b) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (bar2 (monAug0 a) (monAug0 b))) = 0 := by
  rw [coeff3_cobarDiff2_bar2 he₁ he₂ he₃]
  have h1 : coeffTensor e₁ e₂ (milnorComul (monAug0 a).1) * coeffAug e₃ (monAug0 b) = 0 := by
    rw [coeffAug_monAug0 e₃ b hb]
    by_cases h3 : b = e₃
    · rw [if_pos h3, mul_one]
      have h0 : coeffTensor e₁ e₂ (milnorComul (monAug0 a).1) = 0 := by
        by_contra hne
        rw [monAug0, dif_neg ha, monAug_coe] at hne
        have := (milnorComul_monDeg_and_mayWt a e₁ e₂ hne).2
        rw [← h3] at hgt
        omega
      exact h0
    · rw [if_neg h3, mul_zero]
  have h2 : coeffAug e₁ (monAug0 a) * coeffTensor e₂ e₃ (milnorComul (monAug0 b).1) = 0 := by
    rw [coeffAug_monAug0 e₁ a ha]
    by_cases h1' : a = e₁
    · rw [if_pos h1', one_mul]
      have h0 : coeffTensor e₂ e₃ (milnorComul (monAug0 b).1) = 0 := by
        by_contra hne
        rw [monAug0, dif_neg hb, monAug_coe] at hne
        have := (milnorComul_monDeg_and_mayWt b e₂ e₃ hne).2
        rw [← h1'] at hgt
        omega
      exact h0
    · rw [if_neg h1', zero_mul]
  rw [h1, h2, add_zero]

lemma coeff3_cobarDiff2_eq_zero_of_mayWt_gt {W : ℕ} {w : CobarTerm 2}
    (hW : MayWtLe2 W w) {e₁ e₂ e₃ : ℕ+ →₀ ℕ}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (hgt : mayWt e₁ + mayWt e₂ + mayWt e₃ > W) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0 := by
  classical
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  rw [hw, map_sum, coeff3_finset_sum]
  apply Finset.sum_eq_zero
  intro p hp
  exact coeff3_cobarDiff2_bar2_mayWt_zero (hs_ne p hp).1 (hs_ne p hp).2 he₁ he₂ he₃
    (by
      have := hW p.1 p.2 ((mem_supportOf_iff ⟨hs_ne, hw⟩ p.1 p.2).mp hp)
      omega)

/-! ### Internal-degree components of `CobarTerm 2` -/

noncomputable def degPart2 (D : ℕ) (w : CobarTerm 2) : CobarTerm 2 :=
  ∑ p ∈ (supp2 w).filter (fun p => monDeg p.1 + monDeg p.2 = D),
    bar2 (monAug0 p.1) (monAug0 p.2)

lemma coeff2_degPart2 (D : ℕ) (w : CobarTerm 2) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ (degPart2 D w) =
      if (e₁, e₂) ∈ supp2 w ∧ monDeg e₁ + monDeg e₂ = D then 1 else 0 := by
  classical
  obtain ⟨hsne, hw⟩ := supp2_spec w
  rw [degPart2, coeff2_sum_monAug0 _ (fun p hp => hsne p (Finset.mem_filter.mp hp).1)]
  have hiff : (e₁, e₂) ∈ (supp2 w).filter (fun p => monDeg p.1 + monDeg p.2 = D) ↔
      ((e₁, e₂) ∈ supp2 w ∧ monDeg e₁ + monDeg e₂ = D) := by
    simp only [Finset.mem_filter, Prod.mk.injEq]
  by_cases h : (e₁, e₂) ∈ (supp2 w).filter (fun p => monDeg p.1 + monDeg p.2 = D)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h2 => h (hiff.mpr h2))]

lemma HomogDeg2_degPart2 (D : ℕ) (w : CobarTerm 2) : HomogDeg2 D (degPart2 D w) := by
  intro e₁ e₂ hne
  rw [coeff2_degPart2] at hne
  by_cases h : (e₁, e₂) ∈ supp2 w ∧ monDeg e₁ + monDeg e₂ = D
  · exact h.2
  · rw [if_neg h] at hne; exact (hne rfl).elim

lemma MayWtLe2_degPart2 {W : ℕ} {D : ℕ} {w : CobarTerm 2}
    (hw : w ∈ mayFiltTerm2 W) : MayWtLe2 W (degPart2 D w) := by
  intro e₁ e₂ hne
  rw [coeff2_degPart2] at hne
  by_cases h : (e₁, e₂) ∈ supp2 w ∧ monDeg e₁ + monDeg e₂ = D
  · have hcoeff : coeff2 e₁ e₂ w ≠ 0 := by
      rw [coeff2_supp2]
      rw [if_pos h.1]; exact one_ne_zero
    have hle := (mem_mayFiltTerm2_iff W w).mp hw e₁ e₂
    by_contra hgt
    push_neg at hgt
    exact hcoeff (hle (by omega))
  · rw [if_neg h] at hne; exact (hne rfl).elim

lemma coeff3_cobarDiff2_monAug0_eq_zero_of_deg_ne {a b e₁ e₂ e₃ : ℕ+ →₀ ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (hdeg : monDeg a + monDeg b ≠ monDeg e₁ + monDeg e₂ + monDeg e₃) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (bar2 (monAug0 a) (monAug0 b))) = 0 := by
  rw [coeff3_cobarDiff2_bar2 he₁ he₂ he₃]
  have h1 : coeffTensor e₁ e₂ (milnorComul (monAug0 a).1) * coeffAug e₃ (monAug0 b) = 0 := by
    rw [coeffAug_monAug0 e₃ b hb]
    by_cases h3 : b = e₃
    · rw [if_pos h3, mul_one]
      by_contra hne
      rw [monAug0, dif_neg ha, monAug_coe] at hne
      have := (milnorComul_monDeg_and_mayWt a e₁ e₂ hne).1
      rw [← h3] at hdeg
      omega
    · rw [if_neg h3, mul_zero]
  have h2 : coeffAug e₁ (monAug0 a) * coeffTensor e₂ e₃ (milnorComul (monAug0 b).1) = 0 := by
    rw [coeffAug_monAug0 e₁ a ha]
    by_cases h1' : a = e₁
    · rw [if_pos h1', one_mul]
      by_contra hne
      rw [monAug0, dif_neg hb, monAug_coe] at hne
      have := (milnorComul_monDeg_and_mayWt b e₂ e₃ hne).1
      rw [← h1'] at hdeg
      omega
    · rw [if_neg h1', zero_mul]
  rw [h1, h2, add_zero]

lemma coeff3_cobarDiff2_degPart2 (D : ℕ) (w : CobarTerm 2)
    (e₁ e₂ e₃ : ℕ+ →₀ ℕ) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (degPart2 D w)) =
      if monDeg e₁ + monDeg e₂ + monDeg e₃ = D
      then coeff3 e₁ e₂ e₃ (cobarDiff 2 w) else 0 := by
  classical
  obtain ⟨hsne, hw⟩ := supp2_spec w
  let s := supp2 w
  let sD := s.filter (fun p => monDeg p.1 + monDeg p.2 = D)
  let term : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) → ZMod 2 := fun p =>
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (bar2 (monAug0 p.1) (monAug0 p.2)))
  have hdeg_rep : coeff3 e₁ e₂ e₃ (cobarDiff 2 (degPart2 D w)) = ∑ p ∈ sD, term p := by
    rw [degPart2]
    change coeff3 e₁ e₂ e₃ (cobarDiff 2 (∑ p ∈ sD, bar2 (monAug0 p.1) (monAug0 p.2))) = _
    rw [map_sum, coeff3_finset_sum]
  have hw_rep : coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = ∑ p ∈ s, term p := by
    rw [hw, map_sum, coeff3_finset_sum]
  rw [hdeg_rep, hw_rep]
  by_cases heq : monDeg e₁ + monDeg e₂ + monDeg e₃ = D
  · rw [if_pos heq]
    have hrest_zero : ∑ p ∈ s.filter (fun p => ¬ (monDeg p.1 + monDeg p.2 = D)),
        term p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_filter] at hp
      exact coeff3_cobarDiff2_monAug0_eq_zero_of_deg_ne (hsne p hp.1).1 (hsne p hp.1).2
        he₁ he₂ he₃ (by omega)
    have hsplit := Finset.sum_filter_add_sum_filter_not s
      (fun p => monDeg p.1 + monDeg p.2 = D) term
    rw [← hsplit, hrest_zero, add_zero]
  · rw [if_neg heq]
    apply Finset.sum_eq_zero
    intro p hp
    have hpdeg := (Finset.mem_filter.mp hp).2
    exact coeff3_cobarDiff2_monAug0_eq_zero_of_deg_ne (hsne p (Finset.mem_filter.mp hp).1).1
      (hsne p (Finset.mem_filter.mp hp).1).2 he₁ he₂ he₃ (by omega)

/-! ### General filtered pieces of a `CobarTerm 2` support -/

noncomputable def filtPart2 (P : ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) → Prop) [DecidablePred P]
    (w : CobarTerm 2) : CobarTerm 2 :=
  ∑ p ∈ (supp2 w).filter P, bar2 (monAug0 p.1) (monAug0 p.2)

lemma coeff2_filtPart2 (P : ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) → Prop) [DecidablePred P]
    (w : CobarTerm 2) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ (filtPart2 P w) =
      if (e₁, e₂) ∈ supp2 w ∧ P (e₁, e₂) then 1 else 0 := by
  classical
  obtain ⟨hsne, hw⟩ := supp2_spec w
  rw [filtPart2, coeff2_sum_monAug0 _ (fun p hp => hsne p (Finset.mem_filter.mp hp).1)]
  have hiff : (e₁, e₂) ∈ (supp2 w).filter P ↔
      ((e₁, e₂) ∈ supp2 w ∧ P (e₁, e₂)) := by
    simp only [Finset.mem_filter]
  by_cases h : (e₁, e₂) ∈ (supp2 w).filter P
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h2 => h (hiff.mpr h2))]

lemma HomogDeg2_filtPart2 (P : ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) → Prop) [DecidablePred P]
    {D : ℕ} {w : CobarTerm 2} (hD : HomogDeg2 D w) :
    HomogDeg2 D (filtPart2 P w) := by
  intro e₁ e₂ hne
  rw [coeff2_filtPart2] at hne
  by_cases h : (e₁, e₂) ∈ supp2 w ∧ P (e₁, e₂)
  · exact hD e₁ e₂ (by rw [coeff2_supp2, if_pos h.1]; exact one_ne_zero)
  · rw [if_neg h] at hne; exact (hne rfl).elim

lemma MayWtLe2_filtPart2 (P : ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) → Prop) [DecidablePred P]
    {W : ℕ} {w : CobarTerm 2} (hW : MayWtLe2 W w) :
    MayWtLe2 W (filtPart2 P w) := by
  intro e₁ e₂ hne
  rw [coeff2_filtPart2] at hne
  by_cases h : (e₁, e₂) ∈ supp2 w ∧ P (e₁, e₂)
  · exact hW e₁ e₂ (by rw [coeff2_supp2, if_pos h.1]; exact one_ne_zero)
  · rw [if_neg h] at hne; exact (hne rfl).elim

lemma filtPart2_add_compl (P : ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) → Prop) [DecidablePred P]
    (w : CobarTerm 2) :
    w = filtPart2 P w + filtPart2 (fun p => ¬ P p) w := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (supp2 w) P
    (fun p => bar2 (monAug0 p.1) (monAug0 p.2))
  calc w = ∑ p ∈ supp2 w, bar2 (monAug0 p.1) (monAug0 p.2) := (supp2_spec w).2
    _ = (∑ p ∈ (supp2 w).filter P, bar2 (monAug0 p.1) (monAug0 p.2)) +
        (∑ p ∈ (supp2 w).filter (fun p => ¬ P p),
          bar2 (monAug0 p.1) (monAug0 p.2)) := hsplit.symm
    _ = filtPart2 P w + filtPart2 (fun p => ¬ P p) w := rfl

lemma eq_add_of_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {a b c : M} (h : a = b + c) : b = a + c := by
  rw [h, add_assoc, add_self_zmod2, add_zero]

/-! ### The triple cocycle and its internal degree -/

lemma tripleWeight_eq_monDeg_hGen (t : TripleIdx) :
    monDeg (genMon (hGen t.1.2.2)) + monDeg (genMon (hGen t.1.2.1)) +
        monDeg (genMon (hGen t.1.1)) = tripleWeight t := by
  simp [monDeg_genMon, hGen, tripleWeight]
  ring

lemma coeff3_bar3_genAug' (u v w : Gen) (e₁ e₂ e₃ : ℕ+ →₀ ℕ) :
    coeff3 e₁ e₂ e₃ (bar3 (genAug u) (genAug v) (genAug w)) =
      if e₁ = genMon u ∧ e₂ = genMon v ∧ e₃ = genMon w then 1 else 0 := by
  classical
  rw [coeff3_bar3]
  simp only [genAug,
    coeffAug_monAug e₁ (genMon u) (genMon_ne_zero u),
    coeffAug_monAug e₂ (genMon v) (genMon_ne_zero v),
    coeffAug_monAug e₃ (genMon w) (genMon_ne_zero w)]
  by_cases h1 : e₁ = genMon u <;> by_cases h2 : e₂ = genMon v <;>
    by_cases h3 : e₃ = genMon w <;> simp_all [eq_comm]

lemma coeff3_tripleCocycle (t : TripleIdx) (e₁ e₂ e₃ : ℕ+ →₀ ℕ) :
    coeff3 e₁ e₂ e₃ (tripleCocycle t) =
      if e₁ = genMon (hGen t.1.2.2) ∧ e₂ = genMon (hGen t.1.2.1) ∧
          e₃ = genMon (hGen t.1.1) then 1 else 0 := by
  rw [tripleCocycle_eq_bar3, coeff3_bar3_genAug']

lemma degPart2_cobarDiff_eq_tripleCocycle (t : TripleIdx) (w : CobarTerm 2)
    (hdiff : cobarDiff 2 w = tripleCocycle t) :
    cobarDiff 2 (degPart2 (tripleWeight t) w) = tripleCocycle t := by
  apply cobarTerm3_ext
  intro e₁ e₂ e₃
  by_cases hz : e₁ = 0 ∨ e₂ = 0 ∨ e₃ = 0
  · rcases hz with h | h | h
    · subst h; rw [coeff3_zero_left, coeff3_zero_left]
    · subst h; rw [coeff3_zero_mid, coeff3_zero_mid]
    · subst h; rw [coeff3_zero_right, coeff3_zero_right]
  · push_neg at hz
    rcases hz with ⟨he₁, he₂, he₃⟩
    rw [coeff3_cobarDiff2_degPart2 _ _ _ _ _ he₁ he₂ he₃]
    by_cases hdeg : monDeg e₁ + monDeg e₂ + monDeg e₃ = tripleWeight t
    · rw [if_pos hdeg, hdiff]
    · rw [if_neg hdeg, coeff3_tripleCocycle]
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      apply hdeg
      rw [h1, h2, h3]
      exact tripleWeight_eq_monDeg_hGen t

/-! ### Singleton-pair lifts and their `pi3` comparison -/

noncomputable def liftPairs (P : Finset (Gen × Gen)) : CobarTerm 2 :=
  ∑ ab ∈ P, bar2 (genAug ab.1) (genAug ab.2)

noncomputable def symPairs (P : Finset (Gen × Gen)) : MayE1_2 :=
  ∑ ab ∈ P, Finsupp.single s(ab.1, ab.2) (1 : ZMod 2)

lemma coeff2_finset_sum (s : Finset (CobarTerm 2)) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ (∑ x ∈ s, x) = ∑ x ∈ s, coeff2 e₁ e₂ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma coeff2_sum_family {ι : Type*} (s : Finset ι) (f : ι → CobarTerm 2)
    (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ (∑ i ∈ s, f i) = ∑ i ∈ s, coeff2 e₁ e₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma coeff2_liftPairs_genMon (P : Finset (Gen × Gen)) (g₁ g₂ : Gen) :
    coeff2 (genMon g₁) (genMon g₂) (liftPairs P) = if (g₁, g₂) ∈ P then 1 else 0 := by
  classical
  rw [liftPairs, coeff2_sum_family]
  have hterm : ∀ ab ∈ P,
      coeff2 (genMon g₁) (genMon g₂)
          (bar2 (genAug ab.1) (genAug ab.2)) =
        if ab = (g₁, g₂) then 1 else 0 := by
    intro ab hab
    have h1 : genAug ab.1 = monAug0 (genMon ab.1) := by
      unfold genAug monAug0; rw [dif_neg (genMon_ne_zero ab.1)]
    have h2 : genAug ab.2 = monAug0 (genMon ab.2) := by
      unfold genAug monAug0; rw [dif_neg (genMon_ne_zero ab.2)]
    rw [h1, h2, coeff2_bar2,
      coeffAug_monAug0 (genMon g₁) (genMon ab.1) (genMon_ne_zero ab.1),
      coeffAug_monAug0 (genMon g₂) (genMon ab.2) (genMon_ne_zero ab.2)]
    have hiff1 : (genMon ab.1 = genMon g₁) ↔ ab.1 = g₁ := by
      constructor
      · intro h; exact genMon_inj h
      · intro h; rw [h]
    have hiff2 : (genMon ab.2 = genMon g₂) ↔ ab.2 = g₂ := by
      constructor
      · intro h; exact genMon_inj h
      · intro h; rw [h]
    by_cases hab' : ab = (g₁, g₂)
    · simp [hab']
    · rw [if_neg hab']
      by_cases h1' : ab.1 = g₁
      · have h2' : ab.2 ≠ g₂ := by
          intro heq; apply hab'; exact Prod.ext h1' heq
        rw [if_pos (hiff1.mpr h1'), if_neg (fun h => h2' (hiff2.mp h)), mul_zero]
      · rw [if_neg (fun h => h1' (hiff1.mp h)), zero_mul]
  rw [Finset.sum_congr rfl hterm]
  simpa using Finset.sum_ite_eq' P (g₁, g₂) (fun _ : Gen × Gen => (1 : ZMod 2))

lemma cobarTerm2_ext {u v : CobarTerm 2}
    (h : ∀ e₁ e₂ : ℕ+ →₀ ℕ, coeff2 e₁ e₂ u = coeff2 e₁ e₂ v) : u = v := by
  have hu := supp2_spec u
  have hv := supp2_spec v
  have hs : supp2 u = supp2 v := by
    ext p
    have hp := h p.1 p.2
    constructor
    · intro hpu
      have h1 : coeff2 p.1 p.2 u = 1 := by rw [coeff2_supp2 u p.1 p.2, if_pos hpu]
      have h2 : coeff2 p.1 p.2 v = 1 := hp.symm.trans h1
      by_contra hpv
      rw [coeff2_supp2 v p.1 p.2, if_neg hpv] at h2
      exact zero_ne_one h2
    · intro hpv
      have h1 : coeff2 p.1 p.2 v = 1 := by rw [coeff2_supp2 v p.1 p.2, if_pos hpv]
      have h2 : coeff2 p.1 p.2 u = 1 := hp.trans h1
      by_contra hpu
      rw [coeff2_supp2 u p.1 p.2, if_neg hpu] at h2
      exact zero_ne_one h2
  rw [hu.2, hv.2, hs]

lemma pi3_cobarDiff2_sum_family {ι : Type*} (s : Finset ι) (f : ι → CobarTerm 2)
    (x y z : Gen) :
    pi3 x y z (cobarDiff 2 (∑ i ∈ s, f i)) =
      ∑ i ∈ s, pi3 x y z (cobarDiff 2 (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pi3_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, pi3_add, ih]

lemma mayD1_2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MayE1_2) :
    mayD1_2 (∑ i ∈ s, f i) = ∑ i ∈ s, mayD1_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma pi3_liftPairs_eq_mayD1 (P : Finset (Gen × Gen)) (x y z : Gen) :
    pi3 x y z (cobarDiff 2 (liftPairs P)) =
      (mayD1_2 (symPairs P)) (x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)) := by
  classical
  rw [liftPairs, pi3_cobarDiff2_sum_family]
  have hterm : ∀ ab ∈ P,
      pi3 x y z (cobarDiff 2 (bar2 (genAug ab.1) (genAug ab.2))) =
        (mayD1_2 (Finsupp.single s(ab.1, ab.2) (1 : ZMod 2)))
          (x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)) := by
    intro ab hab
    exact pi3_cobarDiff2_genAug_pair x y z ab.1 ab.2
  rw [Finset.sum_congr rfl hterm]
  rw [symPairs, mayD1_2_finset_sum, finset_sum_finsupp_apply]

/-! ### Support weights and cardinalities for `mayD1_2` on singleton pairs -/

lemma mayWt_genMon_pos (g : Gen) : 1 ≤ mayWt (genMon g) := by
  rw [mayWt_genMon]; have := g.1.pos; omega

noncomputable def msWeight (M : Multiset Gen) : ℕ :=
  (M.map (fun g => mayWt (genMon g))).sum

@[simp] lemma msWeight_zero : msWeight (0 : Multiset Gen) = 0 := by simp [msWeight]

@[simp] lemma msWeight_cons (g : Gen) (M : Multiset Gen) :
    msWeight (g ::ₘ M) = mayWt (genMon g) + msWeight M := by
  simp [msWeight]

lemma msWeight_cons3 (x y z : Gen) :
    msWeight (x ::ₘ y ::ₘ z ::ₘ (0 : Multiset Gen)) =
      mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) := by
  simp [msWeight, add_assoc]

lemma card_d1Split_of_mem_Ioo (p : Gen) {a : ℕ} (ha : a ∈ Finset.Ioo 0 (p.1 : ℕ)) :
    (d1Split p a).card = 2 := by
  have h := splitTriple_mem_Ioo_spec p (hGen 0) ha
  simp only [d1Split, dif_pos h]
  rfl

lemma msWeight_d1Split_of_mem_Ioo (p : Gen) {a : ℕ} (ha : a ∈ Finset.Ioo 0 (p.1 : ℕ)) :
    msWeight (d1Split p a) = mayWt (genMon p) - 1 := by
  have h := splitTriple_mem_Ioo_spec p (hGen 0) ha
  simp [d1Split, dif_pos h, msWeight, mayWt_genMon]
  omega

lemma mayD1_2_single_apply_eq_zero_of_msWeight_ne (p q : Gen) (M : Multiset Gen)
    (hM : msWeight M ≠ mayWt (genMon p) + mayWt (genMon q) - 1) :
    (mayD1_2 (Finsupp.single s(p, q) (1 : ZMod 2))) M = 0 := by
  classical
  rw [mayD1_2_single_apply]
  have hpos_p := mayWt_genMon_pos p
  have hpos_q := mayWt_genMon_pos q
  have h1 : (∑ a ∈ Finset.Ioo 0 (p.1 : ℕ),
      if q ::ₘ d1Split p a = M then (1 : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    intro heq
    apply hM
    rw [← heq, msWeight_cons, msWeight_d1Split_of_mem_Ioo p ha]
    omega
  have h2 : (∑ a ∈ Finset.Ioo 0 (q.1 : ℕ),
      if p ::ₘ d1Split q a = M then (1 : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    intro heq
    apply hM
    rw [← heq, msWeight_cons, msWeight_d1Split_of_mem_Ioo q ha]
    omega
  rw [h1, h2, add_zero]

lemma mayD1_2_single_apply_eq_zero_of_card_ne (p q : Gen) (M : Multiset Gen)
    (hM : M.card ≠ 3) :
    (mayD1_2 (Finsupp.single s(p, q) (1 : ZMod 2))) M = 0 := by
  classical
  rw [mayD1_2_single_apply]
  have h1 : (∑ a ∈ Finset.Ioo 0 (p.1 : ℕ),
      if q ::ₘ d1Split p a = M then (1 : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    intro heq
    apply hM
    rw [← heq, Multiset.card_cons, card_d1Split_of_mem_Ioo p ha]
  have h2 : (∑ a ∈ Finset.Ioo 0 (q.1 : ℕ),
      if p ::ₘ d1Split q a = M then (1 : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    intro heq
    apply hM
    rw [← heq, Multiset.card_cons, card_d1Split_of_mem_Ioo q ha]
  rw [h1, h2, add_zero]

lemma mayD1_2_symPairs_eq_zero_of_msWeight_ne {P : Finset (Gen × Gen)}
    (hP : ∀ ab ∈ P, mayWt (genMon ab.1) + mayWt (genMon ab.2) = 4)
    {M : Multiset Gen} (hM : msWeight M ≠ 3) :
    (mayD1_2 (symPairs P)) M = 0 := by
  classical
  rw [symPairs, mayD1_2_finset_sum, finset_sum_finsupp_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have h4 := hP ab hab
  have hpos1 := mayWt_genMon_pos ab.1
  have hpos2 := mayWt_genMon_pos ab.2
  exact mayD1_2_single_apply_eq_zero_of_msWeight_ne ab.1 ab.2 M (by omega)

lemma mayD1_2_symPairs_eq_zero_of_card_ne {P : Finset (Gen × Gen)}
    {M : Multiset Gen} (hM : M.card ≠ 3) :
    (mayD1_2 (symPairs P)) M = 0 := by
  classical
  rw [symPairs, mayD1_2_finset_sum, finset_sum_finsupp_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  exact mayD1_2_single_apply_eq_zero_of_card_ne ab.1 ab.2 M hM

/-! ### Extracting the weight-four singleton layer of a `CobarTerm 2` -/

lemma eq_genMon_of_isSingleDigit {e : ℕ+ →₀ ℕ} (h : isSingleDigit e) :
    e = genMon (singleDigitOf e h) := by
  conv_lhs => rw [← monOfBitSet_monBitSet e]
  rw [singleDigitOf_spec h, monOfBitSet_singleton]

noncomputable def topSinglePairs (w : CobarTerm 2) : Finset (Gen × Gen) := by
  classical
  exact (supp2 w).biUnion (fun p =>
    if h : mayWt p.1 + mayWt p.2 = 4 ∧ isSingleDigit p.1 ∧ isSingleDigit p.2 then
      {(singleDigitOf p.1 h.2.1, singleDigitOf p.2 h.2.2)}
    else ∅)

lemma mem_topSinglePairs_iff {w : CobarTerm 2}
    (hsingle : ∀ p ∈ supp2 w, mayWt p.1 + mayWt p.2 = 4 →
      isSingleDigit p.1 ∧ isSingleDigit p.2)
    {g₁ g₂ : Gen} :
    (g₁, g₂) ∈ topSinglePairs w ↔
      (genMon g₁, genMon g₂) ∈ supp2 w ∧
        mayWt (genMon g₁) + mayWt (genMon g₂) = 4 := by
  classical
  rw [topSinglePairs]
  constructor
  · intro hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, hp, hmem⟩
    split_ifs at hmem with h
    · have hpair := Finset.mem_singleton.mp hmem
      have h1 : singleDigitOf p.1 h.2.1 = g₁ := (congrArg Prod.fst hpair).symm
      have h2 : singleDigitOf p.2 h.2.2 = g₂ := (congrArg Prod.snd hpair).symm
      have hpeq1 : p.1 = genMon g₁ := by
        rw [eq_genMon_of_isSingleDigit h.2.1, h1]
      have hpeq2 : p.2 = genMon g₂ := by
        rw [eq_genMon_of_isSingleDigit h.2.2, h2]
      rw [← hpeq1, ← hpeq2]
      exact ⟨hp, h.1⟩
    · simp at hmem
  · rintro ⟨hp, hwt⟩
    have hsp := hsingle _ hp hwt
    have hcond : mayWt (genMon g₁) + mayWt (genMon g₂) = 4 ∧
        isSingleDigit (genMon g₁) ∧ isSingleDigit (genMon g₂) :=
      ⟨hwt, isSingleDigit_genMon g₁, isSingleDigit_genMon g₂⟩
    refine Finset.mem_biUnion.mpr ⟨(genMon g₁, genMon g₂), hp, ?_⟩
    rw [dif_pos hcond]
    simp only [Finset.mem_singleton]
    rw [singleDigitOf_genMon, singleDigitOf_genMon]

lemma coeff2_liftPairs_of_genMon (P : Finset (Gen × Gen)) (g₁ g₂ : Gen) :
    coeff2 (genMon g₁) (genMon g₂) (liftPairs P) = if (g₁, g₂) ∈ P then 1 else 0 :=
  coeff2_liftPairs_genMon P g₁ g₂

lemma coeff2_liftPairs_eq_zero_of_not_genMon (P : Finset (Gen × Gen))
    {e₁ e₂ : ℕ+ →₀ ℕ} (h : ¬ ∃ g₁ g₂ : Gen, e₁ = genMon g₁ ∧ e₂ = genMon g₂) :
    coeff2 e₁ e₂ (liftPairs P) = 0 := by
  classical
  rw [liftPairs, coeff2_sum_family]
  apply Finset.sum_eq_zero
  intro ab hab
  have h1 : genAug ab.1 = monAug0 (genMon ab.1) := by
    unfold genAug monAug0; rw [dif_neg (genMon_ne_zero ab.1)]
  have h2 : genAug ab.2 = monAug0 (genMon ab.2) := by
    unfold genAug monAug0; rw [dif_neg (genMon_ne_zero ab.2)]
  rw [h1, h2, coeff2_bar2,
    coeffAug_monAug0 e₁ (genMon ab.1) (genMon_ne_zero ab.1),
    coeffAug_monAug0 e₂ (genMon ab.2) (genMon_ne_zero ab.2)]
  by_cases h1' : genMon ab.1 = e₁
  · by_cases h2' : genMon ab.2 = e₂
    · exfalso; apply h
      exact ⟨ab.1, ab.2, h1'.symm, h2'.symm⟩
    · rw [if_pos h1', if_neg h2', mul_zero]
  · rw [if_neg h1', zero_mul]

lemma filtPart2_wt4_eq_liftPairs_topSinglePairs {w : CobarTerm 2}
    (hsingle : ∀ p ∈ supp2 w, mayWt p.1 + mayWt p.2 = 4 →
      isSingleDigit p.1 ∧ isSingleDigit p.2) :
    filtPart2 (fun p => mayWt p.1 + mayWt p.2 = 4) w =
      liftPairs (topSinglePairs w) := by
  classical
  apply cobarTerm2_ext
  intro e₁ e₂
  rw [coeff2_filtPart2]
  by_cases hs : ∃ g₁ g₂ : Gen, e₁ = genMon g₁ ∧ e₂ = genMon g₂
  · obtain ⟨g₁, g₂, rfl, rfl⟩ := hs
    rw [coeff2_liftPairs_of_genMon]
    have hiff : (g₁, g₂) ∈ topSinglePairs w ↔
        ((genMon g₁, genMon g₂) ∈ supp2 w ∧
          mayWt (genMon g₁) + mayWt (genMon g₂) = 4) :=
      mem_topSinglePairs_iff hsingle
    by_cases h : (g₁, g₂) ∈ topSinglePairs w
    · have h2 := hiff.mp h
      simp only at h2
      rw [if_pos h2, if_pos h]
    · have h2 : ¬ ((genMon g₁, genMon g₂) ∈ supp2 w ∧
          (genMon g₁ = genMon g₁ ∧ genMon g₂ = genMon g₂) ∧
          mayWt (genMon g₁) + mayWt (genMon g₂) = 4) := by
        intro hc; apply h; apply hiff.mpr; exact ⟨hc.1, hc.2.2⟩
      -- avoid exact syntactic mismatch with filtered predicate
      have hp2 : ¬ ((genMon g₁, genMon g₂) ∈ supp2 w ∧
          mayWt (genMon g₁) + mayWt (genMon g₂) = 4) := fun hc => h (hiff.mpr hc)
      simp only [Finset.mem_filter, Prod.mk.injEq, and_true] at *
      rw [if_neg hp2, if_neg h]
  · have hleft : ¬ ((e₁, e₂) ∈ supp2 w ∧ mayWt e₁ + mayWt e₂ = 4) := by
      rintro ⟨hp, hwt⟩
      have hsp := hsingle _ hp hwt
      exact hs ⟨singleDigitOf e₁ hsp.1, singleDigitOf e₂ hsp.2,
        eq_genMon_of_isSingleDigit hsp.1, eq_genMon_of_isSingleDigit hsp.2⟩
    rw [if_neg hleft, coeff2_liftPairs_eq_zero_of_not_genMon (topSinglePairs w) hs]

lemma mayWeightPair_of_mem_symPairs_support {P : Finset (Gen × Gen)}
    (hP : ∀ ab ∈ P, mayWeightPair s(ab.1, ab.2) = 4)
    {q : Sym2 Gen} (hq : q ∈ (symPairs P).support) :
    mayWeightPair q = 4 := by
  classical
  rw [Finsupp.mem_support_iff, symPairs, finset_sum_finsupp_apply] at hq
  have hsome : ∃ ab ∈ P, (Finsupp.single s(ab.1, ab.2) (1 : ZMod 2)) q ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    apply hq
    apply Finset.sum_eq_zero
    intro ab hab
    exact hnone ab hab
  obtain ⟨ab, hab, hter⟩ := hsome
  rw [Finsupp.single_apply] at hter
  have hqeq : q = s(ab.1, ab.2) := by
    by_contra hne
    rw [if_neg (fun h => hne h.symm)] at hter
    exact hter rfl
  rw [hqeq]
  exact hP ab hab

lemma mayTripleClass_apply (t : TripleIdx) (M : Multiset MayGen) :
    mayTripleClass t M =
      if M = hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0 then 1 else 0 := by
  have htgt : ({((1 : ℕ+), t.1.2.2), ((1 : ℕ+), t.1.2.1), ((1 : ℕ+), t.1.1)} : Multiset MayGen) =
      hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0 := by
    simp [hGen]
  unfold mayTripleClass
  rw [Finsupp.single_apply, htgt]
  set T := hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ (0 : Multiset MayGen)
  by_cases h : M = T
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma mayTripleClass_eq_single (t : TripleIdx) :
    mayTripleClass t =
      Finsupp.single (hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0) 1 := by
  apply Finsupp.ext
  intro M
  rw [mayTripleClass_apply, Finsupp.single_apply]
  by_cases h : M = hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma weight4_to_mayD1_aux (t : TripleIdx) (w : CobarTerm 2)
    (hw4 : w ∈ mayFiltTerm2 4) (hdiff : cobarDiff 2 w = tripleCocycle t) :
    ∃ z : MayE1_2,
      (∀ q ∈ z.support, mayWeightPair q = 4) ∧ mayD1_2 z = mayTripleClass t := by
  classical
  let D := tripleWeight t
  let wD := degPart2 D w
  have hDwD : HomogDeg2 D wD := HomogDeg2_degPart2 D w
  have hW4D : MayWtLe2 4 wD := MayWtLe2_degPart2 hw4
  have hdiffD : cobarDiff 2 wD = tripleCocycle t :=
    degPart2_cobarDiff_eq_tripleCocycle t w hdiff
  let p4 : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) → Prop := fun p => mayWt p.1 + mayWt p.2 = 4
  let w4 := filtPart2 p4 wD
  let wlt := filtPart2 (fun p => ¬ p4 p) wD
  have hsplit : wD = w4 + wlt := filtPart2_add_compl p4 wD
  have hHomog4 : HomogDeg2 D w4 := HomogDeg2_filtPart2 p4 hDwD
  have hW4_4 : MayWtLe2 4 w4 := MayWtLe2_filtPart2 p4 hW4D
  have hWlt3 : MayWtLe2 3 wlt := by
    intro e₁ e₂ hne
    have hle : mayWt e₁ + mayWt e₂ ≤ 4 :=
      MayWtLe2_filtPart2 (fun p => ¬ p4 p) hW4D e₁ e₂ hne
    have hmem : ¬ p4 (e₁, e₂) := by
      by_contra hp
      rw [coeff2_filtPart2 (fun p => ¬ p4 p) wD] at hne
      by_cases h : (e₁, e₂) ∈ supp2 wD ∧ ¬ p4 (e₁, e₂)
      · exact h.2 hp
      · rw [if_neg h] at hne
        exact hne rfl
    have hne4 : mayWt e₁ + mayWt e₂ ≠ 4 := by
      intro heq; apply hmem; simpa [p4] using heq
    omega
  have htop4 : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = 4 →
        coeff3 e₁ e₂ e₃ (cobarDiff 2 w4) = 0 := by
    intro e₁ e₂ e₃ he₁ he₂ he₃ hwt4
    have hw4eq : w4 = wD + wlt := eq_add_of_eq_add_zmod2 hsplit
    have hD0 : coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) = 0 := by
      rw [hdiffD, coeff3_tripleCocycle]
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      have hw3 : mayWt e₁ + mayWt e₂ + mayWt e₃ = 3 := by
        rw [h1, h2, h3]
        simp [mayWt_genMon, hGen]
      omega
    have hL0 : coeff3 e₁ e₂ e₃ (cobarDiff 2 wlt) = 0 :=
      coeff3_cobarDiff2_eq_zero_of_mayWt_gt hWlt3 he₁ he₂ he₃ (by omega)
    calc coeff3 e₁ e₂ e₃ (cobarDiff 2 w4)
        = coeff3 e₁ e₂ e₃ (cobarDiff 2 (wD + wlt)) := by rw [hw4eq]
      _ = coeff3 e₁ e₂ e₃ (cobarDiff 2 wD + cobarDiff 2 wlt) := by rw [map_add]
      _ = coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) + coeff3 e₁ e₂ e₃ (cobarDiff 2 wlt) := by
            rw [map_add]
      _ = 0 := by rw [hD0, hL0, add_zero]
  obtain ⟨w', u4, hw'eq, hDw', hW4w', hLe1u4, hdiff'w', hsing⟩ :=
    exists_reduced_top_weight hHomog4 hW4_4 htop4
  -- all weight-4 entries of `w'` are single digits
  have hsingle_top : ∀ p ∈ supp2 w', mayWt p.1 + mayWt p.2 = 4 →
      isSingleDigit p.1 ∧ isSingleDigit p.2 := by
    intro p hp hwt
    have hne : coeff2 p.1 p.2 w' ≠ 0 := (mem_supp2_iff).mp hp
    obtain ⟨g₁, g₂, h1, h2, _⟩ := hsing p.1 p.2 hwt hne
    rw [h1, h2]
    exact ⟨isSingleDigit_genMon g₁, isSingleDigit_genMon g₂⟩
  let P := topSinglePairs w'
  let z := symPairs P
  have hPweight : ∀ ab ∈ P, mayWt (genMon ab.1) + mayWt (genMon ab.2) = 4 := by
    intro ab hab
    have h := (mem_topSinglePairs_iff hsingle_top).mp hab
    exact h.2
  have htopC2 : filtPart2 p4 w' = liftPairs P :=
    filtPart2_wt4_eq_liftPairs_topSinglePairs hsingle_top
  have hWlt'3 : MayWtLe2 3 (filtPart2 (fun p => ¬ p4 p) w') := by
    intro e₁ e₂ hne
    have hle : mayWt e₁ + mayWt e₂ ≤ 4 :=
      MayWtLe2_filtPart2 (fun p => ¬ p4 p) hW4w' e₁ e₂ hne
    have hmem : ¬ p4 (e₁, e₂) := by
      rw [coeff2_filtPart2 (fun p => ¬ p4 p) w' e₁ e₂] at hne
      by_cases h : (e₁, e₂) ∈ supp2 w' ∧ ¬ p4 (e₁, e₂)
      · exact h.2
      · rw [if_neg h] at hne; exact (hne rfl).elim
    have hne4 : mayWt e₁ + mayWt e₂ ≠ 4 := by
      intro heq; apply hmem; simpa [p4] using heq
    omega
  have hsplit' : w' = filtPart2 p4 w' + filtPart2 (fun p => ¬ p4 p) w' :=
    filtPart2_add_compl p4 w'
  -- pi3 comparison at any weight-3 triple
  have hpi3 : ∀ x y zz : Gen,
      mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz) = 3 →
      (mayD1_2 z) (x ::ₘ y ::ₘ zz ::ₘ (0 : Multiset Gen)) =
        pi3 x y zz (tripleCocycle t) := by
    intro x y zz hwt3
    rw [← pi3_liftPairs_eq_mayD1 P x y zz]
    rw [show liftPairs P = filtPart2 p4 w' from htopC2.symm]
    let lower := filtPart2 (fun p => ¬ p4 p) w'
    have hδw' : cobarDiff 2 w' = cobarDiff 2 (filtPart2 p4 w') + cobarDiff 2 lower := by
      conv_lhs => rw [hsplit']
      rw [map_add]
    have hw4formula : cobarDiff 2 w' = cobarDiff 2 w4 := by rw [hdiff'w']
    have hδw4 : cobarDiff 2 w4 = cobarDiff 2 wD + cobarDiff 2 wlt := by
      rw [eq_add_of_eq_add_zmod2 hsplit, map_add]
    have hwt3' : mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz) = 3 := hwt3
    have hWlow : MayWtLe2 (mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz))
        lower := by rw [hwt3]; exact hWlt'3
    have hzero_lower : pi3 x y zz (cobarDiff 2 lower) = 0 :=
      pi3_cobarDiff2_sameWt_eq_zero x y zz lower hWlow
    have hWwlt : MayWtLe2 (mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz))
        wlt := by rw [hwt3]; exact hWlt3
    have hzero_wlt : pi3 x y zz (cobarDiff 2 wlt) = 0 :=
      pi3_cobarDiff2_sameWt_eq_zero x y zz wlt hWwlt
    calc pi3 x y zz (cobarDiff 2 (filtPart2 p4 w'))
        = pi3 x y zz (cobarDiff 2 w') + pi3 x y zz (cobarDiff 2 lower) := by
          conv_lhs => rw [← show filtPart2 p4 w' = filtPart2 p4 w' from rfl]
          -- from hδw' = δtop + δlower => δtop = δw' + δlower
          have htop_eq : cobarDiff 2 (filtPart2 p4 w') = cobarDiff 2 w' + cobarDiff 2 lower :=
            eq_add_of_eq_add_zmod2 hδw'
          rw [htop_eq, pi3_add]
      _ = pi3 x y zz (cobarDiff 2 w') := by rw [hzero_lower, add_zero]
      _ = pi3 x y zz (cobarDiff 2 w4) := by rw [hw4formula]
      _ = pi3 x y zz (cobarDiff 2 wD + cobarDiff 2 wlt) := by rw [hδw4]
      _ = pi3 x y zz (cobarDiff 2 wD) + pi3 x y zz (cobarDiff 2 wlt) := by rw [pi3_add]
      _ = pi3 x y zz (cobarDiff 2 wD) := by rw [hzero_wlt, add_zero]
      _ = pi3 x y zz (tripleCocycle t) := by rw [hdiffD]
  refine ⟨z, ?_, ?_⟩
  · have hPw : ∀ ab ∈ P, mayWeightPair s(ab.1, ab.2) = 4 := by
      intro ab hab
      rw [mayWeightPair_sym2]
      exact hPweight ab hab
    intro q hq
    exact mayWeightPair_of_mem_symPairs_support hPw hq
  · apply Finsupp.ext
    intro M
    by_cases hcard : M.card = 3
    · obtain ⟨x, y, z', rfl⟩ := Multiset.card_eq_three.mp hcard
      -- `{x,y,z}` is x::y::z::0
      have hMcons : ({x, y, z'} : Multiset Gen) = x ::ₘ y ::ₘ z' ::ₘ 0 := by simp
      by_cases hwt : mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z') = 3
      · rw [hMcons, hpi3 x y z' hwt, pi3_target, mayTripleClass_apply]
        congr 1
        apply propext
        rw [permSet_iff_multiset]
        exact eq_comm
      · -- weight not 3: both vanish
        have hL0 : (mayD1_2 z) ({x, y, z'} : Multiset Gen) = 0 := by
          apply mayD1_2_symPairs_eq_zero_of_msWeight_ne hPweight
          rw [show msWeight ({x, y, z'} : Multiset Gen) =
              mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z') by
            rw [show ({x, y, z'} : Multiset Gen) = x ::ₘ y ::ₘ z' ::ₘ 0 by simp]
            exact msWeight_cons3 x y z']
          exact hwt
        have hMne : ({x, y, z'} : Multiset Gen) ≠
            hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0 := by
          intro hEq
          apply hwt
          have h3 : msWeight
              (hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0) = 3 := by
            rw [msWeight_cons3]
            simp [mayWt_genMon, hGen]
          have hMeq : msWeight ({x, y, z'} : Multiset Gen) = 3 := by rw [hEq, h3]
          rw [show ({x, y, z'} : Multiset Gen) = x ::ₘ y ::ₘ z' ::ₘ 0 by simp,
            msWeight_cons3] at hMeq
          exact hMeq
        rw [mayTripleClass_apply, if_neg hMne, hL0]
    · have hL0 : (mayD1_2 z) M = 0 :=
        mayD1_2_symPairs_eq_zero_of_card_ne hcard
      have hMne : M ≠ hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0 := by
        intro hEq
        apply hcard
        rw [hEq]
        simp
      rw [mayTripleClass_apply, if_neg hMne, hL0]

/-! ### Generic weight-`q` singleton layers -/

noncomputable def weightSinglePairs (q : ℕ) (w : CobarTerm 2) : Finset (Gen × Gen) := by
  classical
  exact (supp2 w).biUnion (fun p =>
    if h : mayWt p.1 + mayWt p.2 = q ∧ isSingleDigit p.1 ∧ isSingleDigit p.2 then
      {(singleDigitOf p.1 h.2.1, singleDigitOf p.2 h.2.2)}
    else ∅)

lemma mem_weightSinglePairs_iff {q : ℕ} {w : CobarTerm 2}
    (hsingle : ∀ p ∈ supp2 w, mayWt p.1 + mayWt p.2 = q →
      isSingleDigit p.1 ∧ isSingleDigit p.2)
    {g₁ g₂ : Gen} :
    (g₁, g₂) ∈ weightSinglePairs q w ↔
      (genMon g₁, genMon g₂) ∈ supp2 w ∧
        mayWt (genMon g₁) + mayWt (genMon g₂) = q := by
  classical
  rw [weightSinglePairs]
  constructor
  · intro hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, hp, hmem⟩
    split_ifs at hmem with h
    · have hpair := Finset.mem_singleton.mp hmem
      have h1 : singleDigitOf p.1 h.2.1 = g₁ := (congrArg Prod.fst hpair).symm
      have h2 : singleDigitOf p.2 h.2.2 = g₂ := (congrArg Prod.snd hpair).symm
      have hpeq1 : p.1 = genMon g₁ := by
        rw [eq_genMon_of_isSingleDigit h.2.1, h1]
      have hpeq2 : p.2 = genMon g₂ := by
        rw [eq_genMon_of_isSingleDigit h.2.2, h2]
      rw [← hpeq1, ← hpeq2]
      exact ⟨hp, h.1⟩
    · simp at hmem
  · rintro ⟨hp, hwt⟩
    have hcond : mayWt (genMon g₁) + mayWt (genMon g₂) = q ∧
        isSingleDigit (genMon g₁) ∧ isSingleDigit (genMon g₂) :=
      ⟨hwt, isSingleDigit_genMon g₁, isSingleDigit_genMon g₂⟩
    refine Finset.mem_biUnion.mpr ⟨(genMon g₁, genMon g₂), hp, ?_⟩
    rw [dif_pos hcond]
    simp only [Finset.mem_singleton]
    rw [singleDigitOf_genMon, singleDigitOf_genMon]

lemma filtPart2_wt_eq_liftPairs_weightSinglePairs {q : ℕ} {w : CobarTerm 2}
    (hsingle : ∀ p ∈ supp2 w, mayWt p.1 + mayWt p.2 = q →
      isSingleDigit p.1 ∧ isSingleDigit p.2) :
    filtPart2 (fun p => mayWt p.1 + mayWt p.2 = q) w =
      liftPairs (weightSinglePairs q w) := by
  classical
  apply cobarTerm2_ext
  intro e₁ e₂
  rw [coeff2_filtPart2]
  by_cases hs : ∃ g₁ g₂ : Gen, e₁ = genMon g₁ ∧ e₂ = genMon g₂
  · obtain ⟨g₁, g₂, rfl, rfl⟩ := hs
    rw [coeff2_liftPairs_of_genMon]
    have hiff : (g₁, g₂) ∈ weightSinglePairs q w ↔
        ((genMon g₁, genMon g₂) ∈ supp2 w ∧
          mayWt (genMon g₁) + mayWt (genMon g₂) = q) :=
      mem_weightSinglePairs_iff hsingle
    by_cases h : (g₁, g₂) ∈ weightSinglePairs q w
    · have h2 := hiff.mp h
      simp only at h2
      rw [if_pos h2, if_pos h]
    · have hp2 : ¬ ((genMon g₁, genMon g₂) ∈ supp2 w ∧
          mayWt (genMon g₁) + mayWt (genMon g₂) = q) := fun hc => h (hiff.mpr hc)
      simp only [Finset.mem_filter, Prod.mk.injEq, and_true]
      rw [if_neg hp2, if_neg h]
  · have hleft : ¬ ((e₁, e₂) ∈ supp2 w ∧ mayWt e₁ + mayWt e₂ = q) := by
      rintro ⟨hp, hwt⟩
      have hsp := hsingle _ hp hwt
      exact hs ⟨singleDigitOf e₁ hsp.1, singleDigitOf e₂ hsp.2,
        eq_genMon_of_isSingleDigit hsp.1, eq_genMon_of_isSingleDigit hsp.2⟩
    rw [if_neg hleft, coeff2_liftPairs_eq_zero_of_not_genMon (weightSinglePairs q w) hs]

/-! ### Coefficient formula for `mayD1_1_sym2` via `Split1` -/

noncomputable def d1Pair1 (k : MayGen) (a : ℕ) : Gen :=
  if h : 0 < a ∧ a < (k.1 : ℕ) then
    (((⟨a, h.1⟩ : ℕ+)), (k.1 : ℕ) - a + k.2)
  else (hGen 0)

noncomputable def d1Pair2 (k : MayGen) (a : ℕ) : Gen :=
  if h : 0 < a ∧ a < (k.1 : ℕ) then
    (((⟨(k.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩ : ℕ+)), k.2)
  else (hGen 0)

lemma mayD1GenSym2_eq_sum_d1Pairs (k : MayGen) :
    mayD1GenSym2 k =
      ∑ a ∈ Finset.Ioo 0 (k.1 : ℕ),
        Finsupp.single s(d1Pair1 k a, d1Pair2 k a) (1 : ZMod 2) := by
  unfold mayD1GenSym2
  apply Finset.sum_congr rfl
  intro a ha
  have h := splitTriple_mem_Ioo_spec k (hGen 0) ha
  simp only [d1Pair1, d1Pair2, dif_pos h]

lemma d1Pair1_ne_d1Pair2 {k : MayGen} {a : ℕ} (ha : a ∈ Finset.Ioo 0 (k.1 : ℕ)) :
    d1Pair1 k a ≠ d1Pair2 k a := by
  intro heq
  have hspec := splitTriple_mem_Ioo_spec k (hGen 0) ha
  have h2 : (k.1 : ℕ) - a + k.2 = k.2 := by
    have := congrArg Prod.snd heq
    simpa [d1Pair1, d1Pair2, dif_pos hspec] using this
  omega

lemma split1_of_d1Pair_eq {k : MayGen} {a : ℕ} (ha : a ∈ Finset.Ioo 0 (k.1 : ℕ))
    {g h : Gen} (h1 : d1Pair1 k a = g) (h2 : d1Pair2 k a = h) :
    Split1 k g h := by
  have hspec := splitTriple_mem_Ioo_spec k (hGen 0) ha
  have hp1 : d1Pair1 k a = ((⟨a, hspec.1⟩ : ℕ+), (k.1 : ℕ) - a + k.2) := by
    simp only [d1Pair1, dif_pos hspec]
  have hp2 : d1Pair2 k a =
      ((⟨(k.1 : ℕ) - a, Nat.sub_pos_of_lt hspec.2⟩ : ℕ+), k.2) := by
    simp only [d1Pair2, dif_pos hspec]
  rw [← h1, ← h2, hp1, hp2]
  unfold Split1
  refine ⟨?_, rfl, rfl⟩
  simp only [PNat.mk_coe]
  omega

lemma d1Pair_eq_of_split1 {k g h : Gen} (hs : Split1 k g h) :
    d1Pair1 k (g.1 : ℕ) = g ∧ d1Pair2 k (g.1 : ℕ) = h := by
  rcases hs with ⟨hsum, hh2, hg2⟩
  have hgpos : 0 < (g.1 : ℕ) := g.1.pos
  have hhpos : 0 < (h.1 : ℕ) := h.1.pos
  have hlt : (g.1 : ℕ) < (k.1 : ℕ) := by omega
  have hcond : 0 < (g.1 : ℕ) ∧ (g.1 : ℕ) < (k.1 : ℕ) := ⟨hgpos, hlt⟩
  constructor
  · have hp : d1Pair1 k (g.1 : ℕ) =
        ((⟨(g.1 : ℕ), hgpos⟩ : ℕ+), (k.1 : ℕ) - (g.1 : ℕ) + k.2) := by
      simp only [d1Pair1, dif_pos hcond]
    rw [hp]
    refine Prod.ext ?_ ?_
    · apply PNat.eq; rfl
    · simp only [PNat.mk_coe]; omega
  · have hp : d1Pair2 k (g.1 : ℕ) =
        ((⟨(k.1 : ℕ) - (g.1 : ℕ), Nat.sub_pos_of_lt hlt⟩ : ℕ+), k.2) := by
      simp only [d1Pair2, dif_pos hcond]
    rw [hp]
    refine Prod.ext ?_ ?_
    · apply PNat.eq; simp only [PNat.mk_coe]; omega
    · omega

lemma mayD1GenSym2_apply (k : MayGen) (g h : Gen) :
    mayD1GenSym2 k s(g, h) =
      (if Split1 k g h then (1 : ZMod 2) else 0) +
      (if Split1 k h g then (1 : ZMod 2) else 0) := by
  classical
  rw [mayD1GenSym2_eq_sum_d1Pairs, finset_sum_finsupp_apply]
  have hterm : ∀ a ∈ Finset.Ioo 0 (k.1 : ℕ),
      (Finsupp.single s(d1Pair1 k a, d1Pair2 k a) (1 : ZMod 2)) s(g, h) =
        (if d1Pair1 k a = g ∧ d1Pair2 k a = h then (1 : ZMod 2) else 0) +
        (if d1Pair1 k a = h ∧ d1Pair2 k a = g then (1 : ZMod 2) else 0) := by
    intro a ha
    have heqiff : (s(d1Pair1 k a, d1Pair2 k a) = s(g, h)) ↔
        (d1Pair1 k a = g ∧ d1Pair2 k a = h) ∨
          (d1Pair1 k a = h ∧ d1Pair2 k a = g) := Sym2.eq_iff
    rw [Finsupp.single_apply, if_congr heqiff rfl rfl]
    by_cases hP : d1Pair1 k a = g ∧ d1Pair2 k a = h
    · have hQ : ¬ (d1Pair1 k a = h ∧ d1Pair2 k a = g) := by
        rintro ⟨q1, q2⟩
        have hgh : g = h := hP.1.symm.trans q1
        subst hgh
        exact d1Pair1_ne_d1Pair2 ha (hP.1.trans hP.2.symm)
      rw [if_pos (Or.inl hP), if_pos hP, if_neg hQ, add_zero]
    · by_cases hQ : d1Pair1 k a = h ∧ d1Pair2 k a = g
      · rw [if_pos (Or.inr hQ), if_neg hP, if_pos hQ, zero_add]
      · rw [if_neg (not_or.mpr ⟨hP, hQ⟩), if_neg hP, if_neg hQ, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hs : Split1 k g h
    · have hmem : (g.1 : ℕ) ∈ Finset.Ioo 0 (k.1 : ℕ) := by
        rcases hs with ⟨hsum, _, _⟩
        have hhpos : 0 < (h.1 : ℕ) := h.1.pos
        exact Finset.mem_Ioo.mpr ⟨g.1.pos, by omega⟩
      rw [if_pos hs, Finset.sum_eq_single (g.1 : ℕ)]
      · have hp := d1Pair_eq_of_split1 hs
        rw [hp.1, hp.2]
        simp
      · intro a ha hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hne
        have hspec := splitTriple_mem_Ioo_spec k (hGen 0) ha
        have hd1 : d1Pair1 k a = ((⟨a, hspec.1⟩ : ℕ+), (k.1 : ℕ) - a + k.2) := by
          simp only [d1Pair1, dif_pos hspec]
        have hval : a = (g.1 : ℕ) := by
          have hga := congrArg (fun x : Gen => (x.1 : ℕ)) h1
          rw [hd1] at hga
          simpa using hga
        exact hval
      · intro hnot; exact (hnot hmem).elim
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro a ha
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hs (split1_of_d1Pair_eq ha h1 h2)
  · by_cases hs : Split1 k h g
    · have hmem : (h.1 : ℕ) ∈ Finset.Ioo 0 (k.1 : ℕ) := by
        rcases hs with ⟨hsum, _, _⟩
        have hgpos : 0 < (g.1 : ℕ) := g.1.pos
        exact Finset.mem_Ioo.mpr ⟨h.1.pos, by omega⟩
      rw [if_pos hs, Finset.sum_eq_single (h.1 : ℕ)]
      · have hp := d1Pair_eq_of_split1 hs
        rw [hp.1, hp.2]
        simp
      · intro a ha hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hne
        have hspec := splitTriple_mem_Ioo_spec k (hGen 0) ha
        have hd1 : d1Pair1 k a = ((⟨a, hspec.1⟩ : ℕ+), (k.1 : ℕ) - a + k.2) := by
          simp only [d1Pair1, dif_pos hspec]
        have hval : a = (h.1 : ℕ) := by
          have hga := congrArg (fun x : Gen => (x.1 : ℕ)) h1
          rw [hd1] at hga
          simpa using hga
        exact hval
      · intro hnot; exact (hnot hmem).elim
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro a ha
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hs (split1_of_d1Pair_eq ha h1 h2)

/-! ### Lifting `MayE1_1` and comparing with cobar differentials -/

lemma finsupp_eq_sum_support_single (u : MayE1_1) :
    u = ∑ g ∈ u.support, Finsupp.single g (1 : ZMod 2) := by
  classical
  apply Finsupp.ext
  intro g
  rw [finset_sum_finsupp_apply]
  by_cases hg : g ∈ u.support
  · have hgval : u g ≠ 0 := Finsupp.mem_support_iff.mp hg
    rw [Finset.sum_eq_single g]
    · rw [Finsupp.single_eq_same, zmod2_eq_one_of_ne_zero hgval]
    · intro b hb hbg
      rw [Finsupp.single_eq_of_ne hbg]
    · intro hnot; exact (hnot hg).elim
  · rw [Finsupp.not_mem_support_iff.mp hg]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hbg : b ≠ g := fun h => hg (h ▸ hb)
    rw [Finsupp.single_eq_of_ne hbg]

lemma mayD1_1_sym2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MayE1_1) :
    mayD1_1_sym2 (∑ i ∈ s, f i) = ∑ i ∈ s, mayD1_1_sym2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma mayD1_1_sym2_eq_sum_support (u : MayE1_1) :
    mayD1_1_sym2 u = ∑ k ∈ u.support, mayD1GenSym2 k := by
  conv_lhs => rw [finsupp_eq_sum_support_single u]
  rw [mayD1_1_sym2_finset_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact mayD1_1_sym2_single k

lemma mayD1_1_sym2_apply (u : MayE1_1) (g h : Gen) :
    (mayD1_1_sym2 u) s(g, h) =
      (∑ k ∈ u.support, if Split1 k g h then (1 : ZMod 2) else 0) +
      (∑ k ∈ u.support, if Split1 k h g then (1 : ZMod 2) else 0) := by
  classical
  rw [mayD1_1_sym2_eq_sum_support]
  rw [finset_sum_finsupp_apply]
  have hterm : ∀ k ∈ u.support,
      (mayD1GenSym2 k) s(g, h) =
        (if Split1 k g h then (1 : ZMod 2) else 0) +
        (if Split1 k h g then (1 : ZMod 2) else 0) := by
    intro k hk
    exact mayD1GenSym2_apply k g h
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]

lemma not_split1_self (k g : Gen) : ¬ Split1 k g g := by
  unfold Split1
  rintro ⟨hsum, h2, h3⟩
  have hgpos : 0 < (g.1 : ℕ) := g.1.pos
  omega

lemma mayD1_1_sym2_apply_diag (u : MayE1_1) (g : Gen) :
    (mayD1_1_sym2 u) s(g, g) = 0 := by
  rw [mayD1_1_sym2_apply]
  have h1 : (∑ k ∈ u.support, if Split1 k g g then (1 : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg (not_split1_self k g)]
  rw [h1, add_zero]

noncomputable def liftE1 (u : MayE1_1) : CobarTerm 1 :=
  ∑ g ∈ u.support, bar1 (genAug g)

lemma cobarDiff1_finset_sum {ι : Type*} (s : Finset ι) (f : ι → CobarTerm 1) :
    cobarDiff 1 (∑ i ∈ s, f i) = ∑ i ∈ s, cobarDiff 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma coeff2_cobarDiff1_liftE1 (u : MayE1_1) (g h : Gen) :
    coeff2 (genMon g) (genMon h) (cobarDiff 1 (liftE1 u)) =
      ∑ k ∈ u.support, if Split1 k g h then (1 : ZMod 2) else 0 := by
  classical
  rw [liftE1, cobarDiff1_finset_sum]
  rw [coeff2_sum_family]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff2_cobarDiff1 (genMon_ne_zero g) (genMon_ne_zero h)]
  exact coeffTensor_genMon k g h

lemma symCoeff_cobarDiff1_liftE1 (u : MayE1_1) (g h : Gen) :
    (if g = h then coeff2 (genMon g) (genMon h) (cobarDiff 1 (liftE1 u))
      else coeff2 (genMon g) (genMon h) (cobarDiff 1 (liftE1 u)) +
        coeff2 (genMon h) (genMon g) (cobarDiff 1 (liftE1 u))) =
      (mayD1_1_sym2 u) s(g, h) := by
  rw [mayD1_1_sym2_apply]
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, coeff2_cobarDiff1_liftE1]
    have hsum0 : (∑ k ∈ u.support, if Split1 k g g then (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg (not_split1_self k g)]
    rw [hsum0, add_zero]
  · rw [if_neg hgh, coeff2_cobarDiff1_liftE1, coeff2_cobarDiff1_liftE1]

lemma mayD1_2_symPairs_eq_zero_of_msWeight_ne_general {P : Finset (Gen × Gen)}
    {q : ℕ} (hP : ∀ ab ∈ P, mayWt (genMon ab.1) + mayWt (genMon ab.2) = q)
    {M : Multiset Gen} (hM : msWeight M ≠ q - 1) :
    (mayD1_2 (symPairs P)) M = 0 := by
  classical
  rw [symPairs, mayD1_2_finset_sum, finset_sum_finsupp_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have hq := hP ab hab
  have hpos1 := mayWt_genMon_pos ab.1
  have hpos2 := mayWt_genMon_pos ab.2
  exact mayD1_2_single_apply_eq_zero_of_msWeight_ne ab.1 ab.2 M (by omega)

lemma symPairs_apply (P : Finset (Gen × Gen)) (g h : Gen) :
    (symPairs P) s(g, h) =
      if g = h then (if (g, g) ∈ P then (1 : ZMod 2) else 0)
      else (if (g, h) ∈ P then (1 : ZMod 2) else 0) +
        (if (h, g) ∈ P then (1 : ZMod 2) else 0) := by
  classical
  rw [symPairs, finset_sum_finsupp_apply]
  by_cases hgg : g = h
  · subst hgg
    have hterm : ∀ ab ∈ P,
        (Finsupp.single s(ab.1, ab.2) (1 : ZMod 2)) s(g, g) =
          if ab = (g, g) then (1 : ZMod 2) else 0 := by
      intro ab hab
      rw [Finsupp.single_apply]
      have heqiff : s(ab.1, ab.2) = s(g, g) ↔ ab = (g, g) := by
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Prod.ext h1 h2
          · exact Prod.ext h1 h2
        · intro h; subst h; exact Or.inl ⟨rfl, rfl⟩
      rw [if_congr heqiff rfl rfl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos rfl]
  · have hterm : ∀ ab ∈ P,
        (Finsupp.single s(ab.1, ab.2) (1 : ZMod 2)) s(g, h) =
          (if ab = (g, h) then (1 : ZMod 2) else 0) +
          (if ab = (h, g) then (1 : ZMod 2) else 0) := by
      intro ab hab
      rw [Finsupp.single_apply]
      have heqiff : s(ab.1, ab.2) = s(g, h) ↔
          ab = (g, h) ∨ ab = (h, g) := by
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
        · rintro (h | h)
          · subst h; exact Or.inl ⟨rfl, rfl⟩
          · subst h; exact Or.inr ⟨rfl, rfl⟩
      rw [if_congr heqiff rfl rfl]
      by_cases h1 : ab = (g, h)
      · have h2 : ab ≠ (h, g) := by
          intro h'; rw [h1] at h'; exact hgg (Prod.mk.inj h').1
        rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), add_zero]
      · by_cases h2 : ab = (h, g)
        · rw [if_pos h2, if_neg h1, if_pos (Or.inr h2), zero_add]
        · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_neg hgg]

lemma symZeroWeight_liftPairs_offdiag {P : Finset (Gen × Gen)}
    {g h : Gen} (_hgh : g ≠ h) :
    coeff2 (genMon g) (genMon h) (liftPairs P) +
        coeff2 (genMon h) (genMon g) (liftPairs P) =
      (if (g, h) ∈ P then (1 : ZMod 2) else 0) +
        (if (h, g) ∈ P then (1 : ZMod 2) else 0) := by
  rw [coeff2_liftPairs_genMon, coeff2_liftPairs_genMon]

lemma symCoeff_liftPairs_eq_symPairs (P : Finset (Gen × Gen)) (g h : Gen) :
    (if g = h then coeff2 (genMon g) (genMon h) (liftPairs P)
      else coeff2 (genMon g) (genMon h) (liftPairs P) +
        coeff2 (genMon h) (genMon g) (liftPairs P)) =
      (symPairs P) s(g, h) := by
  by_cases hgg : g = h
  · subst hgg
    rw [if_pos rfl, coeff2_liftPairs_genMon, symPairs_apply, if_pos rfl]
  · rw [if_neg hgg, symPairs_apply, if_neg hgg, coeff2_liftPairs_genMon,
      coeff2_liftPairs_genMon]

/-! ### Coefficient support for `δ(liftE1 u)` -/

lemma coeffTensor_genAug_zero_of_not_gen (k : Gen) {e₁ e₂ : ℕ+ →₀ ℕ}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (h : ¬ ∃ x y : Gen, e₁ = genMon x ∧ e₂ = genMon y) :
    coeffTensor e₁ e₂ (milnorComul (genAug k).1) = 0 := by
  classical
  change coeffTensor e₁ e₂
    (milnorComul (MvPolynomial.monomial (Finsupp.single k.1 (2 ^ k.2)) 1)) = 0
  rw [milnorComul_monomial_gen, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at hb
  by_cases hb0 : b = 0
  · subst hb0
    rw [Nat.sub_zero, zero_add, xi_zero, one_pow, coeffTensor_tmul, MvPolynomial.coeff_one,
      if_neg (fun h => he₂ h.symm), mul_zero]
  · by_cases hbk : b = (k.1 : ℕ)
    · subst hbk
      rw [Nat.sub_self, xi_zero, one_pow, coeffTensor_tmul, MvPolynomial.coeff_one,
        if_neg (fun h => he₁ h.symm), zero_mul]
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      have hblt : b < (k.1 : ℕ) := lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) hbk
      have hI : (k.1 : ℕ) - b ≠ 0 := by omega
      rw [xi_pow_eq_monomial ((k.1 : ℕ) - b) (2 ^ (b + k.2)),
        xi_pow_eq_monomial b (2 ^ k.2), dif_neg hI, dif_neg hb0,
        coeffTensor_tmul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hx : Finsupp.single (⟨(k.1 : ℕ) - b, Nat.pos_of_ne_zero hI⟩ : ℕ+)
            (2 ^ (b + k.2)) =
          genMon ((⟨(k.1 : ℕ) - b, Nat.pos_of_ne_zero hI⟩ : ℕ+), b + k.2) := rfl
      have hy : Finsupp.single (⟨b, hbpos⟩ : ℕ+) (2 ^ k.2) =
          genMon ((⟨b, hbpos⟩ : ℕ+), k.2) := rfl
      rw [hx, hy]
      by_cases h1 : genMon ((⟨(k.1 : ℕ) - b, Nat.pos_of_ne_zero hI⟩ : ℕ+), b + k.2) = e₁
      · by_cases h2 : genMon ((⟨b, hbpos⟩ : ℕ+), k.2) = e₂
        · exfalso; apply h
          exact ⟨_, _, h1.symm, h2.symm⟩
        · rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

lemma coeff2_cobarDiff1_liftE1_eq_zero_of_not_gen (u : MayE1_1) {e₁ e₂ : ℕ+ →₀ ℕ}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (h : ¬ ∃ x y : Gen, e₁ = genMon x ∧ e₂ = genMon y) :
    coeff2 e₁ e₂ (cobarDiff 1 (liftE1 u)) = 0 := by
  classical
  rw [liftE1, cobarDiff1_finset_sum, coeff2_sum_family]
  apply Finset.sum_eq_zero
  intro k hk
  rw [coeff2_cobarDiff1 he₁ he₂]
  exact coeffTensor_genAug_zero_of_not_gen k he₁ he₂ h

/-! ### Symmetry and homogeneity of `liftPairs P + δ(liftE1 u)` -/

lemma SymZeroWeight_liftPairs_add_delta {P : Finset (Gen × Gen)} {u : MayE1_1}
    {W : ℕ} (hu : mayD1_1_sym2 u = symPairs P) :
    SymZeroWeight W (liftPairs P + cobarDiff 1 (liftE1 u)) := by
  classical
  intro g h _
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, map_add, coeff2_liftPairs_genMon, coeff2_cobarDiff1_liftE1]
    have hsum0 : (∑ k ∈ u.support, if Split1 k g g then (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg (not_split1_self k g)]
    rw [hsum0, add_zero]
    have hzdiag : (symPairs P) s(g, g) = 0 := by
      rw [← hu, mayD1_1_sym2_apply_diag]
    rw [symPairs_apply, if_pos rfl] at hzdiag
    exact hzdiag
  · rw [if_neg hgh]
    have htop := symCoeff_liftPairs_eq_symPairs P g h
    rw [if_neg hgh] at htop
    have hdelta := symCoeff_cobarDiff1_liftE1 u g h
    rw [if_neg hgh] at hdelta
    have hA : coeff2 (genMon g) (genMon h) (liftPairs P) +
        coeff2 (genMon h) (genMon g) (liftPairs P) = (symPairs P) s(g, h) := htop
    have hB : coeff2 (genMon g) (genMon h) (cobarDiff 1 (liftE1 u)) +
        coeff2 (genMon h) (genMon g) (cobarDiff 1 (liftE1 u)) =
        (mayD1_1_sym2 u) s(g, h) := hdelta
    change coeff2 (genMon g) (genMon h) (liftPairs P + cobarDiff 1 (liftE1 u)) +
        coeff2 (genMon h) (genMon g) (liftPairs P + cobarDiff 1 (liftE1 u)) = 0
    rw [map_add, map_add]
    calc
      (coeff2 (genMon g) (genMon h) (liftPairs P) +
          coeff2 (genMon g) (genMon h) (cobarDiff 1 (liftE1 u))) +
        (coeff2 (genMon h) (genMon g) (liftPairs P) +
          coeff2 (genMon h) (genMon g) (cobarDiff 1 (liftE1 u)))
          = (coeff2 (genMon g) (genMon h) (liftPairs P) +
              coeff2 (genMon h) (genMon g) (liftPairs P)) +
            (coeff2 (genMon g) (genMon h) (cobarDiff 1 (liftE1 u)) +
              coeff2 (genMon h) (genMon g) (cobarDiff 1 (liftE1 u))) := by abel
      _ = (symPairs P) s(g, h) + (mayD1_1_sym2 u) s(g, h) := by rw [hA, hB]
      _ = 0 := by rw [hu]; exact add_self_zmod2 _

lemma HomogDeg2_liftPairs {P : Finset (Gen × Gen)} {D : ℕ}
    (hP : ∀ ab ∈ P, monDeg (genMon ab.1) + monDeg (genMon ab.2) = D) :
    HomogDeg2 D (liftPairs P) := by
  classical
  intro e₁ e₂ hne
  by_cases hs : ∃ g₁ g₂ : Gen, e₁ = genMon g₁ ∧ e₂ = genMon g₂
  · obtain ⟨g₁, g₂, rfl, rfl⟩ := hs
    rw [coeff2_liftPairs_genMon] at hne
    by_cases hmem : (g₁, g₂) ∈ P
    · rw [if_pos hmem] at hne
      exact hP (g₁, g₂) hmem
    · rw [if_neg hmem] at hne
      exact (hne rfl).elim
  · rw [coeff2_liftPairs_eq_zero_of_not_genMon P hs] at hne
    exact (hne rfl).elim

lemma MayWtLe2_liftPairs {P : Finset (Gen × Gen)} {W : ℕ}
    (hP : ∀ ab ∈ P, mayWt (genMon ab.1) + mayWt (genMon ab.2) = W) :
    MayWtLe2 W (liftPairs P) := by
  classical
  intro e₁ e₂ hne
  by_cases hs : ∃ g₁ g₂ : Gen, e₁ = genMon g₁ ∧ e₂ = genMon g₂
  · obtain ⟨g₁, g₂, rfl, rfl⟩ := hs
    rw [coeff2_liftPairs_genMon] at hne
    by_cases hmem : (g₁, g₂) ∈ P
    · rw [if_pos hmem] at hne
      exact le_of_eq (hP (g₁, g₂) hmem)
    · rw [if_neg hmem] at hne
      exact (hne rfl).elim
  · rw [coeff2_liftPairs_eq_zero_of_not_genMon P hs] at hne
    exact (hne rfl).elim

lemma exists_mem_of_finset_sum_zmod2_ne_zero {ι : Type*} (s : Finset ι)
    (f : ι → ZMod 2) (h : (∑ i ∈ s, f i) ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 := by
  classical
  by_contra hc
  push_neg at hc
  apply h
  apply Finset.sum_eq_zero
  intro i hi
  exact hc i hi

lemma Split1_mayWt {k x y : Gen} (hs : Split1 k x y) :
    mayWt (genMon x) + mayWt (genMon y) = mayWt (genMon k) - 1 := by
  rcases hs with ⟨hsum, hy2, hx2⟩
  rw [mayWt_genMon, mayWt_genMon, mayWt_genMon]
  have hxpos : 0 < (x.1 : ℕ) := x.1.pos
  have hypos : 0 < (y.1 : ℕ) := y.1.pos
  have hkpos : 0 < (k.1 : ℕ) := k.1.pos
  omega

lemma Split1_monDeg {k x y : Gen} (hs : Split1 k x y) :
    monDeg (genMon x) + monDeg (genMon y) = monDeg (genMon k) := by
  have hne : coeffTensor (genMon x) (genMon y) (milnorComul (genAug k).1) ≠ 0 := by
    rw [coeffTensor_genMon, if_pos hs]
    exact one_ne_zero
  have hne' : coeffTensor (genMon x) (genMon y)
      (milnorComul (MvPolynomial.monomial (genMon k) (1 : ZMod 2))) ≠ 0 := hne
  exact (milnorComul_monDeg_and_mayWt (genMon k) (genMon x) (genMon y) hne').1

lemma HomogDeg2_cobarDiff1_liftE1 {u : MayE1_1} {D : ℕ}
    (hu : ∀ g ∈ u.support, mayGenDeg g = D) :
    HomogDeg2 D (cobarDiff 1 (liftE1 u)) := by
  classical
  intro e₁ e₂ hne
  by_cases he₁ : e₁ = 0
  · subst he₁; rw [coeff2_zero_left] at hne; exact (hne rfl).elim
  by_cases he₂ : e₂ = 0
  · subst he₂; rw [coeff2_zero_right] at hne; exact (hne rfl).elim
  by_cases hs : ∃ x y : Gen, e₁ = genMon x ∧ e₂ = genMon y
  · obtain ⟨x, y, rfl, rfl⟩ := hs
    rw [coeff2_cobarDiff1_liftE1] at hne
    obtain ⟨k, hk, hterm⟩ := exists_mem_of_finset_sum_zmod2_ne_zero u.support
      (fun k => if Split1 k x y then (1 : ZMod 2) else 0) hne
    have hsplit : Split1 k x y := by
      by_contra hno
      rw [if_neg hno] at hterm
      exact hterm rfl
    rw [Split1_monDeg hsplit]
    have hkdeg : monDeg (genMon k) = D := by
      have := hu k hk
      rwa [mayGenDeg_eq_monDeg_genMon] at this
    exact hkdeg
  · rw [coeff2_cobarDiff1_liftE1_eq_zero_of_not_gen u he₁ he₂ hs] at hne
    exact (hne rfl).elim

lemma MayWtLe2_cobarDiff1_liftE1 {u : MayE1_1} {p : ℕ}
    (hu : ∀ g ∈ u.support, mayGenWeight g = p + 1) :
    MayWtLe2 p (cobarDiff 1 (liftE1 u)) := by
  classical
  intro e₁ e₂ hne
  by_cases he₁ : e₁ = 0
  · subst he₁; rw [coeff2_zero_left] at hne; exact (hne rfl).elim
  by_cases he₂ : e₂ = 0
  · subst he₂; rw [coeff2_zero_right] at hne; exact (hne rfl).elim
  by_cases hs : ∃ x y : Gen, e₁ = genMon x ∧ e₂ = genMon y
  · obtain ⟨x, y, rfl, rfl⟩ := hs
    rw [coeff2_cobarDiff1_liftE1] at hne
    obtain ⟨k, hk, hterm⟩ := exists_mem_of_finset_sum_zmod2_ne_zero u.support
      (fun k => if Split1 k x y then (1 : ZMod 2) else 0) hne
    have hsplit : Split1 k x y := by
      by_contra hno
      rw [if_neg hno] at hterm
      exact hterm rfl
    rw [Split1_mayWt hsplit]
    have hkw := hu k hk
    have hkw' : mayWt (genMon k) = p + 1 := by
      rw [← mayGenWeight_eq_mayWt_genMon]
      exact hkw
    omega
  · rw [coeff2_cobarDiff1_liftE1_eq_zero_of_not_gen u he₁ he₂ hs] at hne
    exact (hne rfl).elim

lemma mayD1_2_symPairs_eq_zero_general {P : Finset (Gen × Gen)}
    (hP : ∀ ab ∈ P, ∃ q : ℕ, mayWt (genMon ab.1) + mayWt (genMon ab.2) = q) :
    True := trivial

lemma exists_mem_symPairs_support {P : Finset (Gen × Gen)} {q : Sym2 Gen}
    (hq : q ∈ (symPairs P).support) :
    ∃ ab ∈ P, q = s(ab.1, ab.2) := by
  classical
  rw [Finsupp.mem_support_iff, symPairs, finset_sum_finsupp_apply] at hq
  obtain ⟨ab, hab, hterm⟩ := exists_mem_of_finset_sum_zmod2_ne_zero P
    (fun ab => (Finsupp.single s(ab.1, ab.2) (1 : ZMod 2)) q) hq
  refine ⟨ab, hab, ?_⟩
  rw [Finsupp.single_apply] at hterm
  by_contra hne
  rw [if_neg (fun h' => hne h'.symm)] at hterm
  exact hterm rfl

lemma mayD1_2_symPairs_eq_zero_of_reduced {t : TripleIdx} {p : ℕ}
    {w2 wp wlt : CobarTerm 2} (hp : 5 ≤ p)
    (htopEq : filtPart2 (fun r => mayWt r.1 + mayWt r.2 = p) w2 =
      liftPairs (weightSinglePairs p w2))
    (hsingle : ∀ r ∈ supp2 w2, mayWt r.1 + mayWt r.2 = p →
      isSingleDigit r.1 ∧ isSingleDigit r.2)
    (hdiffw2 : cobarDiff 2 w2 = cobarDiff 2 wp)
    (hδwp : cobarDiff 2 wp = tripleCocycle t + cobarDiff 2 wlt)
    (hWlt : MayWtLe2 (p - 1) wlt)
    (hlowerW : MayWtLe2 (p - 1)
      (filtPart2 (fun r => ¬ (mayWt r.1 + mayWt r.2 = p)) w2)) :
    mayD1_2 (symPairs (weightSinglePairs p w2)) = 0 := by
  classical
  let P := weightSinglePairs p w2
  have hPweight : ∀ ab ∈ P, mayWt (genMon ab.1) + mayWt (genMon ab.2) = p := by
    intro ab hab
    exact ((mem_weightSinglePairs_iff hsingle).mp hab).2
  apply Finsupp.ext
  intro M
  have hTweight : msWeight (hGen t.1.2.2 ::ₘ hGen t.1.2.1 ::ₘ hGen t.1.1 ::ₘ 0) = 3 := by
    rw [msWeight_cons3]
    simp [mayWt_genMon, hGen]
  by_cases hcard : M.card = 3
  · obtain ⟨x, y, zz, rfl⟩ := Multiset.card_eq_three.mp hcard
    have hMcons : ({x, y, zz} : Multiset Gen) = x ::ₘ y ::ₘ zz ::ₘ 0 := by simp
    by_cases hwt : msWeight ({x, y, zz} : Multiset Gen) = p - 1
    · have hwt3 : mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz) = p - 1 := by
        rw [hMcons, msWeight_cons3] at hwt
        exact hwt
      rw [hMcons]
      rw [← pi3_liftPairs_eq_mayD1 P x y zz]
      rw [show liftPairs P =
          filtPart2 (fun r => mayWt r.1 + mayWt r.2 = p) w2 from htopEq.symm]
      let top := filtPart2 (fun r => mayWt r.1 + mayWt r.2 = p) w2
      let lower := filtPart2 (fun r => ¬ (mayWt r.1 + mayWt r.2 = p)) w2
      have hsplit : w2 = top + lower := filtPart2_add_compl
        (fun r => mayWt r.1 + mayWt r.2 = p) w2
      have hδw2 : cobarDiff 2 w2 = cobarDiff 2 top + cobarDiff 2 lower := by
        conv_lhs => rw [hsplit]
        rw [map_add]
      have hδtop : cobarDiff 2 top = cobarDiff 2 w2 + cobarDiff 2 lower :=
        eq_add_of_eq_add_zmod2 hδw2
      have hlowerW' : MayWtLe2
          (mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz)) lower := by
        rw [hwt3]; exact hlowerW
      have hzero_lower : pi3 x y zz (cobarDiff 2 lower) = 0 :=
        pi3_cobarDiff2_sameWt_eq_zero x y zz lower hlowerW'
      have hWlt' : MayWtLe2
          (mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon zz)) wlt := by
        rw [hwt3]; exact hWlt
      have hzero_wlt : pi3 x y zz (cobarDiff 2 wlt) = 0 :=
        pi3_cobarDiff2_sameWt_eq_zero x y zz wlt hWlt'
      have hpi3_target : pi3 x y zz (tripleCocycle t) = 0 := by
        rw [pi3_target]
        rw [if_neg]
        intro hmem
        have hmul := (permSet_iff_multiset (hGen t.1.2.2) (hGen t.1.2.1)
          (hGen t.1.1) x y zz).mp hmem
        have hms := congrArg msWeight hmul
        have hMsw : msWeight (x ::ₘ y ::ₘ zz ::ₘ 0) = p - 1 := by
          rwa [← hMcons]
        rw [hTweight, hMsw] at hms
        omega
      rw [hδtop, pi3_add, hdiffw2, hδwp, pi3_add, hpi3_target, hzero_wlt,
        zero_add, hzero_lower, add_zero]
      simp
    · simpa using mayD1_2_symPairs_eq_zero_of_msWeight_ne_general hPweight hwt
  · simpa using mayD1_2_symPairs_eq_zero_of_card_ne hcard

lemma homogDeg2_add {D : ℕ} {u v : CobarTerm 2}
    (h1 : HomogDeg2 D u) (h2 : HomogDeg2 D v) : HomogDeg2 D (u + v) := by
  intro e₁ e₂ hne
  rw [map_add] at hne
  by_cases hu : coeff2 e₁ e₂ u ≠ 0
  · exact h1 e₁ e₂ hu
  · push_neg at hu
    rw [hu, zero_add] at hne
    exact h2 e₁ e₂ hne

lemma mayWtLe2_add {W : ℕ} {u v : CobarTerm 2}
    (h1 : MayWtLe2 W u) (h2 : MayWtLe2 W v) : MayWtLe2 W (u + v) := by
  intro e₁ e₂ hne
  rw [map_add] at hne
  by_cases hu : coeff2 e₁ e₂ u ≠ 0
  · exact h1 e₁ e₂ hu
  · push_neg at hu
    rw [hu, zero_add] at hne
    exact h2 e₁ e₂ hne

lemma descent_ge5_aux (t : TripleIdx) (p : ℕ) (hp : 5 ≤ p) (w : CobarTerm 2)
    (hw : w ∈ mayFiltTerm2 p) (hdiff : cobarDiff 2 w = tripleCocycle t) :
    ∃ z : MayE1_2,
      (∀ q ∈ z.support, mayWeightPair q = p ∧ mayDegPair q = tripleWeight t) ∧
      mayD1_2 z = 0 ∧
      ((∃ u : MayE1_1,
          (∀ g ∈ u.support, mayGenWeight g = p + 1 ∧ mayGenDeg g = tripleWeight t) ∧
          mayD1_1_sym2 u = z) →
        ∃ w' : CobarTerm 2, w' ∈ mayFiltTerm2 (p - 1) ∧
          cobarDiff 2 w' = tripleCocycle t) := by
  classical
  let D := tripleWeight t
  let wD := degPart2 D w
  have hDwD : HomogDeg2 D wD := HomogDeg2_degPart2 D w
  have hWpD : MayWtLe2 p wD := MayWtLe2_degPart2 hw
  have hdiffD : cobarDiff 2 wD = tripleCocycle t :=
    degPart2_cobarDiff_eq_tripleCocycle t w hdiff
  let pp : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) → Prop := fun r => mayWt r.1 + mayWt r.2 = p
  let wp := filtPart2 pp wD
  let wlt := filtPart2 (fun r => ¬ pp r) wD
  have hsplit : wD = wp + wlt := filtPart2_add_compl pp wD
  have hHomogwp : HomogDeg2 D wp := HomogDeg2_filtPart2 pp hDwD
  have hWpwp : MayWtLe2 p wp := MayWtLe2_filtPart2 pp hWpD
  have hWlt : MayWtLe2 (p - 1) wlt := by
    intro e₁ e₂ hne
    have hle : mayWt e₁ + mayWt e₂ ≤ p :=
      MayWtLe2_filtPart2 (fun r => ¬ pp r) hWpD e₁ e₂ hne
    have hmem : ¬ pp (e₁, e₂) := by
      rw [coeff2_filtPart2 (fun r => ¬ pp r) wD e₁ e₂] at hne
      by_cases h : (e₁, e₂) ∈ supp2 wD ∧ ¬ pp (e₁, e₂)
      · exact h.2
      · rw [if_neg h] at hne; exact (hne rfl).elim
    have hne_p : mayWt e₁ + mayWt e₂ ≠ p := by
      intro heq; exact hmem (by simpa [pp] using heq)
    omega
  have heqwp : wp = wD + wlt := eq_add_of_eq_add_zmod2 hsplit
  have hδwp : cobarDiff 2 wp = tripleCocycle t + cobarDiff 2 wlt := by
    rw [heqwp, map_add, hdiffD]
  have htop_p : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = p →
        coeff3 e₁ e₂ e₃ (cobarDiff 2 wp) = 0 := by
    intro e₁ e₂ e₃ he₁ he₂ he₃ hwtp
    have hD0 : coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) = 0 := by
      rw [hdiffD, coeff3_tripleCocycle]
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      have hw3 : mayWt e₁ + mayWt e₂ + mayWt e₃ = 3 := by
        rw [h1, h2, h3]
        simp [mayWt_genMon, hGen]
      omega
    have hL0 : coeff3 e₁ e₂ e₃ (cobarDiff 2 wlt) = 0 :=
      coeff3_cobarDiff2_eq_zero_of_mayWt_gt hWlt he₁ he₂ he₃ (by omega)
    have hcd : coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) =
        coeff3 e₁ e₂ e₃ (cobarDiff 2 wp) +
          coeff3 e₁ e₂ e₃ (cobarDiff 2 wlt) := by
      rw [hsplit, map_add, map_add]
    rw [hD0, hL0, add_zero] at hcd
    exact hcd.symm
  obtain ⟨w2, uredu, hw2eq, hDw2, hWpw2, hLe1uredu, hdiffw2, hsing2⟩ :=
    exists_reduced_top_weight hHomogwp hWpwp htop_p
  have hsingle2 : ∀ r ∈ supp2 w2, mayWt r.1 + mayWt r.2 = p →
      isSingleDigit r.1 ∧ isSingleDigit r.2 := by
    intro r hr hwt
    have hne : coeff2 r.1 r.2 w2 ≠ 0 := (mem_supp2_iff).mp hr
    obtain ⟨g₁, g₂, h1, h2, _⟩ := hsing2 r.1 r.2 hwt hne
    rw [h1, h2]
    exact ⟨isSingleDigit_genMon g₁, isSingleDigit_genMon g₂⟩
  let P := weightSinglePairs p w2
  let z := symPairs P
  have hPweight : ∀ ab ∈ P, mayWt (genMon ab.1) + mayWt (genMon ab.2) = p := by
    intro ab hab
    exact ((mem_weightSinglePairs_iff hsingle2).mp hab).2
  have hPdeg : ∀ ab ∈ P, monDeg (genMon ab.1) + monDeg (genMon ab.2) = D := by
    intro ab hab
    have hmem := ((mem_weightSinglePairs_iff hsingle2).mp hab).1
    have hne : coeff2 (genMon ab.1) (genMon ab.2) w2 ≠ 0 := (mem_supp2_iff).mp hmem
    exact hDw2 _ _ hne
  have htopEq : filtPart2 (fun r => mayWt r.1 + mayWt r.2 = p) w2 = liftPairs P :=
    filtPart2_wt_eq_liftPairs_weightSinglePairs (q := p) hsingle2
  have hlowerW : MayWtLe2 (p - 1)
      (filtPart2 (fun r => ¬ (mayWt r.1 + mayWt r.2 = p)) w2) := by
    intro e₁ e₂ hne
    have hle : mayWt e₁ + mayWt e₂ ≤ p :=
      MayWtLe2_filtPart2 (fun r => ¬ (mayWt r.1 + mayWt r.2 = p)) hWpw2 e₁ e₂ hne
    have hmem : ¬ (mayWt e₁ + mayWt e₂ = p) := by
      rw [coeff2_filtPart2 (fun r => ¬ (mayWt r.1 + mayWt r.2 = p)) w2 e₁ e₂] at hne
      by_cases h : (e₁, e₂) ∈ supp2 w2 ∧ ¬ (mayWt e₁ + mayWt e₂ = p)
      · exact h.2
      · rw [if_neg h] at hne; exact (hne rfl).elim
    omega
  have hd1z : mayD1_2 z = 0 :=
    mayD1_2_symPairs_eq_zero_of_reduced hp htopEq hsingle2 hdiffw2 hδwp hWlt hlowerW
  refine ⟨z, ?_, hd1z, ?_⟩
  · intro q hq
    obtain ⟨ab, hab, hqeq⟩ := exists_mem_symPairs_support hq
    rw [hqeq]
    constructor
    · rw [mayWeightPair_sym2]
      exact hPweight ab hab
    · rw [mayDegPair_sym2]
      exact hPdeg ab hab
  · rintro ⟨u, huSupp, huD1⟩
    let U := liftE1 u
    have hδUdeg : HomogDeg2 D (cobarDiff 1 U) := by
      apply HomogDeg2_cobarDiff1_liftE1
      intro g hg
      exact (huSupp g hg).2
    have hδUw : MayWtLe2 p (cobarDiff 1 U) := by
      apply MayWtLe2_cobarDiff1_liftE1
      intro g hg
      exact (huSupp g hg).1
    have hVdeg : HomogDeg2 D (liftPairs P + cobarDiff 1 U) :=
      homogDeg2_add (HomogDeg2_liftPairs hPdeg) hδUdeg
    have hVw : MayWtLe2 p (liftPairs P + cobarDiff 1 U) :=
      mayWtLe2_add (MayWtLe2_liftPairs hPweight) hδUw
    have hVsym : SymZeroWeight p (liftPairs P + cobarDiff 1 U) :=
      SymZeroWeight_liftPairs_add_delta huD1
    let top := liftPairs P
    let lower := filtPart2 (fun r => ¬ (mayWt r.1 + mayWt r.2 = p)) w2
    have hw2split : w2 = top + lower := by
      calc w2 = filtPart2 (fun r => mayWt r.1 + mayWt r.2 = p) w2 + lower :=
            filtPart2_add_compl (fun r => mayWt r.1 + mayWt r.2 = p) w2
        _ = top + lower := by rw [htopEq]
    have hδw2_split : cobarDiff 2 w2 = cobarDiff 2 top + cobarDiff 2 lower := by
      rw [hw2split, map_add]
    have hδtop_eq : cobarDiff 2 top = cobarDiff 2 w2 + cobarDiff 2 lower :=
      eq_add_of_eq_add_zmod2 hδw2_split
    have htopV : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
        mayWt e₁ + mayWt e₂ + mayWt e₃ = p →
          coeff3 e₁ e₂ e₃ (cobarDiff 2 (liftPairs P + cobarDiff 1 U)) = 0 := by
      intro e₁ e₂ e₃ he₁ he₂ he₃ hwtp
      have hδV : cobarDiff 2 (liftPairs P + cobarDiff 1 U) = cobarDiff 2 top := by
        change cobarDiff 2 (top + cobarDiff 1 U) = cobarDiff 2 top
        rw [map_add]
        have h0 : cobarDiff 2 (cobarDiff 1 U) = 0 := cobarDiff2_comp_cobarDiff1 U
        rw [h0, add_zero]
      rw [hδV]
      have hL0 : coeff3 e₁ e₂ e₃ (cobarDiff 2 lower) = 0 :=
        coeff3_cobarDiff2_eq_zero_of_mayWt_gt hlowerW he₁ he₂ he₃ (by omega)
      have hWlt0 : coeff3 e₁ e₂ e₃ (cobarDiff 2 wlt) = 0 :=
        coeff3_cobarDiff2_eq_zero_of_mayWt_gt hWlt he₁ he₂ he₃ (by omega)
      have hT0 : coeff3 e₁ e₂ e₃ (tripleCocycle t) = 0 := by
        rw [coeff3_tripleCocycle]
        rw [if_neg]
        rintro ⟨h1, h2, h3⟩
        have hw3 : mayWt e₁ + mayWt e₂ + mayWt e₃ = 3 := by
          rw [h1, h2, h3]
          simp [mayWt_genMon, hGen]
        omega
      have hcd : coeff3 e₁ e₂ e₃ (cobarDiff 2 w2) = 0 := by
        rw [hdiffw2, hδwp]
        have hadd : coeff3 e₁ e₂ e₃ (tripleCocycle t + cobarDiff 2 wlt) =
            coeff3 e₁ e₂ e₃ (tripleCocycle t) +
              coeff3 e₁ e₂ e₃ (cobarDiff 2 wlt) :=
          LinearMap.map_add (coeff3 e₁ e₂ e₃) _ _
        rw [hadd, hT0, hWlt0, add_zero]
      rw [hδtop_eq]
      have hadd2 : coeff3 e₁ e₂ e₃ (cobarDiff 2 w2 + cobarDiff 2 lower) =
          coeff3 e₁ e₂ e₃ (cobarDiff 2 w2) +
            coeff3 e₁ e₂ e₃ (cobarDiff 2 lower) :=
        LinearMap.map_add (coeff3 e₁ e₂ e₃) _ _
      rw [hadd2, hcd, hL0, add_zero]
    obtain ⟨u1, hV1deg, hV1w, hV1diff⟩ :=
      exists_lower_weight_of_sym hVdeg hVw htopV hVsym
    refine ⟨(liftPairs P + cobarDiff 1 U + cobarDiff 1 u1) + (lower + wlt), ?_, ?_⟩
    · apply (mem_mayFiltTerm2_iff (p - 1) _).mpr
      intro e₁ e₂ hgt
      by_contra hne
      have h1 : MayWtLe2 (p - 1)
          (liftPairs P + cobarDiff 1 U + cobarDiff 1 u1) := by
        have hre : liftPairs P + cobarDiff 1 U + cobarDiff 1 u1 =
            (liftPairs P + cobarDiff 1 U) + cobarDiff 1 u1 := rfl
        rw [hre]
        exact hV1w
      have h2 : MayWtLe2 (p - 1) (lower + wlt) := mayWtLe2_add hlowerW hWlt
      have hsum := mayWtLe2_add h1 h2 e₁ e₂ hne
      omega
    · have hδV : cobarDiff 2 (liftPairs P + cobarDiff 1 U) = cobarDiff 2 top := by
        change cobarDiff 2 (top + cobarDiff 1 U) = cobarDiff 2 top
        rw [map_add]
        have h0 : cobarDiff 2 (cobarDiff 1 U) = 0 := cobarDiff2_comp_cobarDiff1 U
        rw [h0, add_zero]
      have hV1diff' : cobarDiff 2 (liftPairs P + cobarDiff 1 U + cobarDiff 1 u1) =
          cobarDiff 2 (liftPairs P + cobarDiff 1 U) := hV1diff
      have hδtop_eq' : cobarDiff 2 top = cobarDiff 2 w2 + cobarDiff 2 lower := hδtop_eq
      have hδ1 : cobarDiff 2 ((liftPairs P + cobarDiff 1 U + cobarDiff 1 u1) + (lower + wlt)) =
          cobarDiff 2 (liftPairs P + cobarDiff 1 U) +
            cobarDiff 2 lower + cobarDiff 2 wlt := by
        have hδu1zero : cobarDiff 2 (cobarDiff 1 u1) = 0 := cobarDiff2_comp_cobarDiff1 u1
        calc
          cobarDiff 2 ((liftPairs P + cobarDiff 1 U + cobarDiff 1 u1) + (lower + wlt))
              = cobarDiff 2 (liftPairs P + cobarDiff 1 U + cobarDiff 1 u1) +
                  cobarDiff 2 (lower + wlt) := by
                    exact LinearMap.map_add (cobarDiff 2) _ _
          _ = (cobarDiff 2 (liftPairs P + cobarDiff 1 U) + cobarDiff 2 (cobarDiff 1 u1)) +
                (cobarDiff 2 lower + cobarDiff 2 wlt) := by
                    rw [LinearMap.map_add (cobarDiff 2) (liftPairs P + cobarDiff 1 U)
                        (cobarDiff 1 u1), LinearMap.map_add (cobarDiff 2) lower wlt]
          _ = cobarDiff 2 (liftPairs P + cobarDiff 1 U) +
                cobarDiff 2 lower + cobarDiff 2 wlt := by
                    rw [hδu1zero, add_zero]
                    abel
      rw [hδ1, hδV, hδtop_eq', hdiffw2, hδwp]
      calc
        tripleCocycle t + cobarDiff 2 wlt + cobarDiff 2 lower +
              cobarDiff 2 lower + cobarDiff 2 wlt
            = tripleCocycle t +
                (cobarDiff 2 wlt + cobarDiff 2 wlt) +
                (cobarDiff 2 lower + cobarDiff 2 lower) := by abel
        _ = tripleCocycle t + 0 + 0 := by rw [add_self_zmod2, add_self_zmod2]
        _ = tripleCocycle t := by rw [add_zero, add_zero]

/-- The May filtration descent bundle for `M2E3C1`. -/
noncomputable def bundle : MayDescentBundle where
  no_coboundary_le3 := fun t w hw hdiff => no_coboundary_le3_aux t w hw hdiff
  weight4_to_mayD1 := fun t w hw hdiff => weight4_to_mayD1_aux t w hw hdiff
  descent_ge5 := fun t p hp w hw hdiff => descent_ge5_aux t p hp w hw hdiff
