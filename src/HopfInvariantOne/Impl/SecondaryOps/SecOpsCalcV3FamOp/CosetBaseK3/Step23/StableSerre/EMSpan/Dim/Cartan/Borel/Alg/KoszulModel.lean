import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

/-!
# Algebraic Koszul Model Spectral Sequence for Borel's Transgression Theorem

Constructs the page-by-page Koszul model `KPage c r p q` with differential `dK`,
projection `projK : KPage c r p q →ₗ KPage c (r + 1) p q`, inclusion `inclK`,
and explicit characteristic-2 contracting homotopy `hK` proving
`dK (hK u) + hK (dK u) = u + inclK (projK u)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.KoszulModel

open scoped Classical
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

noncomputable section

/-- Linear order on `GenIdx c` induced by `genIdxLE`. -/
def genIdxLinearOrder (c : ℕ → ℕ) : LinearOrder (GenIdx c) where
  le := genIdxLE (c := c)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b d hab hbd := @IsTrans.trans _ (genIdxLE (c := c)) instIsTransGenIdxLE a b d hab hbd
  le_antisymm a b hab hba := @IsAntisymm.antisymm _ (genIdxLE (c := c)) instIsAntisymmGenIdxLE a b hab hba
  le_total a b := @IsTotal.total _ (genIdxLE (c := c)) instIsTotalGenIdxLE a b
  decidableLE := instDecidableRelGenIdxLE

/-- Basis monomials of the `r`-th page `K_r^{p,q}` of the Koszul model. -/
@[ext]
structure KMonom (c : ℕ → ℕ) (r p q : ℕ) where
  m : GenIdx c →₀ ℕ
  s : Finset (GenIdx c)
  hm_ge : ∀ i ∈ m.support, r ≤ i.1 + 1
  hs_ge : ∀ i ∈ s, r ≤ i.1 + 1
  hm_deg : m.sum (fun i e => e * (i.1 + 1)) = p
  hs_deg : ∑ i ∈ s, i.1 = q

/-- The `(p, q)` bidegree piece of the `r`-th Koszul page over `ℤ₂`. -/
abbrev KPage (c : ℕ → ℕ) (r p q : ℕ) : Type :=
  KMonom c r p q →₀ ZMod 2

/-- Active degree-`r` indices in a Koszul monomial `(m, s)`. -/
def activeSet {c : ℕ → ℕ} {r p q : ℕ} (x : KMonom c r p q) : Finset (GenIdx c) :=
  (x.m.support ∪ x.s).filter (fun i => i.1 + 1 = r)

/-- Step a monomial by moving `i ∈ x.s` (with `i.1 + 1 = r`) into `x.m`. -/
def dStep {c : ℕ → ℕ} {r p q : ℕ} (x : KMonom c r p q)
    (i : GenIdx c) (hi : i ∈ x.s) (hir : i.1 + 1 = r) :
    KMonom c r (p + r) (q + 1 - r) where
  m := x.m + Finsupp.single i 1
  s := x.s.erase i
  hm_ge j hj := by
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
    · exact x.hm_ge j h1
    · rw [Finsupp.mem_support_iff] at h2
      have hjeq : j = i := by
        by_contra hne
        exact h2 (Finsupp.single_eq_of_ne (Ne.symm hne))
      rw [hjeq, hir]
  hs_ge j hj := x.hs_ge j (Finset.mem_of_mem_erase hj)
  hm_deg := by
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    rw [Finsupp.sum_single_index (zero_mul _), one_mul, x.hm_deg, hir]
  hs_deg := by
    have hsum := Finset.add_sum_erase x.s (fun j : GenIdx c => j.1) hi
    dsimp only at hsum
    rw [x.hs_deg] at hsum
    omega

lemma activeSet_dStep {c : ℕ → ℕ} {r p q : ℕ} (x : KMonom c r p q)
    (i : GenIdx c) (hi : i ∈ x.s) (hir : i.1 + 1 = r) :
    activeSet (dStep x i hi hir) = activeSet x := by
  ext j
  simp only [activeSet, dStep, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff,
    Finsupp.add_apply, Finset.mem_erase]
  constructor
  · rintro ⟨h1 | h2, hdeg⟩
    · refine ⟨?_, hdeg⟩
      by_cases hji : j = i
      · exact Or.inr (hji ▸ hi)
      · rw [Finsupp.single_eq_of_ne (Ne.symm hji), add_zero] at h1
        exact Or.inl h1
    · exact ⟨Or.inr h2.2, hdeg⟩
  · rintro ⟨h1 | h2, hdeg⟩
    · refine ⟨Or.inl ?_, hdeg⟩
      omega
    · by_cases hji : j = i
      · refine ⟨Or.inl ?_, hdeg⟩
        rw [hji, Finsupp.single_eq_same]; omega
      · exact ⟨Or.inr ⟨hji, h2⟩, hdeg⟩

/-- Homotopy step: move `i ∈ x.m.support \ x.s` (with `i.1 + 1 = r`) from `x.m` to `x.s`. -/
def hStep {c : ℕ → ℕ} {r p q : ℕ} (x : KMonom c r p q)
    (i : GenIdx c) (him : i ∈ x.m.support) (his : i ∉ x.s) (hir : i.1 + 1 = r) :
    KMonom c r (p - r) (q + r - 1) where
  m := x.m - Finsupp.single i 1
  s := insert i x.s
  hm_ge j hj := by
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hj
    apply x.hm_ge j
    rw [Finsupp.mem_support_iff]
    omega
  hs_ge j hj := by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · omega
    · exact x.hs_ge j hj'
  hm_deg := by
    have hm_pos : 1 ≤ x.m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him)
    have hadd : (x.m - Finsupp.single i 1) + Finsupp.single i 1 = x.m := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hji : j = i
      · subst hji; simp [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    have hdeg := congrArg (fun f : GenIdx c →₀ ℕ => f.sum (fun j e => e * (j.1 + 1))) hadd
    dsimp only at hdeg
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul, hir, x.hm_deg] at hdeg
    omega
  hs_deg := by
    rw [Finset.sum_insert his, x.hs_deg]
    omega

lemma activeSet_hStep {c : ℕ → ℕ} {r p q : ℕ} (x : KMonom c r p q)
    (i : GenIdx c) (him : i ∈ x.m.support) (his : i ∉ x.s) (hir : i.1 + 1 = r) :
    activeSet (hStep x i him his hir) = activeSet x := by
  ext j
  simp only [activeSet, hStep, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff,
    Finsupp.tsub_apply, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | (rfl | h2), hdeg⟩
    · refine ⟨Or.inl ?_, hdeg⟩
      omega
    · exact ⟨Or.inl (Finsupp.mem_support_iff.mp him), hdeg⟩
    · exact ⟨Or.inr h2, hdeg⟩
  · rintro ⟨h1 | h2, hdeg⟩
    · by_cases hji : j = i
      · exact ⟨Or.inr (Or.inl hji), hdeg⟩
      · refine ⟨Or.inl ?_, hdeg⟩
        rw [Finsupp.single_eq_of_ne (Ne.symm hji), Nat.sub_zero]
        exact h1
    · exact ⟨Or.inr (Or.inr h2), hdeg⟩

/-- Koszul differential `d_r^K : K_r^{p,q} →ₗ K_r^{p+r, q+1-r}`. -/
def dK {c : ℕ → ℕ} (r p q : ℕ) :
    KPage c r p q →ₗ[ZMod 2] KPage c r (p + r) (q + 1 - r) :=
  Finsupp.lsum (ZMod 2) fun x =>
    LinearMap.toSpanSingleton (ZMod 2) (KPage c r (p + r) (q + 1 - r))
      (∑ i ∈ x.s.attach,
        if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) (1 : ZMod 2) else 0)

lemma dK_single {c : ℕ → ℕ} (r p q : ℕ) (x : KMonom c r p q) :
    dK r p q (Finsupp.single x 1) =
      ∑ i ∈ x.s.attach,
        if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) (1 : ZMod 2) else 0 := by
  simp [dK]

/-- Inclusion `K_{r+1}^{p,q} →ₗ K_r^{p,q}` of surviving monomials. -/
def inclK {c : ℕ → ℕ} (r p q : ℕ) :
    KPage c (r + 1) p q →ₗ[ZMod 2] KPage c r p q :=
  Finsupp.lsum (ZMod 2) fun x =>
    LinearMap.toSpanSingleton (ZMod 2) (KPage c r p q)
      (Finsupp.single
        ⟨x.m, x.s, fun i hi => Nat.le_of_succ_le (x.hm_ge i hi),
          fun i hi => Nat.le_of_succ_le (x.hs_ge i hi), x.hm_deg, x.hs_deg⟩ (1 : ZMod 2))

lemma inclK_single {c : ℕ → ℕ} (r p q : ℕ) (x : KMonom c (r + 1) p q) :
    inclK r p q (Finsupp.single x 1) =
      Finsupp.single
        ⟨x.m, x.s, fun i hi => Nat.le_of_succ_le (x.hm_ge i hi),
          fun i hi => Nat.le_of_succ_le (x.hs_ge i hi), x.hm_deg, x.hs_deg⟩ (1 : ZMod 2) := by
  simp [inclK]

/-- Lift a monomial with empty `activeSet` to page `r + 1`. -/
def liftMonom {c : ℕ → ℕ} {r p q : ℕ} (x : KMonom c r p q) (h : activeSet x = ∅) :
    KMonom c (r + 1) p q where
  m := x.m
  s := x.s
  hm_ge i hi := by
    have hge := x.hm_ge i hi
    have hne : i.1 + 1 ≠ r := by
      intro heq
      have : i ∈ activeSet x := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi, heq⟩
      rw [h] at this; exact Finset.not_mem_empty _ this
    omega
  hs_ge i hi := by
    have hge := x.hs_ge i hi
    have hne : i.1 + 1 ≠ r := by
      intro heq
      have : i ∈ activeSet x := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi, heq⟩
      rw [h] at this; exact Finset.not_mem_empty _ this
    omega
  hm_deg := x.hm_deg
  hs_deg := x.hs_deg

/-- Projection `K_r^{p,q} →ₗ K_{r+1}^{p,q}` keeping monomials with empty `activeSet`. -/
def projK {c : ℕ → ℕ} (r p q : ℕ) :
    KPage c r p q →ₗ[ZMod 2] KPage c (r + 1) p q :=
  Finsupp.lsum (ZMod 2) fun x =>
    LinearMap.toSpanSingleton (ZMod 2) (KPage c (r + 1) p q)
      (if h : activeSet x = ∅ then Finsupp.single (liftMonom x h) (1 : ZMod 2) else 0)

lemma projK_single {c : ℕ → ℕ} (r p q : ℕ) (x : KMonom c r p q) :
    projK r p q (Finsupp.single x 1) =
      if h : activeSet x = ∅ then Finsupp.single (liftMonom x h) (1 : ZMod 2) else 0 := by
  simp [projK]

lemma projK_inclK {c : ℕ → ℕ} (r p q : ℕ) (u : KPage c (r + 1) p q) :
    projK r p q (inclK r p q u) = u := by
  induction u using Finsupp.induction_linear with
  | h0 => simp
  | hadd u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | hsingle x a =>
    have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, inclK_single, projK_single]
    have hA : activeSet (⟨x.m, x.s, fun i hi => Nat.le_of_succ_le (x.hm_ge i hi),
        fun i hi => Nat.le_of_succ_le (x.hs_ge i hi), x.hm_deg, x.hs_deg⟩ : KMonom c r p q) = ∅ := by
      ext i
      simp only [activeSet, Finset.mem_filter, Finset.mem_union, Finset.not_mem_empty, iff_false,
        not_and]
      rintro (hi | hi)
      · have := x.hm_ge i hi; omega
      · have := x.hs_ge i hi; omega
    rw [dif_pos hA]
    rfl

lemma dK_inclK {c : ℕ → ℕ} (r p q : ℕ) (u : KPage c (r + 1) p q) :
    dK r p q (inclK r p q u) = 0 := by
  induction u using Finsupp.induction_linear with
  | h0 => simp
  | hadd u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | hsingle x a =>
    have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, inclK_single, dK_single]
    have hzero : (∑ i ∈ x.s.attach,
        if hir : i.1.1 + 1 = r then
          Finsupp.single (dStep (⟨x.m, x.s, fun j hj => Nat.le_of_succ_le (x.hm_ge j hj),
            fun j hj => Nat.le_of_succ_le (x.hs_ge j hj), x.hm_deg, x.hs_deg⟩ : KMonom c r p q)
            i.1 i.2 hir) (1 : ZMod 2)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hge := x.hs_ge i.1 i.2
      rw [dif_neg (by omega)]
    rw [hzero, smul_zero]

lemma projK_dK {c : ℕ → ℕ} (r p q : ℕ) (u : KPage c r p q) :
    projK r (p + r) (q + 1 - r) (dK r p q u) = 0 := by
  induction u using Finsupp.induction_linear with
  | h0 => simp
  | hadd u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | hsingle x a =>
    have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, dK_single, map_sum]
    suffices h : (∑ i ∈ x.s.attach, projK r (p + r) (q + 1 - r)
        (if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) 1 else 0)) = 0 by
      rw [h, smul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hir
    · rw [projK_single]
      have hne : activeSet (dStep x i.1 i.2 hir) ≠ ∅ := by
        rw [activeSet_dStep]
        intro h0
        have : i.1 ∈ activeSet x := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ i.2, hir⟩
        rw [h0] at this; exact Finset.not_mem_empty _ this
      rw [dif_neg hne]
    · exact map_zero _

/-- Characteristic-2 contracting homotopy `h_r^K : K_r^{p,q} →ₗ K_r^{p-r, q+r-1}`. -/
def hK {c : ℕ → ℕ} (r p q : ℕ) :
    KPage c r p q →ₗ[ZMod 2] KPage c r (p - r) (q + r - 1) :=
  letI : LinearOrder (GenIdx c) := genIdxLinearOrder c
  Finsupp.lsum (ZMod 2) fun x =>
    LinearMap.toSpanSingleton (ZMod 2) (KPage c r (p - r) (q + r - 1))
      (if hA : (activeSet x).Nonempty then
        let i₀ := (activeSet x).min' hA
        if hcond : i₀ ∈ x.m.support ∧ i₀ ∉ x.s then
          Finsupp.single
            (hStep x i₀ hcond.1 hcond.2 (Finset.mem_filter.mp (Finset.min'_mem _ hA)).2)
            (1 : ZMod 2)
        else 0
      else 0)

lemma hK_single {c : ℕ → ℕ} (r p q : ℕ) (x : KMonom c r p q) :
    letI : LinearOrder (GenIdx c) := genIdxLinearOrder c
    hK r p q (Finsupp.single x 1) =
      if hA : (activeSet x).Nonempty then
        let i₀ := (activeSet x).min' hA
        if hcond : i₀ ∈ x.m.support ∧ i₀ ∉ x.s then
          Finsupp.single
            (hStep x i₀ hcond.1 hcond.2 (Finset.mem_filter.mp (Finset.min'_mem _ hA)).2)
            (1 : ZMod 2)
        else 0
      else 0 := by
  simp [hK]

/-- Cast a `KPage` along bidegree equalities. -/
def kPageCast {c : ℕ → ℕ} {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    KPage c r p₁ q₁ →ₗ[ZMod 2] KPage c r p₂ q₂ := by
  subst hp; subst hq; exact LinearMap.id

@[simp]
lemma kPageCast_rfl {c : ℕ → ℕ} {r p q : ℕ} (u : KPage c r p q) :
    kPageCast (c := c) (r := r) rfl rfl u = u := rfl

lemma kPageCast_single {c : ℕ → ℕ} {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : KMonom c r p₁ q₁) (a : ZMod 2) :
    kPageCast hp hq (Finsupp.single x a) =
      Finsupp.single ⟨x.m, x.s, x.hm_ge, x.hs_ge, x.hm_deg.trans hp, x.hs_deg.trans hq⟩ a := by
  subst hp; subst hq; rfl

set_option maxHeartbeats 600000 in
/-- Key homotopy identity on basis elements when `r ≤ p` or `dK` lands in `p + r`. -/
lemma koszul_homotopy_single {c : ℕ → ℕ} {r p q : ℕ} (hr : 1 ≤ r) (x : KMonom c r p q) :
    (if hp : r ≤ p then
      kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
        (dK r (p - r) (q + r - 1) (hK r p q (Finsupp.single x 1)))
    else 0) +
    (if hq : r ≤ q + 1 then
      kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
        (hK r (p + r) (q + 1 - r) (dK r p q (Finsupp.single x 1)))
    else 0) =
    Finsupp.single x (1 : ZMod 2) + inclK r p q (projK r p q (Finsupp.single x 1)) := by
  letI : LinearOrder (GenIdx c) := genIdxLinearOrder c
  by_cases hA : (activeSet x).Nonempty
  · have hA_ne : activeSet x ≠ ∅ := hA.ne_empty
    rw [projK_single, dif_neg hA_ne, map_zero, add_zero]
    set i₀ := (activeSet x).min' hA
    have hi₀_mem : i₀ ∈ activeSet x := Finset.min'_mem _ hA
    have hi₀_deg : i₀.1 + 1 = r := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_union : i₀ ∈ x.m.support ∪ x.s := (Finset.mem_filter.mp hi₀_mem).1
    by_cases hi₀s : i₀ ∈ x.s
    · -- Case 1: `i₀ ∈ x.s`
      have hterm1 : (if hp : r ≤ p then
          kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
            (dK r (p - r) (q + r - 1) (hK r p q (Finsupp.single x 1)))
          else 0) = 0 := by
        split_ifs with hp
        · rw [hK_single, dif_pos hA, dif_neg (fun h => h.2 hi₀s), map_zero, map_zero]
        · rfl
      rw [hterm1, zero_add]
      have hq : r ≤ q + 1 := by
        have hle : i₀.1 ≤ ∑ j ∈ x.s, j.1 :=
          Finset.single_le_sum (f := fun j : GenIdx c => j.1) (fun _ _ => Nat.zero_le _) hi₀s
        rw [x.hs_deg] at hle; omega
      rw [dif_pos hq, dK_single, map_sum, map_sum]
      rw [Finset.sum_eq_single (⟨i₀, hi₀s⟩ : { j // j ∈ x.s })]
      · rw [dif_pos hi₀_deg, hK_single]
        have hA' : (activeSet (dStep x i₀ hi₀s hi₀_deg)).Nonempty := by
          rw [activeSet_dStep]; exact hA
        rw [dif_pos hA']
        have hmin' : (activeSet (dStep x i₀ hi₀s hi₀_deg)).min' hA' = i₀ := by
          simp only [activeSet_dStep]; rfl
        have hcond' : (activeSet (dStep x i₀ hi₀s hi₀_deg)).min' hA' ∈
            (dStep x i₀ hi₀s hi₀_deg).m.support ∧
            (activeSet (dStep x i₀ hi₀s hi₀_deg)).min' hA' ∉ (dStep x i₀ hi₀s hi₀_deg).s := by
          rw [hmin']
          refine ⟨?_, Finset.not_mem_erase _ _⟩
          simp [dStep, Finsupp.mem_support_iff, Finsupp.single_eq_same]
        rw [dif_pos hcond', kPageCast_single]
        congr 1
        apply KMonom.ext
        · ext j
          simp only [hStep, Finsupp.tsub_apply]
          rw [hmin']
          simp only [dStep, Finsupp.add_apply]
          by_cases hji : j = i₀
          · subst hji; simp [Finsupp.single_eq_same]
          · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
        · simp only [hStep]
          rw [hmin']
          simp only [dStep, Finset.insert_erase hi₀s]
      · intro j _ hjne
        split_ifs with hjr
        · rw [hK_single]
          have hA' : (activeSet (dStep x j.1 j.2 hjr)).Nonempty := by
            rw [activeSet_dStep]; exact hA
          rw [dif_pos hA']
          have hmin' : (activeSet (dStep x j.1 j.2 hjr)).min' hA' = i₀ := by
            simp only [activeSet_dStep]; rfl
          have hi₀_in : (activeSet (dStep x j.1 j.2 hjr)).min' hA' ∈ (dStep x j.1 j.2 hjr).s := by
            rw [hmin']
            exact Finset.mem_erase.mpr ⟨fun heq => hjne (Subtype.ext heq.symm), hi₀s⟩
          rw [dif_neg (fun h => h.2 hi₀_in), map_zero]
        · rw [map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · -- Case 2: `i₀ ∉ x.s`, so `i₀ ∈ x.m.support`
      have hi₀m : i₀ ∈ x.m.support := by
        rcases Finset.mem_union.mp hi₀_union with h | h
        · exact h
        · exact absurd h hi₀s
      have hp : r ≤ p := by
        have hpos : 1 ≤ x.m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀m)
        have hle : x.m i₀ * (i₀.1 + 1) ≤ x.m.sum (fun j e => e * (j.1 + 1)) :=
          Finset.single_le_sum (f := fun j => x.m j * (j.1 + 1)) (fun _ _ => Nat.zero_le _) hi₀m
        rw [x.hm_deg, hi₀_deg] at hle
        calc r = 1 * r := (one_mul r).symm
          _ ≤ x.m i₀ * r := Nat.mul_le_mul_right r hpos
          _ ≤ p := hle
      rw [dif_pos hp, hK_single, dif_pos hA, dif_pos ⟨hi₀m, hi₀s⟩, dK_single, map_sum]
      set y := hStep x i₀ hi₀m hi₀s hi₀_deg
      -- Split the sum over `(insert i₀ x.s).attach` into `i₀` and `x.s.attach`
      have hsum_y :
          (∑ j ∈ y.s.attach,
            kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
              (if hjr : j.1.1 + 1 = r then Finsupp.single (dStep y j.1 j.2 hjr) 1 else 0)) =
          Finsupp.single x (1 : ZMod 2) +
          ∑ j ∈ x.s.attach,
            if hjr : j.1.1 + 1 = r then
              kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
                (Finsupp.single (dStep y j.1 (Finset.mem_insert_of_mem j.2) hjr) 1)
            else 0 := by
        have hi₀y : i₀ ∈ y.s := Finset.mem_insert_self i₀ x.s
        rw [← Finset.add_sum_erase _ _ (Finset.mem_attach y.s ⟨i₀, hi₀y⟩)]
        congr 1
        · rw [dif_pos hi₀_deg, kPageCast_single]
          congr 1
          apply KMonom.ext
          · ext k
            simp only [dStep, y, hStep, Finsupp.add_apply, Finsupp.tsub_apply]
            by_cases hki : k = i₀
            · subst hki
              have hpos : 1 ≤ x.m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀m)
              simp [Finsupp.single_eq_same]; omega
            · simp [Finsupp.single_eq_of_ne (Ne.symm hki)]
          · simp only [dStep, y, hStep, Finset.erase_insert hi₀s]
        · refine Finset.sum_bij
            (fun (j : { a // a ∈ y.s }) (hj : j ∈ y.s.attach.erase ⟨i₀, hi₀y⟩) =>
              (⟨j.1, by
                have hne : j.1 ≠ i₀ := fun heq =>
                  (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
                exact (Finset.mem_insert.mp j.2).resolve_left hne⟩ : { a // a ∈ x.s }))
            (fun _ _ => Finset.mem_attach _ _)
            (fun j₁ _ j₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
              Finset.mem_erase.mpr ⟨fun heq => by
                have hval : j.1 = i₀ := congrArg Subtype.val heq
                exact hi₀s (hval ▸ j.2),
                Finset.mem_attach _ _⟩, rfl⟩)
            (fun j _ => by split_ifs <;> simp)
      rw [hsum_y, add_assoc]
      suffices hcancel :
          (∑ j ∈ x.s.attach,
            if hjr : j.1.1 + 1 = r then
              kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
                (Finsupp.single (dStep y j.1 (Finset.mem_insert_of_mem j.2) hjr) 1)
            else 0) +
          (if hq : r ≤ q + 1 then
            kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
              (hK r (p + r) (q + 1 - r) (dK r p q (Finsupp.single x 1)))
          else 0) = 0 by
        rw [hcancel, add_zero]
      by_cases hq : r ≤ q + 1
      · rw [dif_pos hq, dK_single, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hjr
        · rw [hK_single]
          have hA' : (activeSet (dStep x j.1 j.2 hjr)).Nonempty := by
            rw [activeSet_dStep]; exact hA
          rw [dif_pos hA']
          have hmin' : (activeSet (dStep x j.1 j.2 hjr)).min' hA' = i₀ := by
            simp only [activeSet_dStep]; rfl
          have hcond' : (activeSet (dStep x j.1 j.2 hjr)).min' hA' ∈
              (dStep x j.1 j.2 hjr).m.support ∧
              (activeSet (dStep x j.1 j.2 hjr)).min' hA' ∉ (dStep x j.1 j.2 hjr).s := by
            rw [hmin']
            refine ⟨?_, fun h => hi₀s (Finset.mem_of_mem_erase h)⟩
            have hpos : 1 ≤ x.m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀m)
            simp only [dStep, Finsupp.mem_support_iff, Finsupp.add_apply]; omega
          rw [dif_pos hcond', kPageCast_single, kPageCast_single]
          have hpair : ∀ (u v : KMonom c r p q), u = v →
              Finsupp.single u (1 : ZMod 2) + Finsupp.single v (1 : ZMod 2) = 0 := by
            intro u v huv; subst huv; ext z; exact CharTwo.add_self_eq_zero _
          refine hpair _ _ ?_
          have hjne : j.1 ≠ i₀ := fun heq => hi₀s (heq ▸ j.2)
          apply KMonom.ext
          · ext k
            simp only [hStep, Finsupp.tsub_apply]
            rw [hmin']
            simp only [dStep, y, hStep, Finsupp.add_apply, Finsupp.tsub_apply]
            by_cases hki : k = i₀
            · subst hki
              have hpos : 1 ≤ x.m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀m)
              simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjne]
            · by_cases hkj : k = j.1
              · subst hkj; simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hki)]
              · simp [Finsupp.single_eq_of_ne (Ne.symm hki), Finsupp.single_eq_of_ne (Ne.symm hkj)]
          · ext k
            simp only [hStep]
            rw [hmin']
            simp only [dStep, y, hStep, Finset.mem_erase, Finset.mem_insert]
            by_cases hki : k = i₀ <;> by_cases hkj : k = j.1 <;> simp_all
        · rw [map_zero, map_zero, add_zero]
      · rw [dif_neg hq, add_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : j.1.1 ≤ ∑ k ∈ x.s, k.1 :=
          Finset.single_le_sum (f := fun k : GenIdx c => k.1) (fun _ _ => Nat.zero_le _) j.2
        rw [x.hs_deg] at hle
        rw [dif_neg (by omega)]
  · -- Case `activeSet x = ∅`
    have hA_eq : activeSet x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hterm1 : (if hp : r ≤ p then
        kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
          (dK r (p - r) (q + r - 1) (hK r p q (Finsupp.single x 1)))
        else 0) = 0 := by
      split_ifs with hp
      · rw [hK_single, dif_neg hA, map_zero, map_zero]
      · rfl
    have hterm2 : (if hq : r ≤ q + 1 then
        kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
          (hK r (p + r) (q + 1 - r) (dK r p q (Finsupp.single x 1)))
        else 0) = 0 := by
      split_ifs with hq
      · rw [dK_single]
        have hd0 : (∑ i ∈ x.s.attach,
            if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [dif_neg]
          intro hir
          have : i.1 ∈ activeSet x := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ i.2, hir⟩
          rw [hA_eq] at this; exact Finset.not_mem_empty _ this
        rw [hd0, map_zero, map_zero]
      · rfl
    rw [hterm1, hterm2, add_zero, projK_single, dif_pos hA_eq, inclK_single]
    have hmeq : (⟨(liftMonom x hA_eq).m, (liftMonom x hA_eq).s,
        fun i hi => Nat.le_of_succ_le ((liftMonom x hA_eq).hm_ge i hi),
        fun i hi => Nat.le_of_succ_le ((liftMonom x hA_eq).hs_ge i hi),
        (liftMonom x hA_eq).hm_deg, (liftMonom x hA_eq).hs_deg⟩ : KMonom c r p q) = x := by
      apply KMonom.ext <;> rfl
    rw [hmeq]
    ext z
    exact (CharTwo.add_self_eq_zero _).symm

/-- Linearized homotopy identity for any `u ∈ K_r^{p,q}` with `dK r p q u = 0`. -/
lemma cycle_decomp {c : ℕ → ℕ} {r p q : ℕ} (hr : 1 ≤ r) (u : KPage c r p q)
    (hu : dK r p q u = 0) :
    u = inclK r p q (projK r p q u) +
      if hp : r ≤ p then
        kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
          (dK r (p - r) (q + r - 1) (hK r p q u))
      else 0 := by
  have hfull :
      (if hp : r ≤ p then
        kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
          (dK r (p - r) (q + r - 1) (hK r p q u))
      else 0) +
      (if hq : r ≤ q + 1 then
        kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
          (hK r (p + r) (q + 1 - r) (dK r p q u))
      else 0) =
      u + inclK r p q (projK r p q u) := by
    clear hu
    induction u using Finsupp.induction_linear with
    | h0 =>
      split_ifs <;> simp
    | hadd u₁ u₂ ih₁ ih₂ =>
      have h1 : (if hp : r ≤ p then
          kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
            (dK r (p - r) (q + r - 1) (hK r p q (u₁ + u₂)))
          else 0) =
          (if hp : r ≤ p then
            kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
              (dK r (p - r) (q + r - 1) (hK r p q u₁))
          else 0) +
          (if hp : r ≤ p then
            kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
              (dK r (p - r) (q + r - 1) (hK r p q u₂))
          else 0) := by split_ifs <;> simp
      have h2 : (if hq : r ≤ q + 1 then
          kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
            (hK r (p + r) (q + 1 - r) (dK r p q (u₁ + u₂)))
          else 0) =
          (if hq : r ≤ q + 1 then
            kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
              (hK r (p + r) (q + 1 - r) (dK r p q u₁))
          else 0) +
          (if hq : r ≤ q + 1 then
            kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
              (hK r (p + r) (q + 1 - r) (dK r p q u₂))
          else 0) := by split_ifs <;> simp
      rw [h1, h2, map_add, map_add]
      calc _ = ((if hp : r ≤ p then kPageCast _ _ (dK r (p - r) (q + r - 1) (hK r p q u₁)) else 0) +
                (if hq : r ≤ q + 1 then kPageCast _ _ (hK r (p + r) (q + 1 - r) (dK r p q u₁)) else 0)) +
               ((if hp : r ≤ p then kPageCast _ _ (dK r (p - r) (q + r - 1) (hK r p q u₂)) else 0) +
                (if hq : r ≤ q + 1 then kPageCast _ _ (hK r (p + r) (q + 1 - r) (dK r p q u₂)) else 0)) := by abel
        _ = (u₁ + inclK r p q (projK r p q u₁)) + (u₂ + inclK r p q (projK r p q u₂)) := by rw [ih₁, ih₂]
        _ = (u₁ + u₂) + (inclK r p q (projK r p q u₁) + inclK r p q (projK r p q u₂)) := by abel
    | hsingle x a =>
      have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have ha1 : (if hp : r ≤ p then
          kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
            (dK r (p - r) (q + r - 1) (hK r p q (a • Finsupp.single x 1)))
          else 0) =
          a • (if hp : r ≤ p then
            kPageCast (by omega : p - r + r = p) (by omega : q + r - 1 + 1 - r = q)
              (dK r (p - r) (q + r - 1) (hK r p q (Finsupp.single x 1)))
          else 0) := by split_ifs <;> simp only [map_smul, smul_zero]
      have ha2 : (if hq : r ≤ q + 1 then
          kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
            (hK r (p + r) (q + 1 - r) (dK r p q (a • Finsupp.single x 1)))
          else 0) =
          a • (if hq : r ≤ q + 1 then
            kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
              (hK r (p + r) (q + 1 - r) (dK r p q (Finsupp.single x 1)))
          else 0) := by split_ifs <;> simp only [map_smul, smul_zero]
      rw [h1, ha1, ha2, ← smul_add, koszul_homotopy_single hr x, smul_add, map_smul, map_smul]
  have h2zero : (if hq : r ≤ q + 1 then
      kPageCast (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)
        (hK r (p + r) (q + 1 - r) (dK r p q u))
      else 0) = 0 := by
    split_ifs <;> simp [hu]
  rw [h2zero, add_zero] at hfull
  have hself : ∀ v : KPage c r p q, v + v = 0 := fun v => by
    ext y; exact CharTwo.add_self_eq_zero (v y)
  have hadd := congrArg (· + inclK r p q (projK r p q u)) hfull
  dsimp only at hadd
  rw [add_assoc, hself, add_zero] at hadd
  exact hadd.symm.trans (add_comm _ _)

/-- Abutment vanishing: for `(p, q) ≠ (0, 0)` and `r = max p q + 2`, `K_r^{p,q} = 0`. -/
lemma kPage_vanish {c : ℕ → ℕ} {p q : ℕ} (hpq : (p, q) ≠ (0, 0))
    (u : KPage c (max p q + 2) p q) : u = 0 := by
  ext x
  exfalso
  by_cases hm : x.m.support.Nonempty
  · obtain ⟨i, hi⟩ := hm
    have hge := x.hm_ge i hi
    have hpos : 1 ≤ x.m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : x.m i * (i.1 + 1) ≤ x.m.sum (fun j e => e * (j.1 + 1)) :=
      Finset.single_le_sum (f := fun j => x.m j * (j.1 + 1)) (fun _ _ => Nat.zero_le _) hi
    rw [x.hm_deg] at hle
    have : i.1 + 1 ≤ p := le_trans (by nlinarith) hle
    omega
  · have hm0 : x.m = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hm)
    have hp0 : p = 0 := by rw [← x.hm_deg, hm0]; simp
    by_cases hs : x.s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hge := x.hs_ge i hi
      have hle : i.1 ≤ ∑ j ∈ x.s, j.1 :=
        Finset.single_le_sum (f := fun j : GenIdx c => j.1) (fun _ _ => Nat.zero_le _) hi
      rw [x.hs_deg] at hle
      omega
    · have hs0 : x.s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      have hq0 : q = 0 := by rw [← x.hs_deg, hs0]; simp
      exact hpq (Prod.ext hp0 hq0)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.KoszulModel
