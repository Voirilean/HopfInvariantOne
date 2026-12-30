import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.KoszulModel
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.SerreHelpers

/-!
# Koszul–Serre Comparison Morphism and Zeeman Base-Direction Theorem

Defines the spectral sequence morphism `phiK : KPage c r p q →ₗ[ZMod 2] ss.piece r p q`,
proves commutation with `d` and `next`, and establishes the Zeeman comparison step:
if `phiK 2 a b` is bijective for all `a < p` and all `b` (with `p ≥ 1`), then `phiK 2 p 0`
is bijective.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Comparison

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.KoszulModel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.SerreHelpers

noncomputable section

variable {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
variable {ss : ContractibleSerreSS B F} {c : ℕ → ℕ}
variable {g : ∀ d : ℕ, Fin (c d) → SingCohomology F d}

private lemma next_congr (ss : ContractibleSerreSS B F) (r : ℕ) {x y : ss.E r}
    (hx : letI := ss.ring r; letI := ss.alg r; ss.d r x = 0)
    (hy : letI := ss.ring r; letI := ss.alg r; ss.d r y = 0)
    (h : x = y) :
    ss.next r ⟨x, hx⟩ = ss.next r ⟨y, hy⟩ := by
  subst h; rfl

/-- In characteristic 2 (for `KPage`), `u + u = 0`. -/
lemma kPage_add_self {r p q : ℕ} (u : KPage c r p q) : u + u = 0 := by
  ext x; exact CharTwo.add_self_eq_zero (u x)

/-- In `ss.E r`, `x + x = 0` since `ss.E r` is a `ZMod 2`-algebra. -/
lemma ss_add_self (ss : ContractibleSerreSS B F) (r : ℕ) :
    letI := ss.ring r; letI := ss.alg r
    ∀ x : ss.E r, x + x = 0 := by
  letI := ss.ring r; letI := ss.alg r
  intro x
  have h : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

/-- For `q + 1 < r`, the Koszul differential `dK r p q` is identically zero. -/
lemma dK_eq_zero_of_lt {r p q : ℕ} (hqr : q + 1 < r) (u : KPage c r p q) :
    dK r p q u = 0 := by
  induction u using Finsupp.induction_linear with
  | h0 => simp
  | hadd u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | hsingle x a =>
    have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, dK_single]
    have hsum : (∑ i ∈ x.s.attach,
        if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hle : i.1.1 ≤ ∑ j ∈ x.s, j.1 :=
        Finset.single_le_sum (f := fun j : GenIdx c => j.1) (fun _ _ => Nat.zero_le _) i.2
      rw [x.hs_deg] at hle
      rw [dif_neg (by omega)]
    rw [hsum, smul_zero]

/-- Double sum of a symmetric function over `i ∈ s, j ∈ s.erase i` vanishes in characteristic 2. -/
private lemma sum_erase_symm_eq_zero {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (hself : ∀ m : M, m + m = 0) (s : Finset ι) (F : ι → ι → M)
    (hsym : ∀ i j, F i j = F j i) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, F i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hinner : ∀ i ∈ s, ∑ j ∈ (insert a s).erase i, F i j = F i a + ∑ j ∈ s.erase i, F i j := by
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hsym i a, hself]

/-- `dK ∘ dK = 0` on `KPage c r p q`. -/
lemma dK_dK {r p q : ℕ} (u : KPage c r p q) :
    dK r (p + r) (q + 1 - r) (dK r p q u) = 0 := by
  by_cases hqr : r ≤ q + 1
  · induction u using Finsupp.induction_linear with
    | h0 => simp
    | hadd u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | hsingle x a =>
      have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, dK_single, map_sum]
      suffices hzero : (∑ i ∈ x.s.attach,
          dK r (p + r) (q + 1 - r)
            (if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) 1 else 0)) = 0 by
        rw [hzero, smul_zero]
      let F : GenIdx c → GenIdx c → KPage c r (p + r + r) (q + 1 - r + 1 - r) := fun i j =>
        if h : i ∈ x.s ∧ j ∈ x.s ∧ i ≠ j ∧ i.1 + 1 = r ∧ j.1 + 1 = r then
          Finsupp.single (dStep (dStep x i h.1 h.2.2.2.1) j
            (Finset.mem_erase.mpr ⟨h.2.2.1.symm, h.2.1⟩) h.2.2.2.2) (1 : ZMod 2)
        else 0
      have hsym : ∀ i j, F i j = F j i := by
        intro i j
        dsimp only [F]
        by_cases h1 : i ∈ x.s ∧ j ∈ x.s ∧ i ≠ j ∧ i.1 + 1 = r ∧ j.1 + 1 = r
        · have h2 : j ∈ x.s ∧ i ∈ x.s ∧ j ≠ i ∧ j.1 + 1 = r ∧ i.1 + 1 = r :=
            ⟨h1.2.1, h1.1, h1.2.2.1.symm, h1.2.2.2.2, h1.2.2.2.1⟩
          rw [dif_pos h1, dif_pos h2]
          congr 1
          apply KMonom.ext
          · simp only [dStep]; abel
          · simp only [dStep, Finset.erase_right_comm]
        · have h2 : ¬ (j ∈ x.s ∧ i ∈ x.s ∧ j ≠ i ∧ j.1 + 1 = r ∧ i.1 + 1 = r) :=
            fun h => h1 ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩
          rw [dif_neg h1, dif_neg h2]
      have hrew : (∑ i ∈ x.s.attach,
          dK r (p + r) (q + 1 - r)
            (if hir : i.1.1 + 1 = r then Finsupp.single (dStep x i.1 i.2 hir) 1 else 0)) =
          ∑ i ∈ x.s, ∑ j ∈ x.s.erase i, F i j := by
        rw [← Finset.sum_attach x.s (fun i => ∑ j ∈ x.s.erase i, F i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hir : i.1.1 + 1 = r
        · rw [dif_pos hir, dK_single]
          rw [← Finset.sum_attach (x.s.erase i.1) (fun j => F i.1 j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_ne : j.1 ≠ i.1 := (Finset.mem_erase.mp j.2).1
          have hj_mem : j.1 ∈ x.s := (Finset.mem_erase.mp j.2).2
          dsimp only [F]
          by_cases hjr : j.1.1 + 1 = r
          · rw [dif_pos hjr, dif_pos ⟨i.2, hj_mem, hj_ne.symm, hir, hjr⟩]
          · rw [dif_neg hjr, dif_neg (fun h => hjr h.2.2.2.2)]
        · rw [dif_neg hir, map_zero]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [F]
          rw [dif_neg (fun h => hir h.2.2.2.1)]
      rw [hrew]
      exact sum_erase_symm_eq_zero kPage_add_self x.s F hsym
  · rw [dK_eq_zero_of_lt (by omega) u, map_zero]

/-- `kPageCast` commutes with `projK`. -/
lemma projK_kPageCast {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (u : KPage c r p₁ q₁) :
    projK r p₂ q₂ (kPageCast hp hq u) = kPageCast hp hq (projK r p₁ q₁ u) := by
  subst hp; subst hq; rfl

/-- `kPageCast` commutes with `dK`. -/
lemma dK_kPageCast {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (u : KPage c r p₁ q₁) :
    dK r p₂ q₂ (kPageCast hp hq u) =
      kPageCast (by omega : p₁ + r = p₂ + r) (by omega : q₁ + 1 - r = q₂ + 1 - r) (dK r p₁ q₁ u) := by
  subst hp; subst hq; rfl

/-- Value of the Koszul–Serre comparison morphism on a basis monomial. -/
def phiKMonom (td : TransgressionData ss c g) (r : ℕ) {p q : ℕ} (x : KMonom c r p q) : ss.E r :=
  letI := ss.ring r
  (∏ i ∈ x.m.support, td.wGen i r ^ x.m i) * (∏ i ∈ x.s, td.zGen i r)

lemma phiKMonom_mem (td : TransgressionData ss c g) {r p q : ℕ} (hr : 2 ≤ r) (x : KMonom c r p q) :
    letI := ss.ring r; letI := ss.alg r
    phiKMonom td r x ∈ ss.piece r p q := by
  letI := ss.ring r; letI := ss.alg r
  have hm : (∏ i ∈ x.m.support, td.wGen i r ^ x.m i) ∈ ss.piece r p 0 := by
    have h1 := ss_piece_finset_prod ss r x.m.support
      (fun i => x.m i * (i.1 + 1)) (fun _ => 0)
      (fun i => td.wGen i r ^ x.m i)
      (fun i hi => by
        simpa using ss_piece_pow ss r (i.1 + 1) 0 (x.m i) (td.wGen_mem i r hr (x.hm_ge i hi)))
    have hp : (∑ i ∈ x.m.support, x.m i * (i.1 + 1)) = p := x.hm_deg
    simpa [hp] using h1
  have hs : (∏ i ∈ x.s, td.zGen i r) ∈ ss.piece r 0 q := by
    have h1 := ss_piece_finset_prod ss r x.s
      (fun _ => 0) (fun i => i.1) (fun i => td.zGen i r)
      (fun i hi => td.zGen_mem i r hr (x.hs_ge i hi))
    simpa [x.hs_deg] using h1
  simpa [phiKMonom] using ss.mul_mem r p 0 0 q hm hs

/-- The Koszul–Serre comparison map `Φ_r^{p,q} : K_r^{p,q} →ₗ[ℤ₂] E_r^{p,q}`. -/
def phiK (td : TransgressionData ss c g) (r : ℕ) (hr : 2 ≤ r) (p q : ℕ) :
    letI := ss.ring r; letI := ss.alg r
    KPage c r p q →ₗ[ZMod 2] ss.piece r p q :=
  letI := ss.ring r; letI := ss.alg r
  Finsupp.lsum (ZMod 2) fun x =>
    LinearMap.toSpanSingleton (ZMod 2) (ss.piece r p q) ⟨phiKMonom td r x, phiKMonom_mem td hr x⟩

/-- Ambient `ss.E r` value of `phiK`. -/
def phiKVal (td : TransgressionData ss c g) (r : ℕ) (hr : 2 ≤ r) (p q : ℕ) (u : KPage c r p q) :
    ss.E r :=
  letI := ss.ring r; letI := ss.alg r
  (phiK td r hr p q u : ss.E r)

lemma phiKVal_mem (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (u : KPage c r p q) :
    letI := ss.ring r; letI := ss.alg r
    phiKVal td r hr p q u ∈ ss.piece r p q :=
  (phiK td r hr p q u).2

lemma phiKVal_zero (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ) :
    letI := ss.ring r
    phiKVal td r hr p q 0 = 0 := by
  letI := ss.ring r; letI := ss.alg r
  simp [phiKVal]

lemma phiKVal_add (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (u v : KPage c r p q) :
    letI := ss.ring r
    phiKVal td r hr p q (u + v) = phiKVal td r hr p q u + phiKVal td r hr p q v := by
  letI := ss.ring r; letI := ss.alg r
  simp [phiKVal, map_add]

lemma phiKVal_smul (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (a : ZMod 2) (u : KPage c r p q) :
    letI := ss.ring r; letI := ss.alg r
    phiKVal td r hr p q (a • u) = a • phiKVal td r hr p q u := by
  letI := ss.ring r; letI := ss.alg r
  simp [phiKVal, map_smul]

lemma phiKVal_sum (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → KPage c r p q) :
    letI := ss.ring r
    phiKVal td r hr p q (∑ i ∈ s, f i) = ∑ i ∈ s, phiKVal td r hr p q (f i) := by
  letI := ss.ring r; letI := ss.alg r
  simp [phiKVal, map_sum]

lemma phiKVal_single (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (x : KMonom c r p q) :
    phiKVal td r hr p q (Finsupp.single x 1) = phiKMonom td r x := by
  letI := ss.ring r; letI := ss.alg r
  simp [phiKVal, phiK]

lemma phiKVal_kPageCast (td : TransgressionData ss c g) {r p₁ q₁ p₂ q₂ : ℕ} (hr : 2 ≤ r)
    (hp : p₁ = p₂) (hq : q₁ = q₂) (u : KPage c r p₁ q₁) :
    phiKVal td r hr p₂ q₂ (kPageCast hp hq u) = phiKVal td r hr p₁ q₁ u := by
  subst hp; subst hq; rfl

/-- Product of powers after incrementing the exponent of `i` by `1`. -/
private lemma prod_pow_add_single {R : Type*} [CommRing R] {ι : Type*}
    (m : ι →₀ ℕ) (i : ι) (f : ι → R) :
    let m' : ι →₀ ℕ := m + Finsupp.single i 1
    ∏ j ∈ m'.support, f j ^ m' j = (∏ j ∈ m.support, f j ^ m j) * f i := by
  intro m'
  by_cases hi : i ∈ m.support
  · have hsupp : m'.support = m.support := by
      ext j
      simp only [m', Finsupp.mem_support_iff, Finsupp.add_apply]
      by_cases hji : j = i
      · subst hji; simp [Finsupp.single_eq_same, Finsupp.mem_support_iff.mp hi]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    rw [hsupp, ← Finset.mul_prod_erase m.support _ hi, ← Finset.mul_prod_erase m.support _ hi]
    have hrest : ∏ j ∈ m.support.erase i, f j ^ m' j = ∏ j ∈ m.support.erase i, f j ^ m j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [m', Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne)]
    rw [hrest]
    have hmi : m' i = m i + 1 := by simp [m', Finsupp.add_apply, Finsupp.single_eq_same]
    rw [hmi, pow_succ]
    ring
  · have hm0 : m i = 0 := Finsupp.not_mem_support_iff.mp hi
    have hsupp : m'.support = insert i m.support := by
      ext j
      simp only [m', Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [Finsupp.single_eq_same]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hji), hji]
    rw [hsupp, Finset.prod_insert hi]
    have hmi : m' i = 1 := by simp [m', Finsupp.add_apply, hm0, Finsupp.single_eq_same]
    rw [hmi, pow_one]
    have hrest : ∏ j ∈ m.support, f j ^ m' j = ∏ j ∈ m.support, f j ^ m j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [m', Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne)]
    rw [hrest, mul_comm]

/-- `phiK` commutes with the differentials `dK` and `ss.d`. -/
lemma phiK_comm_d (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (u : KPage c r p q) :
    letI := ss.ring r; letI := ss.alg r
    ss.d r (phiKVal td r hr p q u) = phiKVal td r hr (p + r) (q + 1 - r) (dK r p q u) := by
  letI := ss.ring r; letI := ss.alg r
  induction u using Finsupp.induction_linear with
  | h0 => simp [phiKVal_zero]
  | hadd u₁ u₂ ih₁ ih₂ => simp [phiKVal_add, map_add, ih₁, ih₂]
  | hsingle x a =>
    have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, phiKVal_smul, phiKVal_smul, map_smul, phiKVal_single, dK_single, phiKVal_sum]
    congr 1
    dsimp only [phiKMonom]
    rw [ss.d_leibniz]
    have hdw : ss.d r (∏ i ∈ x.m.support, td.wGen i r ^ x.m i) = 0 :=
      ss_d_prod_eq_zero ss r x.m.support _ fun i hi =>
        ss_d_pow_eq_zero ss r (x.m i) (td.wGen_d_zero i r hr (x.hm_ge i hi))
    rw [hdw, zero_mul, zero_add, ss_d_finset_prod, Finset.mul_sum]
    rw [← Finset.sum_attach x.s]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hir
    · rw [phiKVal_single]
      have hdz_eq : ∀ {s : ℕ} (hs : i.1.1 + 1 = s),
          letI := ss.ring s; letI := ss.alg s; ss.d s (td.zGen i.1 s) = td.wGen i.1 s := by
        intro s hs; cases hs; exact td.zGen_d_top i.1
      rw [hdz_eq hir]
      dsimp only [phiKMonom, dStep]
      rw [prod_pow_add_single x.m i.1 (fun j => td.wGen j r)]
      convert (mul_assoc _ _ _).symm
    · rw [phiKVal_zero]
      have hge := x.hs_ge i.1 i.2
      have hdz : ss.d r (td.zGen i.1 r) = 0 := td.zGen_d_zero i.1 r hr (by omega)
      rw [hdz, zero_mul, mul_zero]

/-- `phiK` on `inclK u` projects under `ss.next` to `phiK (r + 1) u`. -/
lemma phiK_inclK_next (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (u : KPage c (r + 1) p q) :
    letI := ss.ring r; letI := ss.alg r
    ss.next r ⟨phiKVal td r hr p q (inclK r p q u), by
        rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩ =
      phiKVal td (r + 1) (by omega) p q u := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1); letI := ss.alg (r + 1)
  induction u using Finsupp.induction_linear with
  | h0 =>
    simpa [phiKVal_zero] using ss_next_zero ss r
  | hadd u₁ u₂ ih₁ ih₂ =>
    rw [phiKVal_add, ← ih₁, ← ih₂]
    have hadd := ss.next_add r
      ⟨phiKVal td r hr p q (inclK r p q u₁), by rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩
      ⟨phiKVal td r hr p q (inclK r p q u₂), by rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩
    rw [← hadd]
    exact next_congr ss r _ _ (by rw [map_add, phiKVal_add])
  | hsingle x a =>
    have h1 : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsingle : ss.next r ⟨phiKVal td r hr p q (inclK r p q (Finsupp.single x 1)),
        by rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩ =
        phiKVal td (r + 1) (by omega) p q (Finsupp.single x 1) := by
      have hw_d : ∀ i ∈ x.m.support, ss.d r (td.wGen i r ^ x.m i) = 0 := fun i hi =>
        ss_d_pow_eq_zero ss r (x.m i) (td.wGen_d_zero i r hr (Nat.le_of_succ_le (x.hm_ge i hi)))
      have hz_d : ∀ i ∈ x.s, ss.d r (td.zGen i r) = 0 := fun i hi =>
        td.zGen_d_zero i r hr (by have := x.hs_ge i hi; omega)
      let W : { z : ss.E r // ss.d r z = 0 } :=
        ⟨∏ i ∈ x.m.support, td.wGen i r ^ x.m i, ss_d_prod_eq_zero ss r x.m.support _ hw_d⟩
      let Z : { z : ss.E r // ss.d r z = 0 } :=
        ⟨∏ i ∈ x.s, td.zGen i r, ss_d_prod_eq_zero ss r x.s _ hz_d⟩
      obtain ⟨hm, hmul⟩ := ss.next_mul r W Z
      have hval_eq : phiKVal td r hr p q (inclK r p q (Finsupp.single x 1)) = W.1 * Z.1 := by
        rw [inclK_single, phiKVal_single]; rfl
      rw [next_congr ss r _ hm hval_eq, hmul, phiKVal_single]
      dsimp only [phiKMonom]
      congr 1
      · have hW : ss.next r W =
            ss.next r ⟨∏ i ∈ x.m.support.attach,
              (⟨td.wGen i.1 r ^ x.m i.1, hw_d i.1 i.2⟩ : { z : ss.E r // ss.d r z = 0 }).1,
              ss_d_prod_eq_zero ss r x.m.support.attach _ (fun i _ => hw_d i.1 i.2)⟩ :=
          next_congr ss r _ _ (Finset.prod_attach x.m.support (fun i => td.wGen i r ^ x.m i)).symm
        rw [hW, ss_next_prod, ← Finset.prod_attach x.m.support (fun i => td.wGen i (r + 1) ^ x.m i)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpow := ss_next_pow ss r
          ⟨td.wGen i.1 r, td.wGen_d_zero i.1 r hr (Nat.le_of_succ_le (x.hm_ge i.1 i.2))⟩ (x.m i.1)
        rw [next_congr ss r _ _ rfl, hpow]
        congr 1
        exact (td.wGen_next i.1 r hr (by have := x.hm_ge i.1 i.2; omega)).symm
      · have hZ : ss.next r Z =
            ss.next r ⟨∏ i ∈ x.s.attach,
              (⟨td.zGen i.1 r, hz_d i.1 i.2⟩ : { z : ss.E r // ss.d r z = 0 }).1,
              ss_d_prod_eq_zero ss r x.s.attach _ (fun i _ => hz_d i.1 i.2)⟩ :=
          next_congr ss r _ _ (Finset.prod_attach x.s (fun i => td.zGen i r)).symm
        rw [hZ, ss_next_prod, ← Finset.prod_attach x.s (fun i => td.zGen i (r + 1))]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (td.zGen_next i.1 r hr (by have := x.hs_ge i.1 i.2; omega)).symm
    have hsmul := ss_next_smul ss r a
      ⟨phiKVal td r hr p q (inclK r p q (Finsupp.single x 1)),
        by rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩
    calc ss.next r ⟨phiKVal td r hr p q (inclK r p q (Finsupp.single x a)), _⟩
        = ss.next r ⟨a • phiKVal td r hr p q (inclK r p q (Finsupp.single x 1)), _⟩ :=
          next_congr ss r _ _ (by rw [h1, map_smul, phiKVal_smul])
      _ = a • ss.next r ⟨phiKVal td r hr p q (inclK r p q (Finsupp.single x 1)), _⟩ := hsmul
      _ = a • phiKVal td (r + 1) (by omega) p q (Finsupp.single x 1) := by rw [hsingle]
      _ = phiKVal td (r + 1) (by omega) p q (Finsupp.single x a) := by
          rw [← phiKVal_smul, ← h1]

/-- For any `dK`-cycle `u ∈ K_r^{p,q}`, `ss.next r (phiK u) = phiK (r + 1) (projK u)`. -/
lemma phiK_comm_next (td : TransgressionData ss c g) {r : ℕ} (hr : 2 ≤ r) (p q : ℕ)
    (u : KPage c r p q) (hu : dK r p q u = 0) :
    letI := ss.ring r; letI := ss.alg r
    ss.next r ⟨phiKVal td r hr p q u, by rw [phiK_comm_d, hu, phiKVal_zero]⟩ =
      phiKVal td (r + 1) (by omega) p q (projK r p q u) := by
  letI := ss.ring r; letI := ss.alg r; letI := ss.ring (r + 1); letI := ss.alg (r + 1)
  have hdec := cycle_decomp (by omega : 1 ≤ r) u hu
  by_cases hp : r ≤ p
  · rw [dif_pos hp] at hdec
    have hval : phiKVal td r hr p q u =
        phiKVal td r hr p q (inclK r p q (projK r p q u)) +
        ss.d r (phiKVal td r hr (p - r) (q + r - 1) (hK r p q u)) := by
      conv_lhs => rw [hdec]
      rw [phiKVal_add, phiKVal_kPageCast, ← phiK_comm_d]
    have hadd := ss.next_add r
      ⟨phiKVal td r hr p q (inclK r p q (projK r p q u)),
        by rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩
      ⟨ss.d r (phiKVal td r hr (p - r) (q + r - 1) (hK r p q u)), ss.d_sq r _⟩
    have hkill : ss.next r ⟨ss.d r (phiKVal td r hr (p - r) (q + r - 1) (hK r p q u)), ss.d_sq r _⟩ = 0 :=
      (ss.next_ker r _).mpr ⟨_, rfl⟩
    rw [next_congr ss r _ _ hval, hadd, hkill, add_zero, phiK_inclK_next]
  · rw [dif_neg hp, add_zero] at hdec
    rw [next_congr ss r _ _ (congrArg (phiKVal td r hr p q) hdec), phiK_inclK_next]

/-- Upward Zeeman induction on `r ≥ 2`: given `E_2` bijectivity for `a < p`,
`phiK r a b` is injective for `a < p` and surjective for `a + r ≤ p ∨ a + b + 1 < p`. -/
lemma zeeman_upward (td : TransgressionData ss c g) (p : ℕ)
    (hE2 : ∀ a < p, ∀ b, Function.Bijective (phiK td 2 le_rfl a b)) :
    ∀ r : ℕ, (hr : 2 ≤ r) →
      (∀ a < p, ∀ b, Function.Injective (phiK td r hr a b)) ∧
      (∀ a b, (a + r ≤ p ∨ a + b + 1 < p) → Function.Surjective (phiK td r hr a b)) := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : 2 ≤ k
    · obtain ⟨hIk, hSk⟩ := ih hk2
      letI := ss.ring k; letI := ss.alg k
      letI := ss.ring (k + 1); letI := ss.alg (k + 1)
      constructor
      · intro a ha b
        rw [injective_iff_map_eq_zero]
        intro u hu
        have hu_val : phiKVal td (k + 1) hr a b u = 0 := congrArg Subtype.val hu
        let v : KPage c k a b := inclK k a b u
        have hnext0 : ss.next k ⟨phiKVal td k hk2 a b v, by rw [phiK_comm_d, dK_inclK, phiKVal_zero]⟩ = 0 := by
          rw [phiK_inclK_next, hu_val]
        obtain ⟨z, hz⟩ := (ss.next_ker k _).mp hnext0
        have hpre := ss_exists_homog_preimage_d ss (by omega : 1 ≤ k) (phiKVal_mem td hk2 a b v) ⟨z, hz⟩
        split_ifs at hpre with hka
        · obtain ⟨y, hy_mem, hy_d⟩ := hpre
          obtain ⟨w, hw⟩ := hSk (a - k) (b + k - 1) (Or.inl (by omega)) ⟨y, hy_mem⟩
          have hw_val : phiKVal td k hk2 (a - k) (b + k - 1) w = y := congrArg Subtype.val hw
          have heq : phiK td k hk2 a b
              (kPageCast (by omega : a - k + k = a) (by omega : b + k - 1 + 1 - k = b)
                (dK k (a - k) (b + k - 1) w)) =
              phiK td k hk2 a b v := by
            apply Subtype.ext
            show phiKVal td k hk2 a b _ = phiKVal td k hk2 a b v
            rw [phiKVal_kPageCast, ← phiK_comm_d, hw_val, hy_d]
          have hv_eq : kPageCast (by omega : a - k + k = a) (by omega : b + k - 1 + 1 - k = b)
              (dK k (a - k) (b + k - 1) w) = v := hIk a ha b heq
          have hproj := congrArg (projK k a b) hv_eq
          rw [projK_kPageCast, projK_dK, map_zero, projK_inclK] at hproj
          exact hproj.symm
        · have hv0 : phiK td k hk2 a b v = 0 := Subtype.ext hpre
          have hv_zero : v = 0 := (injective_iff_map_eq_zero _).mp (hIk a ha b) v hv0
          calc u = projK k a b v := (projK_inclK k a b u).symm
            _ = 0 := by rw [hv_zero, map_zero]
      · intro a b hcond ⟨y, hy⟩
        obtain ⟨x, hx_mem, hx_next⟩ := ss.next_surj k a b y hy
        have hcond_k : a + k ≤ p ∨ a + b + 1 < p := by omega
        obtain ⟨u, hu⟩ := hSk a b hcond_k ⟨x.1, hx_mem⟩
        have hu_val : phiKVal td k hk2 a b u = x.1 := congrArg Subtype.val hu
        have hdu : dK k a b u = 0 := by
          by_cases hbk : b + 1 < k
          · exact dK_eq_zero_of_lt hbk u
          · have hak : a + k < p := by omega
            have h0 : phiK td k hk2 (a + k) (b + 1 - k) (dK k a b u) = 0 := by
              apply Subtype.ext
              show phiKVal td k hk2 (a + k) (b + 1 - k) (dK k a b u) = 0
              rw [← phiK_comm_d, hu_val, x.2]
            exact (injective_iff_map_eq_zero _).mp (hIk (a + k) hak (b + 1 - k)) _ h0
        refine ⟨projK k a b u, Subtype.ext ?_⟩
        show phiKVal td (k + 1) hr a b (projK k a b u) = y
        rw [← phiK_comm_next td hk2 a b u hdu, next_congr ss k _ x.2 hu_val, hx_next]
    · have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨fun a ha b => (hE2 a ha b).1, fun a b hcond => (hE2 a (by omega) b).2⟩

/-- Downward induction on the diagonal `(p - r, r - 1)` for `r + 1 ≤ s ≤ max (p - r) (r - 1) + 2`:
`phiK s (p - r) (r - 1)` is surjective. -/
lemma zeeman_diagonal_surj (td : TransgressionData ss c g) {p r : ℕ}
    (hE2 : ∀ a < p, ∀ b, Function.Bijective (phiK td 2 le_rfl a b))
    (hr2 : 2 ≤ r) (hrp : r ≤ p) :
    ∀ s : ℕ, (hs : r + 1 ≤ s) → (hsM : s ≤ max (p - r) (r - 1) + 2) →
      Function.Surjective (phiK td s (by omega) (p - r) (r - 1)) := by
  have hup := zeeman_upward td p hE2
  set M := max (p - r) (r - 1) + 2
  suffices hdown : ∀ n : ℕ, ∀ s : ℕ, (hs : r + 1 ≤ s) → s + n = M →
      Function.Surjective (phiK td s (by omega) (p - r) (r - 1)) by
    intro s hs hsM
    exact hdown (M - s) s hs (by omega)
  intro n
  induction n with
  | zero =>
    intro s hs hsm
    have hsM : s = M := by omega
    subst hsM
    letI := ss.ring M; letI := ss.alg M
    intro ⟨y, hy⟩
    have hy0 : y = 0 :=
      ss.abutment_vanish (p - r) (r - 1) (by intro h; have := congrArg Prod.snd h; dsimp at this; omega) y hy
    refine ⟨0, Subtype.ext ?_⟩
    simp [phiK, hy0]
  | succ k ih =>
    intro s hs hsm
    have hs2 : 2 ≤ s := by omega
    letI := ss.ring s; letI := ss.alg s
    letI := ss.ring (s + 1); letI := ss.alg (s + 1)
    have hsurj_next : Function.Surjective (phiK td (s + 1) (by omega) (p - r) (r - 1)) :=
      ih (s + 1) (by omega) (by omega)
    intro ⟨x, hx⟩
    have hdx : ss.d s x = 0 := by
      have hmem := ss.d_mem s (p - r) (r - 1) hx
      rw [if_neg (by omega)] at hmem
      exact hmem
    obtain ⟨u, hu⟩ := hsurj_next ⟨ss.next s ⟨x, hdx⟩, ss.next_mem s (p - r) (r - 1) ⟨x, hdx⟩ hx⟩
    have hu_val : phiKVal td (s + 1) (by omega) (p - r) (r - 1) u = ss.next s ⟨x, hdx⟩ :=
      congrArg Subtype.val hu
    let v : KPage c s (p - r) (r - 1) := inclK s (p - r) (r - 1) u
    have hdv : ss.d s (phiKVal td s hs2 (p - r) (r - 1) v) = 0 := by
      rw [phiK_comm_d, dK_inclK, phiKVal_zero]
    have hdiff_next : ss.next s ⟨x + phiKVal td s hs2 (p - r) (r - 1) v,
        by rw [map_add, hdx, hdv, add_zero]⟩ = 0 := by
      rw [ss.next_add s ⟨x, hdx⟩ ⟨phiKVal td s hs2 (p - r) (r - 1) v, hdv⟩,
        phiK_inclK_next, hu_val, ss_add_self ss (s + 1)]
    obtain ⟨z, hz⟩ := (ss.next_ker s _).mp hdiff_next
    have hdiff_mem : x + phiKVal td s hs2 (p - r) (r - 1) v ∈ ss.piece s (p - r) (r - 1) :=
      Submodule.add_mem _ hx (phiKVal_mem td hs2 (p - r) (r - 1) v)
    have hpre := ss_exists_homog_preimage_d ss (by omega : 1 ≤ s) hdiff_mem ⟨z, hz⟩
    split_ifs at hpre with hsa
    · obtain ⟨y, hy_mem, hy_d⟩ := hpre
      have hcond : (p - r - s) + s ≤ p ∨ (p - r - s) + (r - 1 + s - 1) + 1 < p :=
        Or.inr (by omega)
      obtain ⟨w, hw⟩ := (hup s hs2).2 (p - r - s) (r - 1 + s - 1) hcond ⟨y, hy_mem⟩
      have hw_val : phiKVal td s hs2 (p - r - s) (r - 1 + s - 1) w = y := congrArg Subtype.val hw
      refine ⟨v + kPageCast (by omega : p - r - s + s = p - r)
          (by omega : r - 1 + s - 1 + 1 - s = r - 1)
          (dK s (p - r - s) (r - 1 + s - 1) w), Subtype.ext ?_⟩
      show phiKVal td s hs2 (p - r) (r - 1) _ = x
      rw [phiKVal_add, phiKVal_kPageCast, ← phiK_comm_d, hw_val, hy_d]
      calc phiKVal td s hs2 (p - r) (r - 1) v + (x + phiKVal td s hs2 (p - r) (r - 1) v)
          = x + (phiKVal td s hs2 (p - r) (r - 1) v + phiKVal td s hs2 (p - r) (r - 1) v) := by abel
        _ = x := by rw [ss_add_self ss s, add_zero]
    · refine ⟨v, Subtype.ext ?_⟩
      show phiKVal td s hs2 (p - r) (r - 1) v = x
      have hadd := congrArg (· + phiKVal td s hs2 (p - r) (r - 1) v) hpre
      dsimp only at hadd
      rw [add_assoc, ss_add_self ss s, add_zero, zero_add] at hadd
      exact hadd.symm

/-- Zeeman comparison step in the base direction:
for `p ≥ 1`, if `phiK 2 a b` is bijective for all `a < p` and all `b`,
then `phiK 2 p 0` is bijective. -/
theorem zeeman_step (td : TransgressionData ss c g) {p : ℕ} (hp1 : 1 ≤ p)
    (hE2 : ∀ a < p, ∀ b, Function.Bijective (phiK td 2 le_rfl a b)) :
    Function.Bijective (phiK td 2 le_rfl p 0) := by
  have hup := zeeman_upward td p hE2
  suffices hdown : ∀ n : ℕ, ∀ r : ℕ, (hr : 2 ≤ r) → r + n = p + 2 →
      Function.Bijective (phiK td r hr p 0) by
    exact hdown p 2 le_rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro r hr hrp
    have hr_eq : r = p + 2 := by omega
    subst hr_eq
    letI := ss.ring (p + 2); letI := ss.alg (p + 2)
    have hpq : (p, 0) ≠ (0, 0) := by intro h; have := congrArg Prod.fst h; dsimp at this; omega
    have hk0 : ∀ u : KPage c (p + 2) p 0, u = 0 := by
      have h : ∀ {r' : ℕ} (hr' : max p 0 + 2 = r') (u : KPage c r' p 0), u = 0 := by
        intro r' hr' u; cases hr'; exact kPage_vanish hpq u
      exact h (by omega)
    have he0 : ∀ y : ss.E (p + 2), y ∈ ss.piece (p + 2) p 0 → y = 0 := by
      have h : ∀ {r' : ℕ} (hr' : max p 0 + 2 = r'),
          letI := ss.ring r'; letI := ss.alg r'
          ∀ y : ss.E r', y ∈ ss.piece r' p 0 → y = 0 := by
        intro r' hr'; cases hr'; exact ss.abutment_vanish p 0 hpq
      exact h (by omega)
    constructor
    · intro u₁ u₂ _; rw [hk0 u₁, hk0 u₂]
    · intro ⟨y, hy⟩
      refine ⟨0, Subtype.ext ?_⟩
      simp [phiK, he0 y hy]
  | succ k ih =>
    intro r hr hrp
    have hbij_next : Function.Bijective (phiK td (r + 1) (by omega) p 0) :=
      ih (r + 1) (by omega) (by omega)
    letI := ss.ring r; letI := ss.alg r
    letI := ss.ring (r + 1); letI := ss.alg (r + 1)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro u hu
      have hu_val : phiKVal td r hr p 0 u = 0 := congrArg Subtype.val hu
      have hdu : dK r p 0 u = 0 := dK_eq_zero_of_lt (by omega) u
      have hproj_val : phiKVal td (r + 1) (by omega) p 0 (projK r p 0 u) = 0 := by
        rw [← phiK_comm_next td hr p 0 u hdu, next_congr ss r _ (map_zero _) hu_val, ss_next_zero]
      have hproj0 : projK r p 0 u = 0 :=
        (injective_iff_map_eq_zero _).mp hbij_next.1 _ (Subtype.ext hproj_val)
      have hdec := cycle_decomp (by omega : 1 ≤ r) u hdu
      rw [hproj0, map_zero, zero_add] at hdec
      by_cases hrle : r ≤ p
      · rw [dif_pos hrle] at hdec
        set w : KPage c r (p - r) (0 + r - 1) := hK r p 0 u
        have hdw_ss : ss.d r (phiKVal td r hr (p - r) (0 + r - 1) w) = 0 := by
          rw [phiK_comm_d]
          have h1 : phiKVal td r hr (p - r + r) (0 + r - 1 + 1 - r) (dK r (p - r) (0 + r - 1) w) =
              phiKVal td r hr p 0 u := by
            rw [← phiKVal_kPageCast td hr (by omega : p - r + r = p) (by omega : 0 + r - 1 + 1 - r = 0),
              ← hdec]
          rw [h1, hu_val]
        have hdiag_surj : Function.Surjective (phiK td (r + 1) (by omega) (p - r) (r - 1)) :=
          zeeman_diagonal_surj td hE2 hr hrle (r + 1) le_rfl (by omega)
        have h0r : 0 + r - 1 = r - 1 := by omega
        obtain ⟨t, ht⟩ := hdiag_surj
          ⟨ss.next r ⟨phiKVal td r hr (p - r) (0 + r - 1) w, hdw_ss⟩, by
            simpa [h0r] using ss.next_mem r (p - r) (0 + r - 1)
              ⟨phiKVal td r hr (p - r) (0 + r - 1) w, hdw_ss⟩ (phiKVal_mem td hr _ _ w)⟩
        have ht_val : phiKVal td (r + 1) (by omega) (p - r) (r - 1) t =
            ss.next r ⟨phiKVal td r hr (p - r) (0 + r - 1) w, hdw_ss⟩ :=
          congrArg Subtype.val ht
        let t' : KPage c r (p - r) (0 + r - 1) :=
          kPageCast rfl h0r.symm (inclK r (p - r) (r - 1) t)
        have hdt' : dK r (p - r) (0 + r - 1) t' = 0 := by
          dsimp only [t']
          rw [dK_kPageCast, dK_inclK, map_zero]
        have hdt'_ss : ss.d r (phiKVal td r hr (p - r) (0 + r - 1) t') = 0 := by
          rw [phiK_comm_d, hdt', phiKVal_zero]
        have hsum_next : ss.next r ⟨phiKVal td r hr (p - r) (0 + r - 1) (w + t'),
            by rw [phiKVal_add, map_add, hdw_ss, hdt'_ss, add_zero]⟩ = 0 := by
          have hadd := ss.next_add r
            ⟨phiKVal td r hr (p - r) (0 + r - 1) w, hdw_ss⟩
            ⟨phiKVal td r hr (p - r) (0 + r - 1) t', hdt'_ss⟩
          rw [next_congr ss r _ _ (phiKVal_add td hr _ _ w t'), hadd]
          have ht'_next : ss.next r ⟨phiKVal td r hr (p - r) (0 + r - 1) t', hdt'_ss⟩ =
              phiKVal td (r + 1) (by omega) (p - r) (r - 1) t := by
            rw [next_congr ss r _ _ (phiKVal_kPageCast td hr rfl h0r.symm _),
              phiK_inclK_next]
          rw [ht'_next, ht_val, ss_add_self ss (r + 1)]
        obtain ⟨z, hz⟩ := (ss.next_ker r _).mp hsum_next
        have hpre := ss_exists_homog_preimage_d ss (by omega : 1 ≤ r)
          (phiKVal_mem td hr (p - r) (0 + r - 1) (w + t')) ⟨z, hz⟩
        split_ifs at hpre with h2r
        · obtain ⟨y, hy_mem, hy_d⟩ := hpre
          obtain ⟨s, hs⟩ := (hup r hr).2 (p - r - r) (0 + r - 1 + r - 1) (Or.inl (by omega)) ⟨y, hy_mem⟩
          have hs_val : phiKVal td r hr (p - r - r) (0 + r - 1 + r - 1) s = y :=
            congrArg Subtype.val hs
          have hzero_phi : phiK td r hr (p - r) (0 + r - 1)
              (w + t' + kPageCast (by omega : p - r - r + r = p - r)
                (by omega : 0 + r - 1 + r - 1 + 1 - r = 0 + r - 1)
                (dK r (p - r - r) (0 + r - 1 + r - 1) s)) = 0 := by
            apply Subtype.ext
            show phiKVal td r hr (p - r) (0 + r - 1) _ = 0
            rw [phiKVal_add, phiKVal_kPageCast, ← phiK_comm_d, hs_val, hy_d, ss_add_self ss r]
          have hzero_k : w + t' + kPageCast (by omega : p - r - r + r = p - r)
              (by omega : 0 + r - 1 + r - 1 + 1 - r = 0 + r - 1)
              (dK r (p - r - r) (0 + r - 1 + r - 1) s) = 0 :=
            (injective_iff_map_eq_zero _).mp ((hup r hr).1 (p - r) (by omega) (0 + r - 1)) _ hzero_phi
          have hd_zero := congrArg (dK r (p - r) (0 + r - 1)) hzero_k
          rw [map_add, map_add, hdt', add_zero, dK_kPageCast, dK_dK, map_zero, add_zero, map_zero] at hd_zero
          rw [hdec, hd_zero, map_zero]
        · have hzero_k : w + t' = 0 :=
            (injective_iff_map_eq_zero _).mp ((hup r hr).1 (p - r) (by omega) (0 + r - 1)) _
              (Subtype.ext hpre)
          have hd_zero := congrArg (dK r (p - r) (0 + r - 1)) hzero_k
          rw [map_add, hdt', add_zero, map_zero] at hd_zero
          rw [hdec, hd_zero, map_zero]
      · rw [dif_neg hrle] at hdec; exact hdec
    · intro ⟨x, hx⟩
      have hdx : ss.d r x = 0 := by
        have hmem := ss.d_mem r p 0 hx
        rw [if_neg (by omega)] at hmem
        exact hmem
      obtain ⟨u, hu⟩ := hbij_next.2 ⟨ss.next r ⟨x, hdx⟩, ss.next_mem r p 0 ⟨x, hdx⟩ hx⟩
      have hu_val : phiKVal td (r + 1) (by omega) p 0 u = ss.next r ⟨x, hdx⟩ :=
        congrArg Subtype.val hu
      let v : KPage c r p 0 := inclK r p 0 u
      have hdv : ss.d r (phiKVal td r hr p 0 v) = 0 := by
        rw [phiK_comm_d, dK_inclK, phiKVal_zero]
      have hdiff_next : ss.next r ⟨x + phiKVal td r hr p 0 v,
          by rw [map_add, hdx, hdv, add_zero]⟩ = 0 := by
        rw [ss.next_add r ⟨x, hdx⟩ ⟨phiKVal td r hr p 0 v, hdv⟩,
          phiK_inclK_next, hu_val, ss_add_self ss (r + 1)]
      obtain ⟨z, hz⟩ := (ss.next_ker r _).mp hdiff_next
      have hdiff_mem : x + phiKVal td r hr p 0 v ∈ ss.piece r p 0 :=
        Submodule.add_mem _ hx (phiKVal_mem td hr p 0 v)
      have hpre := ss_exists_homog_preimage_d ss (by omega : 1 ≤ r) hdiff_mem ⟨z, hz⟩
      split_ifs at hpre with hrp'
      · obtain ⟨y, hy_mem, hy_d⟩ := hpre
        obtain ⟨w, hw⟩ := (hup r hr).2 (p - r) (0 + r - 1) (Or.inl (by omega)) ⟨y, hy_mem⟩
        have hw_val : phiKVal td r hr (p - r) (0 + r - 1) w = y := congrArg Subtype.val hw
        refine ⟨v + kPageCast (by omega : p - r + r = p)
            (by omega : 0 + r - 1 + 1 - r = 0)
            (dK r (p - r) (0 + r - 1) w), Subtype.ext ?_⟩
        show phiKVal td r hr p 0 _ = x
        rw [phiKVal_add, phiKVal_kPageCast, ← phiK_comm_d, hw_val, hy_d]
        calc phiKVal td r hr p 0 v + (x + phiKVal td r hr p 0 v)
            = x + (phiKVal td r hr p 0 v + phiKVal td r hr p 0 v) := by abel
          _ = x := by rw [ss_add_self ss r, add_zero]
      · refine ⟨v, Subtype.ext ?_⟩
        show phiKVal td r hr p 0 v = x
        have hadd := congrArg (· + phiKVal td r hr p 0 v) hpre
        dsimp only at hadd
        rw [add_assoc, ss_add_self ss r, add_zero, zero_add] at hadd
        exact hadd.symm

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Comparison
