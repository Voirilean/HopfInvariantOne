import HopfInvariantOne.Specs.Chapter4V2SecOpsAux
import HopfInvariantOne.Specs.SecOpsAlgSpan
import HopfInvariantOne.Impl.MinimalResolution.Main

/-!
# Adams §4.2/§4.6 main assembly (`M10L_SECOPS_ALG_MAIN`)

Proves `TopCoefficientSpanning → SqGenSpanning → PairNormIdentity → AlgSyzygyStatement`:
1. Take the standard minimal cycles `Z p` (`p : PairIdx k`) from `partialMinimalResolution`.
2. Form `w₁ = Sq¹ · Z_{k,k} + ∑_{i ≤ k-2} c_i · Z_{i,k}`, where `c_i` comes from
   `SqGenSpanning` for `J = k`. Since `Sq¹ · Sq^{2^k} = Sq^{2^k + 1}` by the Adem relation,
   the `k`-th coordinate of `w₁` cancels, leaving a cycle supported in `r ≤ k - 1`.
3. Descending induction on the top support index `m` using `TopCoefficientSpanning`
   decomposes `w₁` into a linear combination of `Z_p` with `p.1.2.val ≤ k - 1`.
4. Adding the two combinations gives a syzygy `∑_p a_p Z_p = 0` whose `(0, k)`-coefficient
   is untouched (`a_{0,k} = c_0`), so `PairNormIdentity` yields `⟨ξ₁^{2^k}, a_{0,k}⟩ = 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgMain

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsAlgSpan

private lemma steenrod_add_self (x : SteenrodAlgebra) : x + x = 0 := by
  have h : x + x = ((1 : ZMod 2) + (1 : ZMod 2)) • x := by
    rw [add_smul, one_smul]
  rw [h, show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]

private lemma steenrod_eq_of_add_eq_zero {x y : SteenrodAlgebra} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  simpa [add_assoc, steenrod_add_self] using h1

private lemma sqMonomial_append (I J : List ℕ) :
    sqMonomial (I ++ J) = sqMonomial I * sqMonomial J := by
  simp [sqMonomial, List.map_append, List.prod_append]

/-- Multiplication in the Steenrod algebra respects `steenrodDegreePiece`. -/
private lemma mul_mem_degreePiece {d₁ d₂ : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece d₁) (hy : y ∈ steenrodDegreePiece d₂) :
    x * y ∈ steenrodDegreePiece (d₁ + d₂) := by
  refine Submodule.span_induction
    (p := fun a _ => a * y ∈ steenrodDegreePiece (d₁ + d₂)) ?_ ?_ ?_ ?_ hx
  · rintro a ⟨I, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => sqMonomial I * b ∈ steenrodDegreePiece (I.sum + d₂)) ?_ ?_ ?_ ?_ hy
    · rintro b ⟨J, rfl, rfl⟩
      rw [← sqMonomial_append]
      exact Submodule.subset_span ⟨I ++ J, by simp, rfl⟩
    · dsimp only; rw [mul_zero]; exact Submodule.zero_mem _
    · intro b₁ b₂ _ _ ih₁ ih₂
      dsimp only; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    · intro c b _ ih
      dsimp only; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  · dsimp only; rw [zero_mul]; exact Submodule.zero_mem _
  · intro a₁ a₂ _ _ ih₁ ih₂
    dsimp only; rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c a _ ih
    dsimp only; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- `Sq¹ · Sq^{2^k} = Sq^{2^k + 1}` for `k ≥ 1`. -/
private lemma sq_one_mul_sq_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Specs.SteenrodAlgebra.sq 1 * Specs.SteenrodAlgebra.sq (2 ^ k) =
      Specs.SteenrodAlgebra.sq (2 ^ k + 1) := by
  have hlt : 1 < 2 * 2 ^ k := by
    have : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    omega
  have hadem := sq_adem (a := 1) (b := 2 ^ k) (by omega) hlt
  have hrange : (1 / 2 + 1 : ℕ) = 1 := by norm_num
  rw [hrange, Finset.sum_range_one] at hadem
  simp only [Nat.sub_zero, mul_zero, sq_zero, mul_one] at hadem
  have hchoose : Nat.choose (2 ^ k - 1) 1 = 2 ^ k - 1 := Nat.choose_one_right _
  rw [hchoose] at hadem
  have hodd : ((2 ^ k - 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [mul_comm, ← Nat.pow_succ]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hsub : 2 ^ k - 1 = 2 * (2 ^ (k - 1) - 1) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, Nat.cast_one]
  rw [hodd, one_smul, add_comm 1 (2 ^ k)] at hadem
  exact hadem

/-- Left-multiplication of a finitely supported element of `C₁` by `a : SteenrodAlgebra`. -/
private noncomputable def leftMulFinsupp (a : SteenrodAlgebra) (z : ℕ →₀ SteenrodAlgebra) :
    ℕ →₀ SteenrodAlgebra :=
  z.mapRange (a * ·) (mul_zero a)

@[simp]
private lemma leftMulFinsupp_apply (a : SteenrodAlgebra) (z : ℕ →₀ SteenrodAlgebra) (r : ℕ) :
    leftMulFinsupp a z r = a * z r := rfl

private lemma d1Free_leftMulFinsupp (a : SteenrodAlgebra) (z : ℕ →₀ SteenrodAlgebra) :
    d1Free (leftMulFinsupp a z) = a * d1Free z := by
  classical
  unfold d1Free
  simp only [Finsupp.lsum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  have hsub : (leftMulFinsupp a z).support ⊆ z.support := Finsupp.support_mapRange
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [mul_assoc]
  · intro r _ hr
    have h0 : leftMulFinsupp a z r = 0 := Finsupp.not_mem_support_iff.mp hr
    rw [h0, zero_mul]

private lemma freeHomogDeg_leftMulFinsupp {N M : ℕ} {a : SteenrodAlgebra}
    {z : ℕ →₀ SteenrodAlgebra} (hMN : M ≤ N) (ha : a ∈ steenrodDegreePiece (N - M))
    (hz : FreeHomogDeg z M) :
    FreeHomogDeg (leftMulFinsupp a z) N := by
  intro r
  constructor
  · intro hr
    have hzr : z r = 0 := (hz r).1 (by omega)
    simp [hzr]
  · by_cases hrM : 2 ^ r ≤ M
    · have hmul := mul_mem_degreePiece ha (hz r).2
      have hdeg : N - M + (M - 2 ^ r) = N - 2 ^ r := by omega
      rwa [hdeg] at hmul
    · have hzr : z r = 0 := (hz r).1 (by omega)
      simp [hzr, Submodule.zero_mem]

private lemma freeHomogDeg_add {N : ℕ} {z₁ z₂ : ℕ →₀ SteenrodAlgebra}
    (h₁ : FreeHomogDeg z₁ N) (h₂ : FreeHomogDeg z₂ N) :
    FreeHomogDeg (z₁ + z₂) N := by
  intro r
  constructor
  · intro hr
    simp [(h₁ r).1 hr, (h₂ r).1 hr]
  · exact Submodule.add_mem _ (h₁ r).2 (h₂ r).2

private lemma freeHomogDeg_sum {ι : Type} {s : Finset ι} {N : ℕ}
    {f : ι → (ℕ →₀ SteenrodAlgebra)} (hf : ∀ i ∈ s, FreeHomogDeg (f i) N) :
    FreeHomogDeg (∑ i ∈ s, f i) N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r
    exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact freeHomogDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma d1Free_eq_sum_range {z : ℕ →₀ SteenrodAlgebra} {m : ℕ}
    (hcut : ∀ r, m < r → z r = 0) :
    d1Free z = ∑ r ∈ Finset.range (m + 1), z r * Specs.SteenrodAlgebra.sq (2 ^ r) := by
  classical
  unfold d1Free
  simp only [Finsupp.lsum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum]
  have hsub : z.support ⊆ Finset.range (m + 1) := by
    intro r hr
    rw [Finset.mem_range]
    by_contra hge
    exact Finsupp.mem_support_iff.mp hr (hcut r (by omega))
  rw [Finset.sum_subset hsub]
  intro r _ hr
  rw [Finsupp.not_mem_support_iff.mp hr, zero_mul]

/-- Descending induction on the top support index `m ≤ k`: any cycle `w` of internal
degree `N` with `d₁ w = 0` and support in `r ≤ m` (where `2^m ≤ N`) decomposes into a
`SteenrodAlgebra`-linear combination of standard cycles `Z p` with `p.1.2.val ≤ m`. -/
private lemma decompose_cycle
    (hspan : TopCoefficientSpanning)
    {k N : ℕ}
    (Z : PairIdx k → (ℕ →₀ SteenrodAlgebra))
    (hZ_cyc : ∀ p, IsMinimalCycle (Z p))
    (hZ_deg : ∀ p, FreeHomogDeg (Z p) (pairDeg p))
    (hZ_top : ∀ p, Z p p.1.2.val = Specs.SteenrodAlgebra.sq (2 ^ p.1.1.val))
    (hZ_cut : ∀ p r, p.1.2.val < r → Z p r = 0) :
    ∀ m : ℕ, m ≤ k → 2 ^ m ≤ N →
      ∀ w : ℕ →₀ SteenrodAlgebra,
        d1Free w = 0 →
        FreeHomogDeg w N →
        (∀ r, m < r → w r = 0) →
        ∃ coeff : PairIdx k → SteenrodAlgebra,
          (∀ p : PairIdx k, m < p.1.2.val → coeff p = 0) ∧
          (∀ p : PairIdx k, coeff p ∈ steenrodDegreePiece (N - pairDeg p)) ∧
          (∀ r : ℕ, w r = ∑ p : PairIdx k, coeff p * Z p r) := by
  intro m
  induction m with
  | zero =>
    intro hmk h2N w hd1 hwdeg hcut
    have hd1_0 : w 0 * Specs.SteenrodAlgebra.sq 1 = 0 := by
      have hsum := d1Free_eq_sum_range hcut
      rw [hd1, Finset.sum_range_one] at hsum
      simpa using hsum.symm
    obtain ⟨a0, ha0_deg, ha0_eq⟩ := hspan.1 (N - 1) (w 0) (hwdeg 0).2 hd1_0
    let p00 : PairIdx k := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), ⟨le_rfl, by simp⟩⟩
    refine ⟨fun p => if p = p00 then a0 else 0, ?_, ?_, ?_⟩
    · intro p hp
      have hne : p ≠ p00 := by
        intro h; subst h; simp [p00] at hp
      simp [hne]
    · intro p
      by_cases hp : p = p00
      · subst hp
        simp only [↓reduceIte]
        have hpd : pairDeg p00 = 2 := by simp [p00, pairDeg]
        have hsub : N - 1 - 1 = N - pairDeg p00 := by omega
        rwa [← hsub]
      · simp [hp, Submodule.zero_mem]
    · intro r
      rw [Finset.sum_eq_single p00]
      · simp only [↓reduceIte]
        cases r with
        | zero =>
          have htop : Z p00 0 = Specs.SteenrodAlgebra.sq 1 := by
            simpa [p00] using hZ_top p00
          rw [htop, ha0_eq]
        | succ r' =>
          rw [hcut (r' + 1) (by omega), hZ_cut p00 (r' + 1) (by simp [p00]), mul_zero]
      · intro p _ hp
        simp [hp]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ p00))
  | succ J' ih =>
    intro hmk h2N w hd1 hwdeg hcut
    set J : ℕ := J' + 1
    have hJ1 : 1 ≤ J := by omega
    set d : ℕ := N - 2 ^ J
    have hdJ : d + 2 ^ J = N := Nat.sub_add_cancel h2N
    -- Show `w J * sq (2^J) ∈ expandSpan (d + 2^J) (2^(J - 1))`.
    have hsum_d1 := d1Free_eq_sum_range hcut
    rw [hd1, Finset.sum_range_succ] at hsum_d1
    have hwJ_eq : w J * Specs.SteenrodAlgebra.sq (2 ^ J) =
        ∑ r ∈ Finset.range J, w r * Specs.SteenrodAlgebra.sq (2 ^ r) :=
      (steenrod_eq_of_add_eq_zero hsum_d1.symm).symm
    have hmem_expand : w J * Specs.SteenrodAlgebra.sq (2 ^ J) ∈ expandSpan (d + 2 ^ J) (2 ^ (J - 1)) := by
      rw [hwJ_eq]
      refine Submodule.sum_mem _ fun r hr => ?_
      rw [Finset.mem_range] at hr
      refine Submodule.subset_span ⟨r, Nat.pow_le_pow_right (by norm_num) (by omega),
        w r, ?_, rfl⟩
      rw [hdJ]
      exact (hwdeg r).2
    -- Apply `hspan.2` to expand `w J`.
    obtain ⟨b, hb_deg, hb_eq⟩ := hspan.2 J d hJ1 (w J) (hwdeg J).2 hmem_expand
    -- Define the `J`-level coefficients `cJ`.
    let cJ : PairIdx k → SteenrodAlgebra :=
      fun p => if p.1.2.val = J ∧ 2 ^ p.1.1.val ≤ d then b p.1.1.val else 0
    have hcJ_deg : ∀ p : PairIdx k, cJ p ∈ steenrodDegreePiece (N - pairDeg p) := by
      intro p
      by_cases hcond : p.1.2.val = J ∧ 2 ^ p.1.1.val ≤ d
      · simp only [cJ, if_pos hcond]
        have hiJ : p.1.1.val ≤ J := by have := p.2.1; omega
        have hine : p.1.1.val ≠ J - 1 := by have := p.2.2; omega
        have hbd := hb_deg p.1.1.val hiJ hine hcond.2
        have hdeg_eq : d - 2 ^ p.1.1.val = N - pairDeg p := by
          unfold pairDeg
          rw [hcond.1]
          omega
        rwa [← hdeg_eq]
      · simp [cJ, if_neg hcond, Submodule.zero_mem]
    -- Define the residual cycle `w' = w + ∑ p, cJ p • Z p`.
    let w' : ℕ →₀ SteenrodAlgebra := w + ∑ p : PairIdx k, leftMulFinsupp (cJ p) (Z p)
    have hw'_d1 : d1Free w' = 0 := by
      simp only [w', map_add, map_sum, hd1, zero_add]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [d1Free_leftMulFinsupp, (hZ_cyc p).1, mul_zero]
    have hw'_deg : FreeHomogDeg w' N := by
      refine freeHomogDeg_add hwdeg (freeHomogDeg_sum fun p _ => ?_)
      by_cases hcond : p.1.2.val = J ∧ 2 ^ p.1.1.val ≤ d
      · have hpair_le : pairDeg p ≤ N := by
          unfold pairDeg
          rw [hcond.1]
          omega
        exact freeHomogDeg_leftMulFinsupp hpair_le (hcJ_deg p) (hZ_deg p)
      · have hc0 : cJ p = 0 := by simp [cJ, hcond]
        intro r
        simp [hc0, Submodule.zero_mem]
    have hw'_cut : ∀ r, J' < r → w' r = 0 := by
      intro r hr
      by_cases hrJ : r = J
      · subst hrJ
        simp only [w', Finsupp.add_apply, Finsupp.finset_sum_apply, leftMulFinsupp_apply]
        -- Match `∑ p, cJ p * Z p J` with `hb_eq`.
        have hsum_eq : ∑ p : PairIdx k, cJ p * Z p J = w J := by
          rw [hb_eq]
          simp only [cJ, ite_mul, zero_mul]
          rw [← Finset.sum_filter (p := fun p : PairIdx k => p.1.2.val = J ∧ 2 ^ p.1.1.val ≤ d)]
          refine Finset.sum_bij (fun p _ => p.1.1.val) ?_ ?_ ?_ ?_
          · intro p hp
            have hp' := (Finset.mem_filter.mp hp).2
            have hiJ : p.1.1.val ≤ J := by have := p.2.1; omega
            have hine : p.1.1.val ≠ J - 1 := by have := p.2.2; omega
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hine, hp'.2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp₁' := (Finset.mem_filter.mp hp₁).2
            have hp₂' := (Finset.mem_filter.mp hp₂).2
            apply Subtype.ext
            apply Prod.ext <;> apply Fin.ext
            · exact heq
            · exact hp₁'.1.trans hp₂'.1.symm
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi
            refine ⟨⟨(⟨i, by omega⟩, ⟨J, by omega⟩), ⟨by dsimp; omega, by dsimp; omega⟩⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hi.2.2
          · intro p hp
            have hp' := (Finset.mem_filter.mp hp).2
            have htop : Z p J = Specs.SteenrodAlgebra.sq (2 ^ p.1.1.val) := by
              have := hZ_top p
              rwa [hp'.1] at this
            rw [htop]
        rw [hsum_eq, steenrod_add_self]
      · have hrgt : J < r := by omega
        simp only [w', Finsupp.add_apply, Finsupp.finset_sum_apply, leftMulFinsupp_apply]
        rw [hcut r hrgt, zero_add]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hcond : p.1.2.val = J ∧ 2 ^ p.1.1.val ≤ d
        · rw [hZ_cut p r (by omega), mul_zero]
        · simp [cJ, hcond]
    have h2N' : 2 ^ J' ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2N
    obtain ⟨coeff', hcoeff'_cut, hcoeff'_deg, hcoeff'_sum⟩ :=
      ih (by omega) h2N' w' hw'_d1 hw'_deg hw'_cut
    refine ⟨fun p => cJ p + coeff' p, ?_, ?_, ?_⟩
    · intro p hp
      have hc0 : cJ p = 0 := by simp [cJ, show p.1.2.val ≠ J by omega]
      have h0' : coeff' p = 0 := hcoeff'_cut p (by omega)
      simp [hc0, h0']
    · intro p
      exact Submodule.add_mem _ (hcJ_deg p) (hcoeff'_deg p)
    · intro r
      have h1 := hcoeff'_sum r
      simp only [w', Finsupp.add_apply, Finsupp.finset_sum_apply, leftMulFinsupp_apply] at h1
      calc w r
          = w r + (∑ p : PairIdx k, cJ p * Z p r) + (∑ p : PairIdx k, cJ p * Z p r) := by
              rw [add_assoc, steenrod_add_self, add_zero]
        _ = (∑ p : PairIdx k, coeff' p * Z p r) + (∑ p : PairIdx k, cJ p * Z p r) := by
              rw [← h1]
        _ = ∑ p : PairIdx k, (cJ p + coeff' p) * Z p r := by
              rw [add_comm, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => by rw [add_mul]

/-- Main assembly: construct the Milnor-normalized syzygy of standard minimal cycles
from `TopCoefficientSpanning`, `SqGenSpanning`, and `PairNormIdentity`. -/
theorem main
    (hspan : TopCoefficientSpanning)
    (hsqgen : SqGenSpanning)
    (hnorm : PairNormIdentity) :
    AlgSyzygyStatement := by
  intro S α P hP k hk
  classical
  -- Step 1: Extract standard minimal cycles `Z p` from `partialMinimalResolution` (card M7).
  have hM7 := HopfInvariantOne.Impl.MinimalResolution.Main.partialMinimalResolution
  let Zdata : ∀ p : PairIdx k,
      { z : ℕ →₀ SteenrodAlgebra //
        IsMinimalCycle z ∧ FreeHomogDeg z (pairDeg p) ∧
          z p.1.2.val = Specs.SteenrodAlgebra.sq (2 ^ p.1.1.val) ∧
          (∀ r : ℕ, p.1.2.val < r → z r = 0) } := fun p =>
    Classical.choice (by
      obtain ⟨z, hz⟩ := hM7 p.1.1.val p.1.2.val p.2.1 p.2.2
      exact ⟨⟨z, hz⟩⟩)
  let Z : PairIdx k → (ℕ →₀ SteenrodAlgebra) := fun p => (Zdata p).1
  have hZ_cyc : ∀ p, IsMinimalCycle (Z p) := fun p => (Zdata p).2.1
  have hZ_deg : ∀ p, FreeHomogDeg (Z p) (pairDeg p) := fun p => (Zdata p).2.2.1
  have hZ_top : ∀ p, Z p p.1.2.val = Specs.SteenrodAlgebra.sq (2 ^ p.1.1.val) :=
    fun p => (Zdata p).2.2.2.1
  have hZ_cut : ∀ p r, p.1.2.val < r → Z p r = 0 := fun p => (Zdata p).2.2.2.2
  -- Step 2: Use `SqGenSpanning` to expand `Sq^{2^k + 1}` via `Sq^{2^i}` (`i ≤ k - 2`).
  obtain ⟨c, hc_deg, hc_eq⟩ := hsqgen k hk
  let pkk : PairIdx k := ⟨(⟨k, by omega⟩, ⟨k, by omega⟩), ⟨le_rfl, by simp⟩⟩
  let cTop : PairIdx k → SteenrodAlgebra :=
    fun p =>
      (if p = pkk then Specs.SteenrodAlgebra.sq 1 else 0) +
      (if p.1.2.val = k ∧ p.1.1.val ≤ k - 2 then c p.1.1.val else 0)
  have hcTop_deg : ∀ p : PairIdx k, cTop p ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - pairDeg p) := by
    intro p
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hp : p = pkk
      · subst hp
        simp only [↓reduceIte]
        have hpd : pairDeg pkk = 2 ^ (k + 1) := by
          unfold pairDeg; simp only [pkk]; rw [pow_succ]; ring
        rw [hpd, show 2 ^ (k + 1) + 1 - 2 ^ (k + 1) = 1 by omega]
        exact sq_mem_degreePiece 1
      · simp [hp, Submodule.zero_mem]
    · by_cases hcond : p.1.2.val = k ∧ p.1.1.val ≤ k - 2
      · simp only [if_pos hcond]
        have hdeg_eq : 2 ^ k + 1 - 2 ^ p.1.1.val = 2 ^ (k + 1) + 1 - pairDeg p := by
          unfold pairDeg
          rw [hcond.1]
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega
        rw [← hdeg_eq]
        exact hc_deg p.1.1.val hcond.2
      · simp [hcond, Submodule.zero_mem]
  -- Define `w₁ = ∑ p, cTop p • Z p`.
  let w₁ : ℕ →₀ SteenrodAlgebra := ∑ p : PairIdx k, leftMulFinsupp (cTop p) (Z p)
  have hw₁_d1 : d1Free w₁ = 0 := by
    simp only [w₁, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [d1Free_leftMulFinsupp, (hZ_cyc p).1, mul_zero]
  have hw₁_deg : FreeHomogDeg w₁ (2 ^ (k + 1) + 1) := by
    refine freeHomogDeg_sum fun p _ => ?_
    have hpair_le : pairDeg p ≤ 2 ^ (k + 1) + 1 := by
      unfold pairDeg
      have h1 : 2 ^ p.1.1.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ p.1.2.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega
    exact freeHomogDeg_leftMulFinsupp hpair_le (hcTop_deg p) (hZ_deg p)
  have hw₁_cut : ∀ r, k - 1 < r → w₁ r = 0 := by
    intro r hr
    by_cases hrk : r = k
    · rw [hrk]
      simp only [w₁, Finsupp.finset_sum_apply, leftMulFinsupp_apply]
      have hsplit :
          ∑ p : PairIdx k, cTop p * Z p k =
            (∑ p : PairIdx k, (if p = pkk then Specs.SteenrodAlgebra.sq 1 else 0) * Z p k) +
            (∑ p : PairIdx k, (if p.1.2.val = k ∧ p.1.1.val ≤ k - 2 then c p.1.1.val else 0) * Z p k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by simp only [cTop, add_mul]
      rw [hsplit]
      have hterm1 :
          ∑ p : PairIdx k, (if p = pkk then Specs.SteenrodAlgebra.sq 1 else 0) * Z p k =
            Specs.SteenrodAlgebra.sq (2 ^ k + 1) := by
        rw [Finset.sum_eq_single pkk]
        · simp only [↓reduceIte]
          have htop : Z pkk k = Specs.SteenrodAlgebra.sq (2 ^ k) := by
            simpa [pkk] using hZ_top pkk
          rw [htop, sq_one_mul_sq_two_pow (by omega)]
        · intro p _ hp; simp [hp]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ pkk))
      have hterm2 :
          ∑ p : PairIdx k,
            (if p.1.2.val = k ∧ p.1.1.val ≤ k - 2 then c p.1.1.val else 0) * Z p k =
            Specs.SteenrodAlgebra.sq (2 ^ k + 1) := by
        rw [hc_eq]
        simp only [ite_mul, zero_mul]
        rw [← Finset.sum_filter (p := fun p : PairIdx k => p.1.2.val = k ∧ p.1.1.val ≤ k - 2)]
        refine Finset.sum_bij (fun p _ => p.1.1.val) ?_ ?_ ?_ ?_
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_range]; dsimp only; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' := (Finset.mem_filter.mp hp₁).2
          have hp₂' := (Finset.mem_filter.mp hp₂).2
          apply Subtype.ext
          apply Prod.ext <;> apply Fin.ext
          · exact heq
          · exact hp₁'.1.trans hp₂'.1.symm
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨⟨(⟨i, by omega⟩, ⟨k, by omega⟩), ⟨by dsimp; omega, by dsimp; omega⟩⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          have htop : Z p k = Specs.SteenrodAlgebra.sq (2 ^ p.1.1.val) := by
            have := hZ_top p
            rwa [hp'.1] at this
          simp only [if_pos hp', htop]
      rw [hterm1, hterm2, steenrod_add_self]
    · have hrgt : k < r := by omega
      simp only [w₁, Finsupp.finset_sum_apply, leftMulFinsupp_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hZ_cut p r (by have := p.1.2.isLt; omega), mul_zero]
  -- Step 3: Decompose `w₁` via `decompose_cycle` at `m = k - 1`.
  have h2N : 2 ^ (k - 1) ≤ 2 ^ (k + 1) + 1 := by
    have : 2 ^ (k - 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨coeff, hcoeff_cut, hcoeff_deg, hcoeff_sum⟩ :=
    decompose_cycle hspan Z hZ_cyc hZ_deg hZ_top hZ_cut (k - 1) (by omega) h2N w₁
      hw₁_d1 hw₁_deg hw₁_cut
  -- Step 4: Assemble `SyzygyData` with `a p = cTop p + coeff p`.
  refine ⟨{
    Z := Z
    hN := hZ_deg
    hcut := hZ_cut
    hz := hZ_cyc
    a := fun p => cTop p + coeff p
    ha := fun p => Submodule.add_mem _ (hcTop_deg p) (hcoeff_deg p)
    hlin := fun r => by
      have h1 := hcoeff_sum r
      simp only [w₁, Finsupp.finset_sum_apply, leftMulFinsupp_apply] at h1
      calc ∑ p : PairIdx k, (cTop p + coeff p) * Z p r
          = (∑ p : PairIdx k, cTop p * Z p r) + (∑ p : PairIdx k, coeff p * Z p r) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => add_mul _ _ _
        _ = (∑ p : PairIdx k, cTop p * Z p r) + (∑ p : PairIdx k, cTop p * Z p r) := by
              rw [← h1]
        _ = 0 := steenrod_add_self _
    hN1 := fun p => by
      unfold pairDeg
      have h1 : 1 ≤ 2 ^ p.1.1.val := Nat.one_le_two_pow
      exact Nat.le_add_right_of_le h1
    hQ := fun p => by
      unfold pairDeg
      have h1 : 2 ^ p.1.1.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ p.1.2.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega
  }, hZ_top, ?_⟩
  -- Step 5: Verify `MilnorNormalized` using `PairNormIdentity`.
  unfold MilnorNormalized
  have hp0_ne : pair0k hk ≠ pkk := by
    intro h
    have h0 : (pair0k hk).1.1.val = pkk.1.1.val := by rw [h]
    simp only [pair0k, pkk] at h0
    omega
  have hp0_cond : (pair0k hk).1.2.val = k ∧ (pair0k hk).1.1.val ≤ k - 2 := by
    change k = k ∧ 0 ≤ k - 2
    exact ⟨rfl, Nat.zero_le _⟩
  have hcoeff0 : coeff (pair0k hk) = 0 := hcoeff_cut (pair0k hk) (by simp only [pair0k]; omega)
  have ha0 : cTop (pair0k hk) + coeff (pair0k hk) = c 0 := by
    simp only [cTop, if_neg hp0_ne, if_pos hp0_cond, hcoeff0, zero_add, add_zero]
    rfl
  change P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) 1)
    (cTop (pair0k hk) + coeff (pair0k hk)) = 1
  rw [ha0]
  exact hnorm P hP k hk c hc_deg hc_eq.symm

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgMain
