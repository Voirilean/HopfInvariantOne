import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
import HopfInvariantOne.Specs.SecOpsAlgSpan
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTop.Basic

/-!
# Adams §4.2 + Lemma 2.2.1: decomposition of a difference of two standard cycles

We prove `HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux.StdCycleDiffDecompStatement`:
for every family `S` of Steenrod square operations, every graded action `α` and every `k ≥ 3`
there is a syzygy datum `D : SyzygyData S α k` with `StandardCycles D` such that the difference
`z₂ + z₁` of any two standard cycles `z₁ z₂ : StdCycle S α k` (internal degree `2^k + 1`,
cutoff `k`, top coefficient `Sq¹`) is a linear combination
`z₂ + z₁ = ∑_{p : PairIdx k, p.snd < k} coeff p • D.Z p` of the *lower* standard cycles of `D`,
with `coeff p ∈ A_{2^k + 1 - pairDeg p}`.

The proof reduces entirely to mainline results:

* `Impl.SteenrodMilnor.Main.pairing_exists` provides a Milnor pairing `P`;
* `Impl.SecondaryOps.Chapter4V2.SecOps.Alg.algSyzygy` provides the syzygy datum `D`
  together with `StandardCycles D`;
* since both `z₁` and `z₂` are cut off at `J = k` and have `k`-th coefficient `Sq¹`, the
  difference `w = z₂.z + z₁.z` is a minimal cycle of internal degree `2^k + 1` whose support
  is contained in `r ≤ k - 1`;
* the descending-induction decomposition `decompose_cycle` (Adams 1960, Lemma 2.2.1:
  exactness of the partial minimal resolution `C₂ → C₁ → C₀` at internal degree `2^k + 1`)
  applied at `m = k - 1` expands `w` through the standard cycles `D.Z p` with `p.snd ≤ k - 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamDiff

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsAlgSpan
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

/-! ### Characteristic-2 and degree bookkeeping -/

private lemma steenrod_add_self (x : SteenrodAlgebra) : x + x = 0 := by
  have h : x + x = ((1 : ZMod 2) + (1 : ZMod 2)) • x := by
    rw [add_smul, one_smul]
  rw [h, show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]

private lemma steenrod_eq_of_add_eq_zero {x y : SteenrodAlgebra} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  simpa [add_assoc, steenrod_add_self] using h1

/-- In characteristic `2`, `x + y = s` implies `x = y + s`. -/
private lemma eq_add_of_add_eq {x y s : SteenrodAlgebra} (h : x + y = s) : x = y + s := by
  calc x = x + (y + y) := by rw [steenrod_add_self y, add_zero]
    _ = x + y + y := by rw [add_assoc]
    _ = s + y := by rw [h]
    _ = y + s := add_comm _ _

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

/-! ### The descending-induction decomposition (Adams 1960, Lemma 2.2.1) -/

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
    set J : ℕ := J' + 1 with hJdef
    have hJ1 : 1 ≤ J := by omega
    set d : ℕ := N - 2 ^ J with hddef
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

/-! ### Main theorem -/

/-- Adams 1960, §4.2 (pp. 87–89) and Lemma 2.2.1 (exactness of the minimal resolution):
for every `k ≥ 3` there is a syzygy datum `D` of standard cycles such that the difference of
any two standard cycles `z₁, z₂ : StdCycle S α k` of internal degree `2^k + 1`, cutoff `k` and
top coefficient `Sq¹` is a linear combination of the lower standard cycles `D.Z p`
(`p.1.2.val < k`) with coefficients in `A_{2^k + 1 - pairDeg p}`. -/
theorem stdCycleDiffDecompStatement (S : SteenrodSquareOperations)
    (α : SteenrodAction S) :
    StdCycleDiffDecompStatement S α := by
  intro k hk
  classical
  -- A syzygy datum of standard cycles, from the Milnor pairing and `algSyzygy`.
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  obtain ⟨D, hstd, -⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg.algSyzygy S α P hP k hk
  refine ⟨D, hstd, ?_⟩
  intro z₁ z₂
  -- Both cycles are homogeneous of internal degree `2^k + 1`, minimal, cut off at `k`.
  have hz₁deg : FreeHomogDeg z₁.z (2 ^ k + 1) := by rw [← z₁.hNk]; exact z₁.hN
  have hz₂deg : FreeHomogDeg z₂.z (2 ^ k + 1) := by rw [← z₂.hNk]; exact z₂.hN
  have hz₁cut : ∀ r : ℕ, k < r → z₁.z r = 0 := fun r hr =>
    z₁.hcut r (by rw [z₁.hJk]; exact hr)
  have hz₂cut : ∀ r : ℕ, k < r → z₂.z r = 0 := fun r hr =>
    z₂.hcut r (by rw [z₂.hJk]; exact hr)
  -- The difference `w = z₂.z + z₁.z`.
  have hwd1 : d1Free (z₂.z + z₁.z) = 0 := by
    rw [map_add, z₂.hz.1, z₁.hz.1, add_zero]
  have hwdeg : FreeHomogDeg (z₂.z + z₁.z) (2 ^ k + 1) :=
    freeHomogDeg_add hz₂deg hz₁deg
  have hwcut : ∀ r : ℕ, k - 1 < r → (z₂.z + z₁.z) r = 0 := by
    intro r hr
    by_cases hrk : r = k
    · subst hrk
      simp only [Finsupp.add_apply, z₁.hstd, z₂.hstd]
      exact steenrod_add_self _
    · have hgt : k < r := by omega
      simp only [Finsupp.add_apply, hz₁cut r hgt, hz₂cut r hgt, zero_add]
  have h2N : 2 ^ (k - 1) ≤ 2 ^ k + 1 := by
    have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Descending-induction decomposition at `m = k - 1`.
  obtain ⟨coeff, hcoeff_cut, hcoeff_deg, hcoeff_sum⟩ :=
    decompose_cycle HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTop.spanLemma
      D.Z D.hz D.hN hstd D.hcut (k - 1) (by omega) h2N (z₂.z + z₁.z) hwd1 hwdeg hwcut
  -- Restrict the coefficients to the lower pairs `p.1.2.val < k`.
  refine ⟨fun q => coeff q.val, fun q => hcoeff_deg q.val, ?_⟩
  intro r
  have h1 : z₂.z r + z₁.z r = ∑ p : PairIdx k, coeff p * D.Z p r := by
    have h := hcoeff_sum r
    simpa only [Finsupp.add_apply] using h
  have h2 : (∑ q : {p : PairIdx k // p.1.2.val < k}, coeff q.val * D.Z q.val r)
      = ∑ p : PairIdx k, coeff p * D.Z p r := by
    rw [← Finset.sum_subtype
      (s := (Finset.univ : Finset (PairIdx k)).filter (fun p => p.1.2.val < k))
      (p := fun p : PairIdx k => p.1.2.val < k)
      (f := fun p => coeff p * D.Z p r)
      (by intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p _ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    rw [hcoeff_cut p (by omega), zero_mul]
  exact eq_add_of_add_eq (h2 ▸ h1)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamDiff
