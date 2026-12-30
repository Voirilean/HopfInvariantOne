import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.CrossNonzero
import HopfInvariantOne.Specs.ProjectiveSpaces

/-!
# Linear Independence of Cross Products in Distinct Positive Bidegrees

Generalizes `cross_sum_ne_zero` to arbitrary finite sums of cross products in distinct positive
bidegrees `(n - q, q)` (`1 ≤ q < n`), and derives injectivity of the trivariate polynomial
evaluation map `eval3` into `H^n((ℝP^∞ × ℝP^∞) × ℝP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1

/-- Cross product `fst^* u ⌣ snd^* v` cast into `H^n(X × Y; ℤ₂)` (0 if `q > n`). -/
noncomputable def crossTerm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n q : ℕ) (u : SingCohomology X (n - q)) (v : SingCohomology Y q) :
    SingCohomology (X × Y) n :=
  if h : q ≤ n then
    cohomologyCast (by omega : (n - q) + q = n)
      (cupProduct (n - q) q
        (cohomologyMap ContinuousMap.fst (n - q) u)
        (cohomologyMap ContinuousMap.snd q v))
  else 0

lemma crossTerm_zero_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n q : ℕ) (v : SingCohomology Y q) :
    crossTerm n q (0 : SingCohomology X (n - q)) v = 0 := by
  unfold crossTerm
  split_ifs with h
  · rw [map_zero, cupProduct_zero_left, map_zero]
  · rfl

private lemma coboundary_cochainCast {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h : m = n) (φ : SingCochain X m) (hφ : coboundary X m φ = 0) :
    coboundary X n (cochainCast h φ) = 0 := by
  subst h; exact hφ

private lemma exists_normalized_rep_pos {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    (u : SingCohomology X m) :
    ∃ φ : NormSimpCochain (singSimpSet X) m,
      ∃ hφ : coboundary X m φ.1 = 0,
        toCohomologyClass m ⟨φ.1, hφ⟩ = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact exists_normalized_rep k u

private structure NormPairRep {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (u : SingCohomology X p) (v : SingCohomology Y q) where
  φ : NormSimpCochain (singSimpSet X) p
  hφ : coboundary X p φ.1 = 0
  ψ : NormSimpCochain (singSimpSet Y) q
  hψ : coboundary Y q ψ.1 = 0
  hu : toCohomologyClass p ⟨φ.1, hφ⟩ = u
  hv : toCohomologyClass q ⟨ψ.1, hψ⟩ = v

private lemma nonempty_normPairRep {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u : SingCohomology X p) (v : SingCohomology Y q) :
    Nonempty (NormPairRep p q u v) := by
  obtain ⟨φ, hφ, hu⟩ := exists_normalized_rep_pos hp u
  obtain ⟨ψ, hψ, hv⟩ := exists_normalized_rep_pos hq v
  exact ⟨⟨φ, hφ, ψ, hψ, hu, hv⟩⟩

private lemma cross_class_eq_pos {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary Y q)) :
    cupProduct p q
        (cohomologyMap ContinuousMap.fst p (toCohomologyClass p φ))
        (cohomologyMap ContinuousMap.snd q (toCohomologyClass q ψ)) =
      toCohomologyClass (p + q)
        ⟨cupCochain p q
          (cochainPullback ContinuousMap.fst p φ.1)
          (cochainPullback ContinuousMap.snd q ψ.1), by
          change coboundary (X × Y) (p + q) _ = 0
          rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback,
            φ.2, ψ.2, map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply,
            LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩ := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rfl

private lemma cohomologyCast_toCohomologyClass' {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h : m = n) (φ : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m φ) =
      toCohomologyClass n ⟨cochainCast h φ.1, coboundary_cochainCast h φ.1 φ.2⟩ := by
  subst h; rfl

private lemma exists_coboundary_of_eq_zero {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : LinearMap.ker (coboundary X (n + 1)))
    (h : toCohomologyClass (n + 1) φ = 0) :
    ∃ η : SingCochain X n, coboundary X n η = φ.1 := by
  change Submodule.Quotient.mk φ = 0 at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  rcases h with ⟨η, hη⟩
  exact ⟨η, congrArg Subtype.val hη⟩

private lemma evalChain_sum_left {X : Type} [TopologicalSpace X] {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SingCochain X n) (c : SingChain X n) :
    evalChain (∑ i ∈ s, f i) c = ∑ i ∈ s, evalChain (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simp [evalChain]
  | insert ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalChain_add_left, ih]

private lemma toCohomologyClass_cochainCast_ne_zero {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h : m = n) (φ : SingCochain X m) (hφ : coboundary X m φ = 0)
    (hne : toCohomologyClass m ⟨φ, hφ⟩ ≠ 0) :
    toCohomologyClass n ⟨cochainCast h φ, coboundary_cochainCast h φ hφ⟩ ≠ 0 := by
  subst h; exact hne

private def normSimpCochain_cast {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : NormSimpCochain (singSimpSet X) m) : NormSimpCochain (singSimpSet X) n :=
  ⟨cochainCast h φ.1, by subst h; exact φ.2⟩

private lemma evalChain_cup_cast_eq_gen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n p₀ r₀ : ℕ} (hp : p = p₀ + 1) (hq : q = r₀ + 1)
    (hn_eq : (p₀ + 1) + (r₀ + 1) = n) (hsum : p + q = n)
    (φ : NormSimpCochain (singSimpSet X) p)
    (ψ : NormSimpCochain (singSimpSet Y) q)
    (c : SingChain X (p₀ + 1)) (d : SingChain Y (r₀ + 1)) :
    evalChain (cochainCast hn_eq.symm (cochainCast hsum
        (cupCochain p q
          (cochainPullback ContinuousMap.fst p φ.1)
          (cochainPullback ContinuousMap.snd q ψ.1))))
        (ezShuffle (p₀ + 1) (r₀ + 1) c d) =
      evalChain (cochainCast hp φ.1) c * evalChain (cochainCast hq ψ.1) d := by
  subst hp; subst hq; subst hn_eq
  exact evalChain_cup_ezShuffle_eq φ ψ c d

private lemma evalChain_cup_cast_zero_of_lt_gen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n p₀ r₀ p₁ r₁ : ℕ} (hp : p = p₁ + 1) (hq : q = r₁ + 1)
    (hlt : r₀ + 1 < r₁ + 1) (hn_eq : (p₀ + 1) + (r₀ + 1) = n) (hsum : p + q = n)
    (φ : NormSimpCochain (singSimpSet X) p)
    (ψ : NormSimpCochain (singSimpSet Y) q)
    (c : SingChain X (p₀ + 1)) (d : SingChain Y (r₀ + 1)) :
    evalChain (cochainCast hn_eq.symm (cochainCast hsum
        (cupCochain p q
          (cochainPullback ContinuousMap.fst p φ.1)
          (cochainPullback ContinuousMap.snd q ψ.1))))
        (ezShuffle (p₀ + 1) (r₀ + 1) c d) = 0 := by
  subst hp; subst hq; subst hn_eq
  exact evalChain_cup_ezShuffle_zero_of_lt hsum hlt φ.1 ψ c d

private noncomputable def pairCocycle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n q : ℕ} (hq : q ≤ n) {u : SingCohomology X (n - q)} {v : SingCohomology Y q}
    (R : NormPairRep (n - q) q u v) : LinearMap.ker (coboundary (X × Y) n) :=
  ⟨cochainCast (by omega : (n - q) + q = n)
    (cupCochain (n - q) q
      (cochainPullback ContinuousMap.fst (n - q) R.φ.1)
      (cochainPullback ContinuousMap.snd q R.ψ.1)),
    coboundary_cochainCast (by omega : (n - q) + q = n) _ (by
      rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback,
        R.hφ, R.hψ, map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply,
        LinearEquiv.map_zero, LinearMap.map_zero, add_zero])⟩

private lemma toCohomologyClass_pairCocycle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q < n) {u : SingCohomology X (n - q)} {v : SingCohomology Y q}
    (R : NormPairRep (n - q) q u v) :
    toCohomologyClass n (pairCocycle (by omega : q ≤ n) R) = crossTerm n q u v := by
  rcases R with ⟨φ, hφ, ψ, hψ, rfl, rfl⟩
  unfold pairCocycle crossTerm
  rw [dif_pos (by omega : q ≤ n),
    cross_class_eq_pos (by omega : 1 ≤ n - q) hq1,
    cohomologyCast_toCohomologyClass']

private lemma cochainCast_sum_val {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    {ι : Type*} (s : Finset ι) (f : ι → LinearMap.ker (coboundary X m)) :
    cochainCast h (∑ i ∈ s, f i).1 = ∑ i ∈ s, cochainCast h (f i).1 := by
  subst h
  simp only [cochainCast, Submodule.coe_sum]
  rfl

/-- If a finite sum of cross products in distinct positive bidegrees `(n - q, q)` (`1 ≤ q < n`)
vanishes and every right factor `v q` is nonzero, then every left factor `u q` is zero. -/
theorem crossTerm_sum_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, 1 ≤ q ∧ q < n)
    (u : ∀ q : ℕ, SingCohomology X (n - q))
    (v : ∀ q : ℕ, SingCohomology Y q) (hv : ∀ q ∈ s, v q ≠ 0)
    (hsum : ∑ q ∈ s, crossTerm n q (u q) (v q) = 0) :
    ∀ q ∈ s, u q = 0 := by
  classical
  by_contra hne
  push_neg at hne
  let t : Finset ℕ := s.filter (fun q => u q ≠ 0)
  have ht_ne : t.Nonempty := by
    rcases hne with ⟨q, hqs, hqu⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hqs, hqu⟩⟩
  have hsum_t : ∑ q ∈ t, crossTerm n q (u q) (v q) = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro q hqs hqt
    have hqu : u q = 0 := by
      by_contra h
      exact hqt (Finset.mem_filter.mpr ⟨hqs, h⟩)
    rw [hqu, crossTerm_zero_left]
  let q₀ : ℕ := t.min' ht_ne
  have hq₀_t : q₀ ∈ t := Finset.min'_mem t ht_ne
  have hq₀_s : q₀ ∈ s := (Finset.mem_filter.mp hq₀_t).1
  have hq₀_u : u q₀ ≠ 0 := (Finset.mem_filter.mp hq₀_t).2
  have hq₀_v : v q₀ ≠ 0 := hv q₀ hq₀_s
  have hq₀_bd : 1 ≤ q₀ ∧ q₀ < n := hs q₀ hq₀_s
  have hq₀_min : ∀ q ∈ t, q₀ ≤ q := fun q hq => Finset.min'_le t q hq
  -- Choose normalized cocycle representatives for every `q ∈ t`.
  let rep : ∀ q : ℕ, q ∈ t → NormPairRep (n - q) q (u q) (v q) := fun q hqt =>
    let hbd := hs q (Finset.mem_filter.mp hqt).1
    Classical.choice (nonempty_normPairRep (by omega : 1 ≤ n - q) hbd.1 (u q) (v q))
  let coc : ∀ q : ℕ, LinearMap.ker (coboundary (X × Y) n) := fun q =>
    if hqt : q ∈ t then
      let hbd := hs q (Finset.mem_filter.mp hqt).1
      pairCocycle (by omega : q ≤ n) (rep q hqt)
    else 0
  have hcoc_cls : ∀ q ∈ t, toCohomologyClass n (coc q) = crossTerm n q (u q) (v q) := by
    intro q hqt
    have hbd := hs q (Finset.mem_filter.mp hqt).1
    simp only [coc, dif_pos hqt]
    exact toCohomologyClass_pairCocycle hbd.1 hbd.2 (rep q hqt)
  have hsum_cls : toCohomologyClass n (∑ q ∈ t, coc q) = 0 := by
    rw [map_sum]
    calc
      ∑ q ∈ t, toCohomologyClass n (coc q) = ∑ q ∈ t, crossTerm n q (u q) (v q) :=
        Finset.sum_congr rfl hcoc_cls
      _ = 0 := hsum_t
  -- Extract detecting cycles for `q₀` (`p₀ + 1 = n - q₀`, `r₀ + 1 = q₀`).
  let p₀ : ℕ := n - q₀ - 1
  let r₀ : ℕ := q₀ - 1
  have hp₀ : n - q₀ = p₀ + 1 := by omega
  have hr₀ : q₀ = r₀ + 1 := by omega
  have hn_eq : (p₀ + 1) + (r₀ + 1) = n := by omega
  let R₀ := rep q₀ hq₀_t
  have hφ₀_ne : toCohomologyClass (p₀ + 1)
      ⟨cochainCast hp₀ R₀.φ.1, coboundary_cochainCast hp₀ R₀.φ.1 R₀.hφ⟩ ≠ 0 :=
    toCohomologyClass_cochainCast_ne_zero hp₀ R₀.φ.1 R₀.hφ (by rw [R₀.hu]; exact hq₀_u)
  have hψ₀_ne : toCohomologyClass (r₀ + 1)
      ⟨cochainCast hr₀ R₀.ψ.1, coboundary_cochainCast hr₀ R₀.ψ.1 R₀.hψ⟩ ≠ 0 :=
    toCohomologyClass_cochainCast_ne_zero hr₀ R₀.ψ.1 R₀.hψ (by rw [R₀.hv]; exact hq₀_v)
  obtain ⟨c, hc_cyc, hc_eval⟩ := exists_detecting_cycle p₀ _ hφ₀_ne
  obtain ⟨d, hd_cyc, hd_eval⟩ := exists_detecting_cycle r₀ _ hψ₀_ne
  -- Pair the coboundary sum with `ezShuffle (p₀ + 1) (r₀ + 1) c d`.
  have hsum_cast : toCohomologyClass ((p₀ + 1) + (r₀ + 1))
      ⟨cochainCast hn_eq.symm (∑ q ∈ t, coc q).1,
        coboundary_cochainCast hn_eq.symm _ (∑ q ∈ t, coc q).2⟩ = 0 := by
    have h := cohomologyCast_toCohomologyClass' hn_eq.symm (∑ q ∈ t, coc q)
    rw [← h, hsum_cls, map_zero]
  obtain ⟨η, hcoch⟩ := exists_coboundary_of_eq_zero ((p₀ + 1) + r₀) _ hsum_cast
  have hz_cyc : boundary (X × Y) ((p₀ + 1) + r₀) (ezShuffle (p₀ + 1) (r₀ + 1) c d) = 0 :=
    boundary_ezShuffle_eq_zero hc_cyc hd_cyc
  have hlhs : evalChain (coboundary (X × Y) ((p₀ + 1) + r₀) η)
      (ezShuffle (p₀ + 1) (r₀ + 1) c d) = 0 := by
    rw [evalChain_coboundary, hz_cyc, map_zero]
  have hcoch_sum : cochainCast hn_eq.symm (∑ q ∈ t, coc q).1 =
      ∑ q ∈ t, cochainCast hn_eq.symm (coc q).1 :=
    cochainCast_sum_val hn_eq.symm t coc
  rw [hcoch] at hlhs
  change evalChain (cochainCast hn_eq.symm (∑ q ∈ t, coc q).1)
    (ezShuffle (p₀ + 1) (r₀ + 1) c d) = 0 at hlhs
  rw [hcoch_sum, evalChain_sum_left] at hlhs
  -- Evaluate each summand `q ∈ t`: `q = q₀` gives 1, `q > q₀` gives 0.
  have hterm_eq : ∀ q ∈ t,
      evalChain (cochainCast hn_eq.symm (coc q).1) (ezShuffle (p₀ + 1) (r₀ + 1) c d) =
        if q = q₀ then 1 else 0 := by
    intro q hqt
    have hbd := hs q (Finset.mem_filter.mp hqt).1
    by_cases hqq : q = q₀
    · subst hqq
      rw [if_pos rfl]
      simp only [coc, dif_pos hq₀_t, pairCocycle]
      rw [evalChain_cup_cast_eq_gen hp₀ hr₀ hn_eq (by omega) R₀.φ R₀.ψ c d,
        hc_eval, hd_eval, mul_one]
    · rw [if_neg hqq]
      have hlt : q₀ < q := lt_of_le_of_ne (hq₀_min q hqt) (Ne.symm hqq)
      simp only [coc, dif_pos hqt, pairCocycle]
      exact evalChain_cup_cast_zero_of_lt_gen
        (p₁ := n - q - 1) (r₁ := q - 1)
        (by omega) (by omega) (by omega) hn_eq (by omega)
        (rep q hqt).φ (rep q hqt).ψ c d
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq' t q₀, if_pos hq₀_t] at hlhs
  exact one_ne_zero hlhs

/-- Trivariate polynomial evaluation into `H^n((ℝP^∞ × ℝP^∞) × ℝP^∞; ℤ₂)` over strictly positive
exponents `(a, b, c)` with `a + b + c = n`. -/
noncomputable def eval3 (RP : RealProjectiveSpaceData) (n : ℕ) (P : ℕ → ℕ → ZMod 2) :
    SingCohomology ((RP.space × RP.space) × RP.space) n :=
  ∑ c ∈ Finset.Ico 1 n,
    crossTerm n c
      (∑ b ∈ Finset.Ico 1 (n - c),
        crossTerm (n - c) b
          (P (n - c - b) b • cupPowOdd RP.x (n - c - b))
          (cupPowOdd RP.x b))
      (cupPowOdd RP.x c)

/-- Injectivity of `eval3` on strictly positive exponents `(a, b, c)` (`1 ≤ a`, `1 ≤ b`, `a + b < n`). -/
theorem eval3_eq_zero {S : SteenrodSquareOperations} {RP : RealProjectiveSpaceData}
    (hRP : RealProjectiveSpaceAxioms S RP) (n : ℕ) (P : ℕ → ℕ → ZMod 2)
    (hzero : eval3 RP n P = 0) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b < n → P a b = 0 := by
  have houter := crossTerm_sum_eq_zero n (Finset.Ico 1 n)
    (fun c hc => Finset.mem_Ico.mp hc)
    (fun c => ∑ b ∈ Finset.Ico 1 (n - c),
      crossTerm (n - c) b
        (P (n - c - b) b • cupPowOdd RP.x (n - c - b))
        (cupPowOdd RP.x b))
    (fun c => cupPowOdd RP.x c)
    (fun c _ => hRP.pow_ne_zero c)
    hzero
  intro a b ha hb hab
  let c : ℕ := n - a - b
  have hc_mem : c ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hinner := crossTerm_sum_eq_zero (n - c) (Finset.Ico 1 (n - c))
    (fun b' hb' => Finset.mem_Ico.mp hb')
    (fun b' => P (n - c - b') b' • cupPowOdd RP.x (n - c - b'))
    (fun b' => cupPowOdd RP.x b')
    (fun b' _ => hRP.pow_ne_zero b')
    (houter c hc_mem)
  have hb_mem : b ∈ Finset.Ico 1 (n - c) := Finset.mem_Ico.mpr ⟨hb, by omega⟩
  have hsmul := hinner b hb_mem
  dsimp only at hsmul
  have hsub : n - c - b = a := by omega
  rcases smul_eq_zero.mp hsmul with hP | hx
  · rw [← hsub]; exact hP
  · exact absurd hx (hRP.pow_ne_zero (n - c - b))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj
