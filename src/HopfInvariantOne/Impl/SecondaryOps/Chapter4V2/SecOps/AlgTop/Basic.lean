import HopfInvariantOne.Specs.SecOpsAlgSpanPart2
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTopPart2.Basic
import HopfInvariantOne.Specs.SecOpsAlgSpan
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan

/-!
# `Sq¹`-annihilation half of the top-coefficient spanning lemma (`M10L_SECOPS_ALG_SPAN`)

We prove
`∀ d b, b ∈ A_d → b * Sq¹ = 0 → ∃ a ∈ A_{d-1}, b = a * Sq¹`
by expanding `b` in the Serre–Cartan admissible basis `Sq^I`: right multiplication
by `Sq¹` sends an admissible monomial `Sq^I` with last exponent `≥ 2` to the admissible
monomial `Sq^{I ++ [1]}`, and kills it when `I` already ends in `1` (since `Sq¹ Sq¹ = 0`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTop

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan

private abbrev Sq (k : ℕ) : SteenrodAlgebra := HopfInvariantOne.Specs.SteenrodAlgebra.sq k

private noncomputable def admVec (n : ℕ) : AdmissibleSeq n → steenrodDegreePiece n :=
  fun I => ⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩

private lemma admVec_li (n : ℕ) : LinearIndependent (ZMod 2) (admVec n) :=
  HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_linearIndependent n

private lemma admVec_span_top (n : ℕ) :
    Submodule.span (ZMod 2) (Set.range (admVec n)) = ⊤ :=
  HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_span n

private lemma exists_coeffs {n : ℕ} {b : SteenrodAlgebra} (hb : b ∈ steenrodDegreePiece n) :
    ∃ c : AdmissibleSeq n →₀ ZMod 2, b = c.sum (fun I r => r • sqMonomial I.1) := by
  let hli := admVec_li n
  have hb' : (⟨b, hb⟩ : steenrodDegreePiece n) ∈
      Submodule.span (ZMod 2) (Set.range (admVec n)) := by
    rw [admVec_span_top]
    exact Submodule.mem_top
  let x : Submodule.span (ZMod 2) (Set.range (admVec n)) := ⟨⟨b, hb⟩, hb'⟩
  refine ⟨hli.repr x, ?_⟩
  have h := hli.linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  have hv := congrArg (fun y : steenrodDegreePiece n => (y : SteenrodAlgebra)) h
  have h2 : (hli.repr x).sum (fun I r => r • sqMonomial I.1) = b := by
    simpa [admVec, Finsupp.sum, x] using hv
  exact h2.symm

private def EndsOne (I : List ℕ) : Prop := ∃ I' : List ℕ, I = I' ++ [1]

private lemma isAdmissible_pos : ∀ {I : List ℕ}, IsAdmissible I → ∀ x ∈ I, 0 < x
  | [], _, x, hx => by simp at hx
  | [a], hI, x, hx => by
      simp only [IsAdmissible] at hI
      simp only [List.mem_singleton] at hx
      subst hx
      exact hI
  | a :: b :: t, hI, x, hx => by
      simp only [IsAdmissible] at hI
      have hb : 0 < b := isAdmissible_pos hI.2 b (by simp)
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact isAdmissible_pos hI.2 x hx'

private lemma isAdmissible_append_one_of_not_endsOne :
    ∀ {I : List ℕ}, IsAdmissible I → ¬ EndsOne I → IsAdmissible (I ++ [1])
  | [], _, _ => by norm_num [IsAdmissible]
  | [a], hI, hne => by
      simp only [IsAdmissible] at hI
      have ha1 : a ≠ 1 := by
        intro h
        exact hne ⟨[], by simp [h]⟩
      change 2 * 1 ≤ a ∧ IsAdmissible [1]
      refine ⟨by omega, by norm_num [IsAdmissible]⟩
  | a :: b :: t, hI, hne => by
      simp only [IsAdmissible] at hI
      have hne' : ¬ EndsOne (b :: t) := by
        intro h
        obtain ⟨I', hI'⟩ := h
        exact hne ⟨a :: I', by simp [hI']⟩
      have ih := isAdmissible_append_one_of_not_endsOne hI.2 hne'
      change IsAdmissible (a :: b :: (t ++ [1]))
      exact ⟨hI.1, ih⟩

private lemma isAdmissible_of_append_one :
    ∀ {I : List ℕ}, IsAdmissible (I ++ [1]) → IsAdmissible I
  | [], _ => trivial
  | [a], h => by
      change 2 * 1 ≤ a ∧ IsAdmissible [1] at h
      show 0 < a
      omega
  | a :: b :: t, h => by
      change 2 * b ≤ a ∧ IsAdmissible ((b :: t) ++ [1]) at h
      exact ⟨h.1, isAdmissible_of_append_one h.2⟩

private lemma sqMonomial_append_one (I : List ℕ) :
    sqMonomial (I ++ [1]) = sqMonomial I * Sq 1 := by
  rw [sqMonomial_append, sqMonomial_singleton]

private lemma sqMonomial_append_one_eq_zero_of_endsOne {I : List ℕ} (h : EndsOne I) :
    sqMonomial (I ++ [1]) = 0 := by
  obtain ⟨I', rfl⟩ := h
  have h2 : sqMonomial (I' ++ [1] ++ [1]) = sqMonomial I' * (Sq 1 * Sq 1) := by
    simp only [List.append_assoc, sqMonomial_append, sqMonomial_singleton, mul_assoc]
  have hsq : Sq 1 * Sq 1 = 0 := HopfInvariantOne.Specs.SteenrodAlgebra.sq_one_mul_sq_one
  rw [h2, hsq, mul_zero]

private lemma exists_admissible_prefix {I : List ℕ} (hI : IsAdmissible I) (h : EndsOne I) :
    ∃ I' : List ℕ, IsAdmissible I' ∧ I = I' ++ [1] := by
  obtain ⟨I', rfl⟩ := h
  exact ⟨I', isAdmissible_of_append_one hI, rfl⟩

private lemma append_one_injective :
    ∀ {I J : List ℕ}, I ++ [1] = J ++ [1] → I = J := by
  intro I J h
  exact List.append_cancel_right h

private theorem sq1_annihilation_aux :
    ∀ (d : ℕ) (b : SteenrodAlgebra), b ∈ steenrodDegreePiece d →
      b * Sq 1 = 0 → ∃ a ∈ steenrodDegreePiece (d - 1), b = a * Sq 1 := by
  intro d b hb hb1
  classical
  obtain ⟨c, hc⟩ := exists_coeffs hb
  set S : Finset (AdmissibleSeq d) := c.support
  have hc_sum : b = ∑ I ∈ S, c I • sqMonomial I.1 := by
    rw [hc]
    simp [Finsupp.sum, S]
  -- expression of `b * Sq¹`
  have hmul : b * Sq 1 = ∑ I ∈ S, c I • sqMonomial (I.1 ++ [1]) := by
    rw [hc_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [smul_mul_assoc, sqMonomial_append_one]
  set T : Finset (AdmissibleSeq d) := S.filter (fun I => ¬ EndsOne I.1)
  set T1 : Finset (AdmissibleSeq d) := S.filter (fun I => EndsOne I.1)
  have hsum_split : b * Sq 1 = ∑ I ∈ T, c I • sqMonomial (I.1 ++ [1]) := by
    have hzero : ∑ I ∈ S.filter (fun I => EndsOne I.1),
        c I • sqMonomial (I.1 ++ [1]) = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [Finset.mem_filter] at hI
      rw [sqMonomial_append_one_eq_zero_of_endsOne hI.2, smul_zero]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := S)
      (p := fun I => EndsOne I.1) (f := fun I => c I • sqMonomial (I.1 ++ [1]))
    rw [hzero, zero_add] at hsplit
    rw [hmul, ← hsplit]

  -- map `I ↦ I ++ [1]` on `T` and the associated Finsupp
  let φ : {I : AdmissibleSeq d // ¬ EndsOne I.1} → AdmissibleSeq (d + 1) := fun I =>
    ⟨I.1.1 ++ [1], isAdmissible_append_one_of_not_endsOne I.1.2.1 I.2,
      by simp [I.1.2.2]⟩
  have hφ_inj : Function.Injective φ := by
    intro I J h
    apply Subtype.ext
    apply Subtype.ext
    have h' : I.1.1 ++ [1] = J.1.1 ++ [1] := congrArg Subtype.val h
    exact append_one_injective h'
  let l : AdmissibleSeq (d + 1) →₀ ZMod 2 :=
    ∑ I ∈ T, if h : ¬ EndsOne I.1 then Finsupp.single (φ ⟨I, h⟩) (c I) else 0
  have l_coeff : ∀ (I : AdmissibleSeq d) (hI : I ∈ T) (h : ¬ EndsOne I.1),
      l (φ ⟨I, h⟩) = c I := by
    intro I hI h
    simp only [l, Finsupp.finset_sum_apply]
    have hterm : ∀ J ∈ T,
        (if hJ : ¬ EndsOne J.1 then Finsupp.single (φ ⟨J, hJ⟩) (c J) else 0)
          (φ ⟨I, h⟩) = if J = I then c J else 0 := by
      intro J hJmem
      have hJ : ¬ EndsOne J.1 := (Finset.mem_filter.mp hJmem).2
      rw [dif_pos hJ, Finsupp.single_apply]
      by_cases hJI : J = I
      · subst hJI
        simp
      · have hne : φ ⟨J, hJ⟩ ≠ φ ⟨I, h⟩ := fun hh => hJI (congrArg Subtype.val (hφ_inj hh))
        simp [hne, hJI]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hI]
  have hlc_zero : (Finsupp.linearCombination (ZMod 2) (admVec (d + 1))) l = 0 := by
    apply Subtype.ext
    have hmap : (Finsupp.linearCombination (ZMod 2) (admVec (d + 1))) l
        = ∑ I ∈ T, if h : ¬ EndsOne I.1 then
            c I • admVec (d + 1) (φ ⟨I, h⟩) else 0 := by
      simp only [l, map_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      by_cases h : ¬ EndsOne I.1
      · simp [h, Finsupp.linearCombination_single]
      · simp [h]
    have hval : ((∑ I ∈ T, if h : ¬ EndsOne I.1 then
        c I • admVec (d + 1) (φ ⟨I, h⟩) else 0 : steenrodDegreePiece (d + 1)) :
          SteenrodAlgebra) = ∑ I ∈ T, c I • sqMonomial (I.1 ++ [1]) := by
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hI' : ¬ EndsOne I.1 := (Finset.mem_filter.mp hI).2
      rw [dif_pos hI']
      rfl
    rw [hmap, hval, ← hsum_split]
    exact hb1
  have hl_zero : l = 0 :=
    (linearIndependent_iff.mp (admVec_li (d + 1))) l hlc_zero
  have hc_zero_T : ∀ I (hI : I ∈ T), c I = 0 := by
    intro I hI
    have hne : ¬ EndsOne I.1 := (Finset.mem_filter.mp hI).2
    have h := l_coeff I hI hne
    rw [hl_zero] at h
    simpa using h.symm
  -- build the coefficient `a` from the admissible prefix of the ending-in-1 terms
  let pref : AdmissibleSeq d → List ℕ := fun I =>
    if h : EndsOne I.1 then Classical.choose (exists_admissible_prefix I.2.1 h) else []
  have pref_spec : ∀ I (h : EndsOne I.1), IsAdmissible (pref I) ∧ I.1 = pref I ++ [1] := by
    intro I h
    simp only [pref, dif_pos h]
    exact Classical.choose_spec (exists_admissible_prefix I.2.1 h)
  let a : SteenrodAlgebra := ∑ I ∈ T1, c I • sqMonomial (pref I)
  have ha_mem : a ∈ steenrodDegreePiece (d - 1) := by
    refine Submodule.sum_mem _ fun I hI => ?_
    have hEnds : EndsOne I.1 := (Finset.mem_filter.mp hI).2
    have hspec := pref_spec I hEnds
    have hsum_pref : (pref I).sum = d - 1 := by
      have h := congrArg List.sum hspec.2
      simp only [List.sum_append, List.sum_singleton] at h
      have hI_eq : I.1.sum = d := I.2.2
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨pref I, hsum_pref, rfl⟩)
  refine ⟨a, ha_mem, ?_⟩
  have hb_eq_T1 : b = ∑ I ∈ T1, c I • sqMonomial I.1 := by
    rw [hc_sum]
    have hTzero : ∑ I ∈ T, c I • sqMonomial I.1 = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [hc_zero_T I hI, zero_smul]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := S)
      (p := fun I => EndsOne I.1) (f := fun I => c I • sqMonomial I.1)
    rw [hTzero, add_zero] at hsplit
    rw [← hsplit]
  have ha_mul : a * Sq 1 = ∑ I ∈ T1, c I • sqMonomial I.1 := by
    simp only [a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [smul_mul_assoc]
    congr 1
    have hEnds : EndsOne I.1 := (Finset.mem_filter.mp hI).2
    have hspec := pref_spec I hEnds
    rw [← sqMonomial_append_one, ← hspec.2]
  rw [hb_eq_T1, ha_mul]


/-! ### Assembly of the top-coefficient spanning lemma from the two clauses -/

theorem spanLemma : HopfInvariantOne.Specs.SecOpsAlgSpan.TopCoefficientSpanning := by
  constructor
  · exact sq1_annihilation_aux
  · intro J d hJ b hb hmem
    have h2 : HopfInvariantOne.Specs.SecOpsAlgSpan.TopCoefficientSpanningPart2 :=
      HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTopPart2.spanPart2Lemma
    exact h2 J d hJ b hb hmem

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTop
