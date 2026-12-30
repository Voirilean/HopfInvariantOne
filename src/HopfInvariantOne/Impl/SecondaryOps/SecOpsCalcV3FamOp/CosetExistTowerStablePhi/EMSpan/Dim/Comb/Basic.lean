import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount

private lemma cartanGenCount_eq_zero_of_lt :
    ∀ n d, 1 ≤ n → d < n → cartanGenCount n d = 0
  | 0, _, hn, _ => by omega
  | 1, d, _, hd => by
    simp [cartanGenCount]
    omega
  | n + 2, d, _, hd => by
    simp only [cartanGenCount, cartanStep]
    split_ifs with hlt
    · rfl
    · apply Finset.sum_eq_zero
      intro r _
      split_ifs with hdvd
      · apply cartanGenCount_eq_zero_of_lt (n + 1) ((d - 1) / 2 ^ r) (by omega)
        have hdiv : (d - 1) / 2 ^ r ≤ d - 1 := Nat.div_le_self _ _
        omega
      · rfl

private noncomputable def thresholdMonomialEquivFin (q : ℕ) :
    CartanMonomial (q + 1) (2 * q + 1) ≃ Fin (cartanGenCount (q + 1) (2 * q + 1)) := by
  let toMon : Fin (cartanGenCount (q + 1) (2 * q + 1)) → CartanMonomial (q + 1) (2 * q + 1) :=
    fun i => ⟨Finsupp.single ⟨2 * q + 1, i⟩ 1, by simp⟩
  refine (Equiv.ofBijective toMon ⟨?_, ?_⟩).symm
  · intro i j hij
    have h1 : Finsupp.single (⟨2 * q + 1, i⟩ : Σ d, Fin (cartanGenCount (q + 1) d)) 1 =
        Finsupp.single ⟨2 * q + 1, j⟩ 1 := congrArg Subtype.val hij
    have h2 : (⟨2 * q + 1, i⟩ : Σ d, Fin (cartanGenCount (q + 1) d)) = ⟨2 * q + 1, j⟩ :=
      Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h1
    exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  · rintro ⟨m, hm⟩
    have hge : ∀ x ∈ m.support, q + 1 ≤ x.1 := by
      intro x _
      by_contra hlt
      push_neg at hlt
      have h0 : cartanGenCount (q + 1) x.1 = 0 :=
        cartanGenCount_eq_zero_of_lt (q + 1) x.1 (by omega) hlt
      exact (h0 ▸ x.2).elim0
    have hne : m.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : m.sum (fun x e => e * x.1) = 0 := by
        simp [Finsupp.sum, hemp]
      omega
    obtain ⟨x, hx⟩ := hne
    have hmx : 1 ≤ m x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    have hx1 : q + 1 ≤ x.1 := hge x hx
    have hsupp : m.support = {x} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hyx
        have hmy : 1 ≤ m y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
        have hy1 : q + 1 ≤ y.1 := hge y hy
        have hsub : ({x, y} : Finset _) ⊆ m.support := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle : ∑ z ∈ ({x, y} : Finset _), m z * z.1 ≤ m.sum (fun z e => e * z.1) := by
          simpa [Finsupp.sum] using
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have hpair : ∑ z ∈ ({x, y} : Finset _), m z * z.1 = m x * x.1 + m y * y.1 := by
          rw [Finset.sum_pair (Ne.symm hyx)]
        have h1 : q + 1 ≤ m x * x.1 := by nlinarith
        have h2 : q + 1 ≤ m y * y.1 := by nlinarith
        omega
      · rintro rfl; exact hx
    have hsum_eq : m x * x.1 = 2 * q + 1 := by
      have : m.sum (fun z e => e * z.1) = m x * x.1 := by
        simp [Finsupp.sum, hsupp]
      omega
    have hmx1 : m x = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ m x := by omega
      have : 2 * (q + 1) ≤ m x * x.1 := by nlinarith
      omega
    have hx_eq : x.1 = 2 * q + 1 := by rw [hmx1, one_mul] at hsum_eq; exact hsum_eq
    have hm_eq : m = Finsupp.single x 1 := by
      ext y
      by_cases hy : y = x
      · subst hy; simp [hmx1]
      · have hy' : y ∉ m.support := by rw [hsupp]; simp [hy]
        simp [Finsupp.not_mem_support_iff.mp hy', Finsupp.single_eq_of_ne (Ne.symm hy)]
    refine ⟨hx_eq ▸ x.2, Subtype.ext ?_⟩
    cases x with
    | mk d idx =>
      dsimp at hx_eq
      subst hx_eq
      simpa [toMon] using hm_eq.symm

theorem cartanThresholdMonomialEquiv : CartanThresholdMonomialEquiv := by
  intro q hq
  classical
  haveI : Finite (AdmissibleSeq q) := finite_admissible_sum_eq q
  letI : Fintype (AdmissibleSeq q) := Fintype.ofFinite _
  letI : Fintype (AdmSet (q + 1) (2 * q + 1)) := Fintype.ofFinite _
  have eAdm : AdmSet (q + 1) (2 * q + 1) ≃ AdmissibleSeq q :=
    { toFun := fun I => ⟨I.1, I.2.1, by have := I.2.2.2; omega⟩
      invFun := fun I => ⟨I.1, I.2.1, by
        have hle := excess_le_sum I.2.1
        have hsum := I.2.2
        omega, by have := I.2.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : cartanGenCount (q + 1) (2 * q + 1) = Fintype.card (AdmissibleSeq q) := by
    rw [cartanGenCount_eq_card_admSet (q + 1) (2 * q + 1) (by omega)]
    exact Fintype.card_congr eAdm
  have eFin : Fin (cartanGenCount (q + 1) (2 * q + 1)) ≃ AdmissibleSeq q :=
    (finCongr hcard).trans (Fintype.equivFin (AdmissibleSeq q)).symm
  exact ⟨(thresholdMonomialEquivFin q).trans eFin⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.Basic
