import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount

/-!
# Combinatorial bijection between `CartanMonomial 16 32` and `AdmissibleSeq 16`

Establishes `CartanMonomial n (2 * n) ≃ AdmissibleSeq n` for all `n ≥ 1` (and in particular
`n = 16`) by decomposing:
1. `CartanMonomial n (2 * n) ≃ Option (Fin (cartanGenCount n (2 * n)))`, where `none` is the
   square of the unique degree-`n` generator (`cartanGenCount n n = 1`) and `some i` is a single
   generator of degree `2 * n`.
2. `Fin (cartanGenCount n (2 * n)) ≃ AdmSet n (2 * n)` via `cartanGenCount_eq_card_admSet`.
3. `Option (AdmSet n (2 * n)) ≃ AdmissibleSeq n`, where `none` is `[n]` (the unique admissible
   sequence of sum `n` and excess `n`) and `some I` are all sequences with `excess I < n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Comb.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount

private lemma cartanGenCount_eq_zero_of_lt (n d : ℕ) (hn : 1 ≤ n) (hd : d < n) :
    cartanGenCount n d = 0 := by
  letI : Fintype (AdmSet n d) := Fintype.ofFinite _
  rw [cartanGenCount_eq_card_admSet n d hn]
  haveI : IsEmpty (AdmSet n d) := ⟨fun I => by have := I.2.2.2; omega⟩
  exact Fintype.card_eq_zero

private lemma cartanGenCount_self (n : ℕ) (hn : 1 ≤ n) :
    cartanGenCount n n = 1 := by
  letI : Fintype (AdmSet n n) := Fintype.ofFinite _
  rw [cartanGenCount_eq_card_admSet n n hn]
  haveI : Unique (AdmSet n n) :=
    { default := ⟨[], trivial, by simp [excess]; omega, by simp⟩
      uniq := fun ⟨l, hadm, _, hsum⟩ => by
        apply Subtype.ext
        cases l with
        | nil => rfl
        | cons a rest =>
          have ha : 0 < a := isAdmissible_pos hadm a (List.mem_cons_self _ _)
          simp only [List.sum_cons] at hsum
          omega }
  exact Fintype.card_unique

private noncomputable def doubleDegMonomialEquiv (n : ℕ) (hn : 1 ≤ n) :
    CartanMonomial n (2 * n) ≃ Option (Fin (cartanGenCount n (2 * n))) := by
  have h1 : cartanGenCount n n = 1 := cartanGenCount_self n hn
  let g₀ : Σ d : ℕ, Fin (cartanGenCount n d) := ⟨n, ⟨0, by rw [h1]; omega⟩⟩
  let toMon : Option (Fin (cartanGenCount n (2 * n))) → CartanMonomial n (2 * n)
    | none => ⟨Finsupp.single g₀ 2, by simp [g₀]⟩
    | some i => ⟨Finsupp.single ⟨2 * n, i⟩ 1, by simp⟩
  refine (Equiv.ofBijective toMon ⟨?_, ?_⟩).symm
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        have hval := congrArg (fun p => p.1 g₀) hab
        have hne : (⟨2 * n, j⟩ : Σ d, Fin (cartanGenCount n d)) ≠ g₀ := by
          intro heq
          have hd : 2 * n = n := congrArg Sigma.fst heq
          omega
        simp [toMon, Finsupp.single_eq_of_ne hne] at hval
    | some i =>
      cases b with
      | none =>
        have hval := congrArg (fun p => p.1 g₀) hab
        have hne : (⟨2 * n, i⟩ : Σ d, Fin (cartanGenCount n d)) ≠ g₀ := by
          intro heq
          have hd : 2 * n = n := congrArg Sigma.fst heq
          omega
        simp [toMon, Finsupp.single_eq_of_ne hne] at hval
      | some j =>
        have h1' : Finsupp.single (⟨2 * n, i⟩ : Σ d, Fin (cartanGenCount n d)) 1 =
            Finsupp.single ⟨2 * n, j⟩ 1 := congrArg Subtype.val hab
        have h2 : (⟨2 * n, i⟩ : Σ d, Fin (cartanGenCount n d)) = ⟨2 * n, j⟩ :=
          Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h1'
        exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
  · rintro ⟨m, hm⟩
    have hge : ∀ x ∈ m.support, n ≤ x.1 := by
      intro x _
      by_contra hlt
      push_neg at hlt
      have h0 : cartanGenCount n x.1 = 0 := cartanGenCount_eq_zero_of_lt n x.1 hn hlt
      exact (h0 ▸ x.2).elim0
    have hne : m.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : m.sum (fun x e => e * x.1) = 0 := by simp [Finsupp.sum, hemp]
      omega
    obtain ⟨x, hx⟩ := hne
    have hmx : 1 ≤ m x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    have hx1 : n ≤ x.1 := hge x hx
    have hsupp : m.support = {x} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hyx
        have hmy : 1 ≤ m y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
        have hy1 : n ≤ y.1 := hge y hy
        have hsub : ({x, y} : Finset _) ⊆ m.support := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle : ∑ z ∈ ({x, y} : Finset _), m z * z.1 ≤ m.sum (fun z e => e * z.1) := by
          simpa [Finsupp.sum] using
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have hpair : ∑ z ∈ ({x, y} : Finset _), m z * z.1 = m x * x.1 + m y * y.1 := by
          rw [Finset.sum_pair (Ne.symm hyx)]
        have h1x : n ≤ m x * x.1 := by nlinarith
        have h1y : n ≤ m y * y.1 := by nlinarith
        have hxe : x.1 = n := by nlinarith
        have hye : y.1 = n := by nlinarith
        cases x with
        | mk dx ix =>
          cases y with
          | mk dy iy =>
            dsimp at hxe hye
            subst hxe; subst hye
            apply hyx
            congr 1
            apply Fin.ext
            have hix := ix.2
            have hiy := iy.2
            omega
      · rintro rfl; exact hx
    have hsum_eq : m x * x.1 = 2 * n := by
      have : m.sum (fun z e => e * z.1) = m x * x.1 := by simp [Finsupp.sum, hsupp]
      omega
    have hm_single : m = Finsupp.single x (m x) := by
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · have hy' : y ∉ m.support := by rw [hsupp]; simp [hy]
        simp [Finsupp.not_mem_support_iff.mp hy', Finsupp.single_eq_of_ne (Ne.symm hy)]
    by_cases hmx1 : m x = 1
    · have hx_eq : x.1 = 2 * n := by rw [hmx1, one_mul] at hsum_eq; exact hsum_eq
      refine ⟨some (hx_eq ▸ x.2), Subtype.ext ?_⟩
      cases x with
      | mk d idx =>
        dsimp at hx_eq
        subst hx_eq
        rw [hmx1] at hm_single
        simpa [toMon] using hm_single.symm
    · have hge2 : 2 ≤ m x := by omega
      have hmx2 : m x = 2 := by nlinarith
      have hx_eq : x.1 = n := by nlinarith
      have hxg0 : x = g₀ := by
        cases x with
        | mk d idx =>
          dsimp at hx_eq
          subst hx_eq
          dsimp [g₀]
          congr 1
          apply Fin.ext
          have hidx := idx.2
          omega
      refine ⟨none, Subtype.ext ?_⟩
      rw [hmx2, hxg0] at hm_single
      simpa [toMon] using hm_single.symm

private noncomputable def optionAdmSetEquivAdmissibleSeq (n : ℕ) (hn : 1 ≤ n) :
    Option (AdmSet n (2 * n)) ≃ AdmissibleSeq n where
  toFun
    | none => ⟨[n], by simpa [IsAdmissible] using hn, by simp⟩
    | some I => ⟨I.1, I.2.1, by have := I.2.2.2; omega⟩
  invFun I :=
    if h : I.1 = [n] then none
    else some ⟨I.1, I.2.1, by
      cases hl : I.1 with
      | nil =>
        have hsum := I.2.2
        rw [hl] at hsum
        simp at hsum
        omega
      | cons a rest =>
        have hadm : IsAdmissible (a :: rest) := hl ▸ I.2.1
        have hsum : (a :: rest).sum = n := hl ▸ I.2.2
        have hle : excess (a :: rest) ≤ n := by
          have := excess_le_sum hadm
          omega
        by_contra hnotlt
        have hex : excess (a :: rest) = n := by omega
        have hadd := excess_add_sum hadm
        have ha : a = n := by omega
        have hrsum : rest.sum = 0 := by
          simp only [List.sum_cons] at hsum
          omega
        cases rest with
        | nil =>
          apply h
          rw [hl, ha]
        | cons b rest' =>
          have hb : 0 < b := isAdmissible_pos hadm b (by simp)
          simp only [List.sum_cons] at hrsum
          omega, by have := I.2.2; omega⟩
  left_inv x := by
    cases x with
    | none => simp
    | some I =>
      have hne : I.1 ≠ [n] := by
        intro heq
        have hex := I.2.2.1
        rw [heq] at hex
        simp only [excess, List.sum_cons, List.sum_nil, add_zero] at hex
        omega
      simp [hne]
  right_inv I := by
    by_cases h : I.1 = [n]
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext h.symm
    · simp only [h, ↓reduceDIte]

/-- Combinatorial bijection `CartanMonomial 16 32 ≃ AdmissibleSeq 16`. -/
theorem cartanMonomial16Deg32Equiv : CartanMonomial16Deg32Equiv := by
  classical
  letI : Fintype (AdmSet 16 32) := Fintype.ofFinite _
  have hcard : cartanGenCount 16 32 = Fintype.card (AdmSet 16 32) :=
    cartanGenCount_eq_card_admSet 16 32 (by omega)
  have eFin : Fin (cartanGenCount 16 32) ≃ AdmSet 16 32 :=
    (finCongr hcard).trans (Fintype.equivFin (AdmSet 16 32)).symm
  exact ⟨(doubleDegMonomialEquiv 16 (by omega)).trans
    ((Equiv.optionCongr eFin).trans (optionAdmSetEquivAdmissibleSeq 16 (by omega)))⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Comb.Basic
