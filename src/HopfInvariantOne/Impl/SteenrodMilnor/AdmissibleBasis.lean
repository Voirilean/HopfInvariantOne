import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts

/-!
# Serre–Cartan Basis Theorem: Linear Independence of Admissible Monomials (`M1E`)

Proves the linear independence half of the Serre–Cartan basis theorem
(Adams 1960, §1.2, pp. 21–22, and §2.4, pp. 42–44): given a perfect Milnor pairing
`P : A* →ₗ A →ₗ ℤ₂` and the fact that the admissible monomials `Sq^I` (`I : AdmissibleSeq n`)
span `A_n`, they are linearly independent over `ℤ₂`.

## Proof Outline
1. Establish an explicit bijection between `AdmissibleSeq n` and the Milnor monomials
   `MonomialIdx n = { m : ℕ+ →₀ ℕ // Finsupp.weight milnorVarDeg m = n }`, sending
   `I = [i₁, ..., iₖ]` to `r_j = i_j - 2 i_{j+1}` (with `i_{k+1} = 0`), which satisfies
   `∑ r_j (2^j - 1) = ∑ i_j = n` (Milnor [25]; Adams 1960, §2.4).
2. Show `MonomialIdx n` is finite and construct an explicit `ℤ₂`-linear equivalence
   `milnorDegreePiece n ≃ₗ[ZMod 2] (MonomialIdx n → ZMod 2)`, yielding
   `finrank (milnorDegreePiece n) = card (MonomialIdx n) = card (AdmissibleSeq n)`.
3. Since `AdmissibleSeq n` is finite and `Sq^I` span `steenrodDegreePiece n`, the latter is
   finite-dimensional over `ZMod 2`. Perfectness of `P` gives
   `milnorDegreePiece n ≃ₗ[ZMod 2] Dual (ZMod 2) (steenrodDegreePiece n)`, whence
   `finrank (steenrodDegreePiece n) = card (AdmissibleSeq n)`.
4. A spanning family of size equal to the dimension is linearly independent.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleBasis

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-! ### 1. Weight functions and shift/unshift on `ℕ+ →₀ ℕ` -/

private def milnorWt (m : ℕ+ →₀ ℕ) : ℕ :=
  m.sum fun p k => k * milnorVarDeg p

private def headWt (m : ℕ+ →₀ ℕ) : ℕ :=
  m.sum fun p k => k * 2 ^ ((p : ℕ) - 1)

private lemma milnorVarDeg_pos (p : ℕ+) : 0 < milnorVarDeg p := by
  have hp : 1 ≤ (p : ℕ) := p.2
  have h2 : 2 ≤ 2 ^ (p : ℕ) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p : ℕ) := Nat.pow_le_pow_right (by norm_num) hp
  unfold milnorVarDeg
  omega

private lemma le_milnorVarDeg (p : ℕ+) : (p : ℕ) ≤ milnorVarDeg p := by
  have hlt : (p : ℕ) < 2 ^ (p : ℕ) := Nat.lt_two_pow_self
  unfold milnorVarDeg
  omega

private lemma milnorWt_eq_weight (m : ℕ+ →₀ ℕ) :
    milnorWt m = Finsupp.weight milnorVarDeg m := by
  simp [milnorWt, Finsupp.weight_apply, smul_eq_mul]

private lemma milnorWt_zero : milnorWt 0 = 0 := by
  simp [milnorWt]

private lemma headWt_zero : headWt 0 = 0 := by
  simp [headWt]

private lemma milnorWt_add (m₁ m₂ : ℕ+ →₀ ℕ) :
    milnorWt (m₁ + m₂) = milnorWt m₁ + milnorWt m₂ := by
  unfold milnorWt
  exact Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by ring)

private lemma headWt_add (m₁ m₂ : ℕ+ →₀ ℕ) :
    headWt (m₁ + m₂) = headWt m₁ + headWt m₂ := by
  unfold headWt
  exact Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by ring)

private lemma milnorWt_single_one (r : ℕ) :
    milnorWt (Finsupp.single (1 : ℕ+) r) = r := by
  simp [milnorWt, milnorVarDeg]

private lemma headWt_single_one (r : ℕ) :
    headWt (Finsupp.single (1 : ℕ+) r) = r := by
  simp [headWt]

private lemma succPNat_injective : Function.Injective (fun p : ℕ+ => p + 1) :=
  fun _ _ h => add_right_cancel h

private noncomputable def shift (m : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  m.mapDomain (fun p : ℕ+ => p + 1)

private noncomputable def unshift (m : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  Finsupp.comapDomain (fun p : ℕ+ => p + 1) m (succPNat_injective.injOn)

private lemma shift_apply_one (m : ℕ+ →₀ ℕ) : shift m 1 = 0 := by
  unfold shift
  rw [Finsupp.mapDomain_notin_range]
  rintro ⟨p, hp⟩
  have h' : (p : ℕ) + 1 = 1 := congrArg Subtype.val hp
  have hp1 : 1 ≤ (p : ℕ) := p.2
  omega

private lemma shift_apply_succ (m : ℕ+ →₀ ℕ) (p : ℕ+) : shift m (p + 1) = m p := by
  unfold shift
  exact Finsupp.mapDomain_apply succPNat_injective m p

private lemma unshift_apply (m : ℕ+ →₀ ℕ) (p : ℕ+) : unshift m p = m (p + 1) :=
  Finsupp.comapDomain_apply _ _ _ _

private lemma unshift_zero : unshift 0 = 0 := by
  ext p
  simp [unshift_apply]

private lemma shift_zero : shift 0 = 0 := by
  simp [shift]

private lemma unshift_single_one_add_shift (r : ℕ) (m : ℕ+ →₀ ℕ) :
    unshift (Finsupp.single (1 : ℕ+) r + shift m) = m := by
  ext p
  rw [unshift_apply, Finsupp.add_apply, shift_apply_succ]
  have hne : (1 : ℕ+) ≠ p + 1 := by
    intro h
    have h' : 1 = (p : ℕ) + 1 := congrArg Subtype.val h
    have hp1 : 1 ≤ (p : ℕ) := p.2
    omega
  rw [Finsupp.single_eq_of_ne hne, zero_add]

private lemma decomp_eq (m : ℕ+ →₀ ℕ) :
    Finsupp.single (1 : ℕ+) (m 1) + shift (unshift m) = m := by
  ext q
  by_cases hq : q = 1
  · subst hq
    simp [shift_apply_one]
  · have hq2 : 2 ≤ (q : ℕ) := by
      have h1 : 1 ≤ (q : ℕ) := q.2
      have hne : (q : ℕ) ≠ 1 := fun h => hq (Subtype.ext h)
      omega
    let p : ℕ+ := ⟨(q : ℕ) - 1, by omega⟩
    have hqp : q = p + 1 := by
      apply Subtype.ext
      change (q : ℕ) = ((q : ℕ) - 1) + 1
      omega
    rw [hqp, Finsupp.add_apply, shift_apply_succ, unshift_apply]
    have hne : (1 : ℕ+) ≠ p + 1 := by
      intro h
      have h' : 1 = (p : ℕ) + 1 := congrArg Subtype.val h
      have hp1 : 1 ≤ (p : ℕ) := p.2
      omega
    rw [Finsupp.single_eq_of_ne hne, zero_add]

private lemma headWt_shift (m : ℕ+ →₀ ℕ) :
    headWt (shift m) = 2 * headWt m := by
  unfold headWt shift
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  have hp : 1 ≤ (p : ℕ) := p.2
  have h1 : ((p + 1 : ℕ+) : ℕ) - 1 = (p : ℕ) := by
    change (p : ℕ) + 1 - 1 = (p : ℕ)
    omega
  rw [h1]
  have h2 : 2 ^ (p : ℕ) = 2 * 2 ^ ((p : ℕ) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
  rw [h2]
  ring

private lemma milnorWt_shift (m : ℕ+ →₀ ℕ) :
    milnorWt (shift m) = 2 * headWt m + milnorWt m := by
  unfold milnorWt headWt shift
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rw [Finsupp.mul_sum]
  simp only [Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : 1 ≤ (p : ℕ) := p.2
  have h2p : 2 ^ (p : ℕ) = 2 * 2 ^ ((p : ℕ) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
  have hpos : 1 ≤ 2 ^ (p : ℕ) := Nat.one_le_two_pow
  have hdeg : milnorVarDeg (p + 1) = 2 * 2 ^ ((p : ℕ) - 1) + milnorVarDeg p := by
    unfold milnorVarDeg
    change 2 ^ ((p : ℕ) + 1) - 1 = 2 * 2 ^ ((p : ℕ) - 1) + (2 ^ (p : ℕ) - 1)
    rw [pow_succ', ← h2p]
    omega
  rw [hdeg]
  ring

private lemma milnorWt_decomp (m : ℕ+ →₀ ℕ) :
    milnorWt m = m 1 + 2 * headWt (unshift m) + milnorWt (unshift m) := by
  conv_lhs => rw [← decomp_eq m]
  rw [milnorWt_add, milnorWt_single_one, milnorWt_shift]
  omega

private lemma headWt_decomp (m : ℕ+ →₀ ℕ) :
    headWt m = m 1 + 2 * headWt (unshift m) := by
  conv_lhs => rw [← decomp_eq m]
  rw [headWt_add, headWt_single_one, headWt_shift]

private lemma headWt_pos_of_ne_zero {m : ℕ+ →₀ ℕ} (hm : m ≠ 0) : 0 < headWt m := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hm
  have hmp : 0 < m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hpow : 0 < 2 ^ ((p : ℕ) - 1) := Nat.two_pow_pos _
  have hterm : 0 < m p * 2 ^ ((p : ℕ) - 1) := Nat.mul_pos hmp hpow
  unfold headWt
  rw [Finsupp.sum]
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun a => m a * 2 ^ ((a : ℕ) - 1)) (fun _ _ => Nat.zero_le _) hp)

private lemma milnorWt_unshift_lt {m : ℕ+ →₀ ℕ} (hm : m ≠ 0) :
    milnorWt (unshift m) < milnorWt m := by
  rw [milnorWt_decomp m]
  by_cases h1 : m 1 = 0
  · have hun : unshift m ≠ 0 := by
      intro hu
      apply hm
      rw [← decomp_eq m, h1, hu, Finsupp.single_zero, shift_zero, add_zero]
    have hpos := headWt_pos_of_ne_zero hun
    omega
  · omega

/-! ### 2. Explicit bijection between `AdmissibleSeq n` and `MonomialIdx n` -/

private def headOrZero : List ℕ → ℕ
  | [] => 0
  | b :: _ => b

private noncomputable def fromList : List ℕ → (ℕ+ →₀ ℕ)
  | [] => 0
  | [a] => Finsupp.single (1 : ℕ+) a
  | a :: b :: rest => Finsupp.single (1 : ℕ+) (a - 2 * b) + shift (fromList (b :: rest))

private noncomputable def toList (m : ℕ+ →₀ ℕ) : List ℕ :=
  if hm : m = 0 then []
  else
    have : milnorWt (unshift m) < milnorWt m := milnorWt_unshift_lt hm
    match toList (unshift m) with
    | [] => [m 1]
    | b :: rest => (m 1 + 2 * b) :: b :: rest
termination_by milnorWt m

private lemma toList_zero : toList 0 = [] := by
  rw [toList.eq_def]
  simp

private lemma toList_ne_zero {m : ℕ+ →₀ ℕ} (hm : m ≠ 0) :
    toList m = match toList (unshift m) with
      | [] => [m 1]
      | b :: rest => (m 1 + 2 * b) :: b :: rest := by
  rw [toList.eq_def, dif_neg hm]

private lemma toList_eq_nil_iff (m : ℕ+ →₀ ℕ) : toList m = [] ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    rw [toList_ne_zero hm] at h
    cases h' : toList (unshift m) with
    | nil => rw [h'] at h; simp at h
    | cons b rest => rw [h'] at h; simp at h
  · rintro rfl
    exact toList_zero

private lemma headOrZero_toList (m : ℕ+ →₀ ℕ) : headOrZero (toList m) = headWt m := by
  suffices ∀ k (m : ℕ+ →₀ ℕ), milnorWt m = k → headOrZero (toList m) = headWt m from
    this (milnorWt m) m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hn
    by_cases hm : m = 0
    · subst hm
      simp [toList_zero, headOrZero, headWt_zero]
    · have hlt : milnorWt (unshift m) < k := hn ▸ milnorWt_unshift_lt hm
      have hih := ih (milnorWt (unshift m)) hlt (unshift m) rfl
      rw [toList_ne_zero hm, headWt_decomp m]
      cases h' : toList (unshift m) with
      | nil =>
        rw [h'] at hih
        simp [headOrZero] at hih ⊢
        omega
      | cons b rest =>
        rw [h'] at hih
        simp [headOrZero] at hih ⊢
        omega

private lemma sum_toList (m : ℕ+ →₀ ℕ) : (toList m).sum = milnorWt m := by
  suffices ∀ k (m : ℕ+ →₀ ℕ), milnorWt m = k → (toList m).sum = milnorWt m from
    this (milnorWt m) m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hn
    by_cases hm : m = 0
    · subst hm
      simp [toList_zero, milnorWt_zero]
    · have hlt : milnorWt (unshift m) < k := hn ▸ milnorWt_unshift_lt hm
      have hih := ih (milnorWt (unshift m)) hlt (unshift m) rfl
      have hhead := headOrZero_toList (unshift m)
      rw [toList_ne_zero hm, milnorWt_decomp m]
      cases h' : toList (unshift m) with
      | nil =>
        rw [h'] at hih hhead
        simp [headOrZero] at hih hhead ⊢
        omega
      | cons b rest =>
        rw [h'] at hih hhead
        simp [headOrZero] at hih hhead ⊢
        omega

private lemma isAdmissible_toList (m : ℕ+ →₀ ℕ) : IsAdmissible (toList m) := by
  suffices ∀ k (m : ℕ+ →₀ ℕ), milnorWt m = k → IsAdmissible (toList m) from
    this (milnorWt m) m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hn
    by_cases hm : m = 0
    · subst hm
      simp [toList_zero, IsAdmissible]
    · have hlt : milnorWt (unshift m) < k := hn ▸ milnorWt_unshift_lt hm
      have hih := ih (milnorWt (unshift m)) hlt (unshift m) rfl
      rw [toList_ne_zero hm]
      cases h' : toList (unshift m) with
      | nil =>
        have hun : unshift m = 0 := (toList_eq_nil_iff (unshift m)).mp h'
        have hm1 : 0 < m 1 := by
          by_contra h0
          have h0' : m 1 = 0 := by omega
          apply hm
          rw [← decomp_eq m, h0', hun, Finsupp.single_zero, shift_zero, add_zero]
        simpa [IsAdmissible] using hm1
      | cons b rest =>
        rw [h'] at hih
        exact ⟨by omega, hih⟩

private lemma fromList_toList (m : ℕ+ →₀ ℕ) : fromList (toList m) = m := by
  suffices ∀ k (m : ℕ+ →₀ ℕ), milnorWt m = k → fromList (toList m) = m from
    this (milnorWt m) m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hn
    by_cases hm : m = 0
    · subst hm
      simp [toList_zero, fromList]
    · have hlt : milnorWt (unshift m) < k := hn ▸ milnorWt_unshift_lt hm
      have hih := ih (milnorWt (unshift m)) hlt (unshift m) rfl
      rw [toList_ne_zero hm]
      cases h' : toList (unshift m) with
      | nil =>
        have hun : unshift m = 0 := (toList_eq_nil_iff (unshift m)).mp h'
        simp only [fromList]
        conv_rhs => rw [← decomp_eq m, hun, shift_zero, add_zero]
      | cons b rest =>
        rw [h'] at hih
        simp only [fromList, Nat.add_sub_cancel, hih]
        exact decomp_eq m

private lemma toList_fromList {I : List ℕ} (hI : IsAdmissible I) :
    toList (fromList I) = I := by
  match I with
  | [] =>
    simp [fromList, toList_zero]
  | [a] =>
    have ha : 0 < a := hI
    have hne : Finsupp.single (1 : ℕ+) a ≠ 0 := by
      intro h
      have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) h
      simp at this
      omega
    simp only [fromList]
    rw [toList_ne_zero hne]
    have hun : unshift (Finsupp.single (1 : ℕ+) a) = 0 := by
      ext p
      rw [unshift_apply]
      have hne1 : (1 : ℕ+) ≠ p + 1 := by
        intro h
        have h' : 1 = (p : ℕ) + 1 := congrArg Subtype.val h
        have hp1 : 1 ≤ (p : ℕ) := p.2
        omega
      simp [Finsupp.single_eq_of_ne hne1]
    rw [hun, toList_zero]
    simp
  | a :: b :: rest =>
    rcases hI with ⟨hab, hrest⟩
    have hih : toList (fromList (b :: rest)) = b :: rest := toList_fromList hrest
    have hm'_ne : fromList (b :: rest) ≠ 0 := by
      intro h0
      rw [h0, toList_zero] at hih
      simp at hih
    set m := Finsupp.single (1 : ℕ+) (a - 2 * b) + shift (fromList (b :: rest))
    have hun : unshift m = fromList (b :: rest) :=
      unshift_single_one_add_shift (a - 2 * b) (fromList (b :: rest))
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, unshift_zero] at hun
      exact hm'_ne hun.symm
    have hm1 : m 1 = a - 2 * b := by
      simp [m, shift_apply_one]
    simp only [fromList]
    change toList m = a :: b :: rest
    rw [toList_ne_zero hm_ne, hun, hih, hm1]
    dsimp only
    rw [Nat.sub_add_cancel hab]

/-- Monomials of weighted degree `n` in the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, ...]`. -/
private abbrev MonomialIdx (n : ℕ) : Type :=
  { m : ℕ+ →₀ ℕ // Finsupp.weight milnorVarDeg m = n }

private noncomputable def equivAdmissibleMonomial (n : ℕ) : AdmissibleSeq n ≃ MonomialIdx n where
  toFun I :=
    ⟨fromList I.1, by
      rw [← milnorWt_eq_weight, ← sum_toList (fromList I.1), toList_fromList I.2.1]
      exact I.2.2⟩
  invFun m :=
    ⟨toList m.1, isAdmissible_toList m.1, by
      rw [sum_toList, milnorWt_eq_weight]
      exact m.2⟩
  left_inv I := Subtype.ext (toList_fromList I.2.1)
  right_inv m := Subtype.ext (fromList_toList m.1)

/-! ### 3. Finiteness of `MonomialIdx n` and dimension of `milnorDegreePiece n` -/

private lemma finite_monomialIdx (n : ℕ) : Finite (MonomialIdx n) := by
  let emb : MonomialIdx n → (Fin n → Fin (n + 1)) := fun m j =>
    ⟨m.1 ⟨j.1 + 1, Nat.succ_pos _⟩, by
      have hwt : milnorWt m.1 = n := (milnorWt_eq_weight m.1).trans m.2
      by_cases hmem : (⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+) ∈ m.1.support
      · have hle : m.1 ⟨j.1 + 1, Nat.succ_pos _⟩ * milnorVarDeg ⟨j.1 + 1, Nat.succ_pos _⟩ ≤ n := by
          calc m.1 ⟨j.1 + 1, Nat.succ_pos _⟩ * milnorVarDeg ⟨j.1 + 1, Nat.succ_pos _⟩
              ≤ milnorWt m.1 := by
                unfold milnorWt
                rw [Finsupp.sum]
                exact Finset.single_le_sum (f := fun a => m.1 a * milnorVarDeg a)
                  (fun _ _ => Nat.zero_le _) hmem
            _ = n := hwt
        have hpos : 1 ≤ milnorVarDeg ⟨j.1 + 1, Nat.succ_pos _⟩ :=
          milnorVarDeg_pos ⟨j.1 + 1, Nat.succ_pos _⟩
        have hle' : m.1 ⟨j.1 + 1, Nat.succ_pos _⟩ ≤ n := by
          calc m.1 ⟨j.1 + 1, Nat.succ_pos _⟩
              = m.1 ⟨j.1 + 1, Nat.succ_pos _⟩ * 1 := (Nat.mul_one _).symm
            _ ≤ m.1 ⟨j.1 + 1, Nat.succ_pos _⟩ * milnorVarDeg ⟨j.1 + 1, Nat.succ_pos _⟩ :=
                Nat.mul_le_mul_left _ hpos
            _ ≤ n := hle
        omega
      · have h0 : m.1 ⟨j.1 + 1, Nat.succ_pos _⟩ = 0 := Finsupp.not_mem_support_iff.mp hmem
        omega⟩
  refine Finite.of_injective emb ?_
  intro m₁ m₂ h
  apply Subtype.ext
  ext p
  by_cases hp : (p : ℕ) ≤ n
  · have hj : (p : ℕ) - 1 < n := by
      have hp1 : 1 ≤ (p : ℕ) := p.2
      omega
    have hval := congrArg (fun f => (f ⟨(p : ℕ) - 1, hj⟩).1) h
    have hpeq : (⟨((p : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = p := by
      apply Subtype.ext
      have hp1 : 1 ≤ (p : ℕ) := p.2
      change ((p : ℕ) - 1) + 1 = (p : ℕ)
      omega
    simpa [emb, hpeq] using hval
  · have hzero : ∀ m : MonomialIdx n, m.1 p = 0 := by
      intro m
      by_contra hne
      have hmem : p ∈ m.1.support := Finsupp.mem_support_iff.mpr hne
      have hwt : milnorWt m.1 = n := (milnorWt_eq_weight m.1).trans m.2
      have hle : m.1 p * milnorVarDeg p ≤ n := by
        calc m.1 p * milnorVarDeg p
            ≤ milnorWt m.1 := by
              unfold milnorWt
              rw [Finsupp.sum]
              exact Finset.single_le_sum (f := fun a => m.1 a * milnorVarDeg a)
                (fun _ _ => Nat.zero_le _) hmem
          _ = n := hwt
      have h1 : 1 ≤ m.1 p := Nat.pos_of_ne_zero hne
      have hdeg : (p : ℕ) ≤ milnorVarDeg p := le_milnorVarDeg p
      have hle' : (p : ℕ) ≤ n := by
        calc (p : ℕ) ≤ milnorVarDeg p := hdeg
          _ = 1 * milnorVarDeg p := (Nat.one_mul _).symm
          _ ≤ m.1 p * milnorVarDeg p := Nat.mul_le_mul_right _ h1
          _ ≤ n := hle
      exact hp hle'
    rw [hzero m₁, hzero m₂]

private noncomputable def milnorDegreePieceEquivFun (n : ℕ) [Fintype (MonomialIdx n)] :
    milnorDegreePiece n ≃ₗ[ZMod 2] (MonomialIdx n → ZMod 2) :=
  { toFun := fun p m => MvPolynomial.coeff m.1 p.1
    map_add' := fun p q => by ext m; simp
    map_smul' := fun c p => by ext m; simp
    invFun := fun f =>
      ⟨∑ m : MonomialIdx n, MvPolynomial.monomial m.1 (f m),
        Submodule.sum_mem _ fun m _ =>
          (MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) milnorVarDeg n _).mpr
            (MvPolynomial.isWeightedHomogeneous_monomial milnorVarDeg m.1 (f m) m.2)⟩
    left_inv := fun p => by
      apply Subtype.ext
      ext d
      dsimp only
      rw [MvPolynomial.coeff_sum]
      by_cases hd : Finsupp.weight milnorVarDeg d = n
      · let m₀ : MonomialIdx n := ⟨d, hd⟩
        rw [Finset.sum_eq_single m₀]
        · simp [m₀, MvPolynomial.coeff_monomial]
        · intro m _ hne
          have hne' : m.1 ≠ d := fun h => hne (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, hne']
        · intro h
          exact absurd (Finset.mem_univ m₀) h
      · have h0 : MvPolynomial.coeff d p.1 = 0 := by
          by_contra hne
          have hhom : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p.1 n :=
            (MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) milnorVarDeg n _).mp p.2
          exact hd (hhom hne)
        rw [h0]
        apply Finset.sum_eq_zero
        intro m _
        have hne : m.1 ≠ d := fun h => hd (h ▸ m.2)
        simp [MvPolynomial.coeff_monomial, hne]
    right_inv := fun f => by
      ext m
      dsimp only
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · simp [MvPolynomial.coeff_monomial]
      · intro m' _ hne
        have hne' : m'.1 ≠ m.1 := fun h => hne (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne']
      · intro h
        exact absurd (Finset.mem_univ m) h }

/-! ### 4. Main Theorem (`M1E`) -/

/-- Card `M1E` (Serre–Cartan basis theorem; Adams 1960, §1.2, pp. 21–22): given a perfect
Milnor pairing and that the admissible monomials span `A_n`, the admissible monomials
`Sq^I` (`I : AdmissibleSeq n`) are linearly independent in `A_n`. -/
theorem steenrod_admissible_linearIndependent
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (_hP : MilnorPairingProps P)
    (hbijective : ∀ n : ℕ, Function.Bijective (fun (p : milnorDegreePiece n) =>
      (P p.1).comp (steenrodDegreePiece n).subtype))
    (hspan : ∀ n : ℕ,
      Submodule.span (ZMod 2)
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) = ⊤)
    (n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n)) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite (MonomialIdx n) := finite_monomialIdx n
  letI : Fintype (MonomialIdx n) := Fintype.ofFinite (MonomialIdx n)
  letI : Fintype (AdmissibleSeq n) := Fintype.ofEquiv (MonomialIdx n) (equivAdmissibleMonomial n).symm
  let v : AdmissibleSeq n → steenrodDegreePiece n := fun I =>
    ⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩
  have hspan_n : Submodule.span (ZMod 2) (Set.range v) = ⊤ := hspan n
  haveI : Module.Finite (ZMod 2) (steenrodDegreePiece n) := by
    rw [Module.finite_def]
    refine ⟨Finset.univ.image v, ?_⟩
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_n
  let Φ : milnorDegreePiece n →ₗ[ZMod 2] Module.Dual (ZMod 2) (steenrodDegreePiece n) :=
    { toFun := fun p => (P p.1).comp (steenrodDegreePiece n).subtype
      map_add' := fun p q => by ext x; simp
      map_smul' := fun c p => by ext x; simp }
  let eDual : milnorDegreePiece n ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (steenrodDegreePiece n) :=
    LinearEquiv.ofBijective Φ (hbijective n)
  have hfinrank_milnor :
      Module.finrank (ZMod 2) (milnorDegreePiece n) = Fintype.card (MonomialIdx n) := by
    rw [(milnorDegreePieceEquivFun n).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hfinrank_eq :
      Fintype.card (AdmissibleSeq n) = Module.finrank (ZMod 2) (steenrodDegreePiece n) := by
    calc Fintype.card (AdmissibleSeq n)
        = Fintype.card (MonomialIdx n) := Fintype.card_congr (equivAdmissibleMonomial n)
      _ = Module.finrank (ZMod 2) (milnorDegreePiece n) := hfinrank_milnor.symm
      _ = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (steenrodDegreePiece n)) :=
          eDual.finrank_eq
      _ = Module.finrank (ZMod 2) (steenrodDegreePiece n) := Subspace.dual_finrank_eq
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_n.ge hfinrank_eq

end HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleBasis
