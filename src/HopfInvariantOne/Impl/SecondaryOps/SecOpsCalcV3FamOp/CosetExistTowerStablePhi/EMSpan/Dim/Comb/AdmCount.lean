import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

/-- Excess of a sequence: `excess [] = 0`, `excess (a :: rest) = 2 * a - (a :: rest).sum`. -/
def excess : List ℕ → ℕ
  | [] => 0
  | a :: rest => 2 * a - (a :: rest).sum

lemma isAdmissible_pos :
    ∀ {l : List ℕ}, IsAdmissible l → ∀ a ∈ l, 0 < a
  | [], _, _, h => nomatch h
  | [a], h, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact h
  | a :: b :: rest, h, x, hx => by
    have htail := isAdmissible_pos h.2
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hb := htail b (List.mem_cons_self _ _)
      have hab := h.1
      omega
    · exact htail x hx'

lemma isAdmissible_tail_sum_lt :
    ∀ {a : ℕ} {rest : List ℕ}, IsAdmissible (a :: rest) → rest.sum < a
  | a, [], h => by simpa using h
  | a, b :: rest, h => by
    have ih := isAdmissible_tail_sum_lt h.2
    have hab := h.1
    simp only [List.sum_cons]
    omega

lemma excess_add_sum {a : ℕ} {rest : List ℕ} (h : IsAdmissible (a :: rest)) :
    excess (a :: rest) + (a :: rest).sum = 2 * a := by
  have hlt := isAdmissible_tail_sum_lt h
  simp only [excess, List.sum_cons]
  omega

lemma excess_pos {a : ℕ} {rest : List ℕ} (h : IsAdmissible (a :: rest)) :
    0 < excess (a :: rest) := by
  have hlt := isAdmissible_tail_sum_lt h
  simp only [excess, List.sum_cons]
  omega

lemma excess_le_sum : ∀ {l : List ℕ}, IsAdmissible l → excess l ≤ l.sum
  | [], _ => Nat.le_refl 0
  | a :: rest, h => by
    have hlt := isAdmissible_tail_sum_lt h
    simp only [excess, List.sum_cons]
    omega

lemma isAdmissible_drop :
    ∀ (r : ℕ) {l : List ℕ}, IsAdmissible l → IsAdmissible (l.drop r)
  | 0, _, h => h
  | _ + 1, [], _ => by simp [IsAdmissible]
  | _ + 1, [_], _ => by simp [IsAdmissible]
  | r + 1, _ :: b :: rest, h => isAdmissible_drop r h.2

private lemma list_pos_len_le_sum :
    ∀ {l : List ℕ}, (∀ a ∈ l, 0 < a) → l.length ≤ l.sum
  | [], _ => Nat.le_refl 0
  | a :: rest, h => by
    have ha := h a (List.mem_cons_self _ _)
    have hrest := list_pos_len_le_sum (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma finite_admissible_sum_eq (s : ℕ) :
    Finite { I : List ℕ // IsAdmissible I ∧ I.sum = s } := by
  let emb : { I : List ℕ // IsAdmissible I ∧ I.sum = s } →
      { v : List (Fin (s + 1)) // v.length ≤ s } := fun I =>
    ⟨I.1.attach.map (fun x => ⟨x.1, by
      have hle : x.1 ≤ I.1.sum := List.le_sum_of_mem x.2
      omega⟩), by
      simp only [List.length_map, List.length_attach]
      calc I.1.length ≤ I.1.sum := list_pos_len_le_sum (isAdmissible_pos I.2.1)
        _ = s := I.2.2⟩
  have hemb : Function.Injective emb := by
    intro I J h
    apply Subtype.ext
    have hv := congrArg (fun p => p.1.map Fin.val) h
    simpa [emb, List.map_map, Function.comp_def] using hv
  haveI : Finite { v : List (Fin (s + 1)) // v.length ≤ s } := by
    haveI : Finite (Σ k : Fin (s + 1), Fin k.1 → Fin (s + 1)) := inferInstance
    let toVec : { v : List (Fin (s + 1)) // v.length ≤ s } →
        (Σ k : Fin (s + 1), Fin k.1 → Fin (s + 1)) := fun v =>
      ⟨⟨v.1.length, Nat.lt_succ_of_le v.2⟩, fun i => v.1.get i⟩
    refine Finite.of_injective toVec ?_
    intro u v h
    apply Subtype.ext
    have hlen : u.1.length = v.1.length := congrArg (fun p => p.1.1) h
    apply List.ext_get hlen
    intro i hi₁ hi₂
    have h' : HEq (fun j : Fin u.1.length => u.1.get j) (fun j : Fin v.1.length => v.1.get j) := by
      have hheq : HEq (toVec u).2 (toVec v).2 := by rw [h]
      exact hheq
    have hfun : ∀ (n m : ℕ) (hnm : n = m) (f : Fin n → Fin (s + 1)) (g : Fin m → Fin (s + 1)),
        HEq f g → ∀ (i : ℕ) (hi1 : i < n) (hi2 : i < m), f ⟨i, hi1⟩ = g ⟨i, hi2⟩ := by
      intro n m hnm f g hfg i hi1 hi2; subst hnm; cases hfg; rfl
    exact hfun u.1.length v.1.length hlen _ _ h' i hi₁ hi₂
  exact Finite.of_injective emb hemb

/-- Admissible sequences with `excess I < n` and `n + I.sum = d`. -/
abbrev AdmSet (n d : ℕ) : Type :=
  { I : List ℕ // IsAdmissible I ∧ excess I < n ∧ n + I.sum = d }

instance instFiniteAdmSet (n d : ℕ) : Finite (AdmSet n d) := by
  haveI : Finite { I : List ℕ // IsAdmissible I ∧ I.sum = d - n } := finite_admissible_sum_eq (d - n)
  let f : AdmSet n d → { I : List ℕ // IsAdmissible I ∧ I.sum = d - n } :=
    fun I => ⟨I.1, I.2.1, by have := I.2.2.2; omega⟩
  refine Finite.of_injective f ?_
  intro I J h
  exact Subtype.ext (congrArg (fun x => x.1) h)

/-- Prepend `[2^(r-1)*d', 2^(r-2)*d', ..., d']` to `I`. -/
private def prependPow : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, I => I
  | r + 1, d', I => (2 ^ r * d') :: prependPow r d' I

private lemma prependPow_sum :
    ∀ r d' I, (prependPow r d' I).sum = (2 ^ r - 1) * d' + I.sum
  | 0, d', I => by simp [prependPow]
  | r + 1, d', I => by
    simp only [prependPow, List.sum_cons, prependPow_sum r d' I]
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    zify [hpow, Nat.one_le_pow (r + 1) 2 (by norm_num)]
    ring

private lemma prependPow_isAdmissible :
    ∀ r d' I, 0 < d' → IsAdmissible I → (∀ a rest, I = a :: rest → 2 * a ≤ d') →
      IsAdmissible (prependPow r d' I)
  | 0, _, _, _, hI, _ => hI
  | 1, d', [], hd', _, _ => by simpa [prependPow] using hd'
  | 1, d', a :: rest, _, hI, hbound => by
    simpa [prependPow] using And.intro (hbound a rest rfl) hI
  | r + 2, d', I, hd', hI, hbound => by
    have ih := prependPow_isAdmissible (r + 1) d' I hd' hI hbound
    change IsAdmissible ((2 ^ (r + 1) * d') :: (2 ^ r * d') :: prependPow r d' I)
    refine ⟨?_, ih⟩
    have : 2 ^ (r + 1) * d' = 2 * (2 ^ r * d') := by ring
    omega

private lemma prependPow_excess (r d' : ℕ) (I : List ℕ) (hr : 1 ≤ r) :
    excess (prependPow r d' I) = d' - I.sum := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [prependPow, excess, List.sum_cons, prependPow_sum r d' I]
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h1 : 2 * (2 ^ r * d') = (2 ^ r * d' + (2 ^ r - 1) * d') + d' := by
      zify [hpow]; ring
    omega

/-- Length of the leading doubling prefix `a_1 = 2 a_2 = ... = 2^(r-1) a_r`. -/
private def doublingPrefixLen : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest => if a = 2 * b then 1 + doublingPrefixLen (b :: rest) else 1

private lemma doublingPrefixLen_pos :
    ∀ {l : List ℕ}, l ≠ [] → 1 ≤ doublingPrefixLen l
  | [], h => (h rfl).elim
  | [_], _ => by simp [doublingPrefixLen]
  | a :: b :: rest, _ => by
    simp only [doublingPrefixLen]
    split_ifs <;> omega

private lemma doublingPrefixLen_prependPow :
    ∀ r d' I, 1 ≤ r → (∀ a rest, I = a :: rest → 2 * a < d') →
      doublingPrefixLen (prependPow r d' I) = r ∧ (prependPow r d' I).drop r = I
  | 0, _, _, hr, _ => by omega
  | 1, d', [], _, _ => by simp [prependPow, doublingPrefixLen]
  | 1, d', a :: rest, _, hstrict => by
    have hlt := hstrict a rest rfl
    have hne : d' ≠ 2 * a := by omega
    simp [prependPow, doublingPrefixLen, hne]
  | r + 2, d', I, _, hstrict => by
    have ⟨hlen, hdrop⟩ := doublingPrefixLen_prependPow (r + 1) d' I (by omega) hstrict
    have heq : 2 ^ (r + 1) * d' = 2 * (2 ^ r * d') := by ring
    constructor
    · change doublingPrefixLen ((2 ^ (r + 1) * d') :: (2 ^ r * d') :: prependPow r d' I) = r + 2
      rw [doublingPrefixLen, if_pos heq]
      change 1 + doublingPrefixLen (prependPow (r + 1) d' I) = r + 2
      omega
    · change ((2 ^ (r + 1) * d') :: prependPow (r + 1) d' I).drop (r + 2) = I
      simpa [List.drop_succ_cons] using hdrop

private lemma eq_prependPow_of_doubling :
    ∀ (l : List ℕ), l ≠ [] → IsAdmissible l →
      ∃ d' : ℕ, 0 < d' ∧
        l = prependPow (doublingPrefixLen l) d' (l.drop (doublingPrefixLen l)) ∧
        (∀ a rest, l.drop (doublingPrefixLen l) = a :: rest → 2 * a < d')
  | [], hne, _ => (hne rfl).elim
  | [a], _, hadm => ⟨a, hadm, by simp [doublingPrefixLen, prependPow], fun _ _ h => nomatch h⟩
  | a :: b :: rest, _, hadm => by
    by_cases heq : a = 2 * b
    · obtain ⟨d', hd', hrep, hstrict⟩ :=
        eq_prependPow_of_doubling (b :: rest) (List.cons_ne_nil _ _) hadm.2
      have hlen : doublingPrefixLen (a :: b :: rest) = 1 + doublingPrefixLen (b :: rest) := by
        simp [doublingPrefixLen, heq]
      have hpos : 1 ≤ doublingPrefixLen (b :: rest) :=
        doublingPrefixLen_pos (List.cons_ne_nil _ _)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : doublingPrefixLen (b :: rest) ≠ 0)
      have hhead : 2 ^ m * d' = b := by
        have hrep' := hrep
        rw [hm] at hrep'
        simp only [prependPow, List.cons.injEq] at hrep'
        exact hrep'.1.symm
      have hpow : 2 ^ (m + 1) * d' = a := by
        calc 2 ^ (m + 1) * d' = 2 * (2 ^ m * d') := by ring
          _ = 2 * b := by rw [hhead]
          _ = a := heq.symm
      refine ⟨d', hd', ?_, ?_⟩
      · rw [hlen, Nat.add_comm, hm]
        change a :: b :: rest =
          (2 ^ (m + 1) * d') :: prependPow (m + 1) d' ((a :: b :: rest).drop (m + 1 + 1))
        rw [hpow]
        congr 1
        simpa [hm, List.drop_succ_cons] using hrep
      · intro x xs hx
        rw [hlen, Nat.add_comm] at hx
        simp only [List.drop_succ_cons] at hx
        exact hstrict x xs hx
    · have hlen : doublingPrefixLen (a :: b :: rest) = 1 := by simp [doublingPrefixLen, heq]
      have ha : 0 < a := isAdmissible_pos hadm a (List.mem_cons_self _ _)
      refine ⟨a, ha, ?_, ?_⟩
      · simp [hlen, prependPow]
      · intro x xs hx
        rw [hlen] at hx
        simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩
        have hab := hadm.1
        omega

private lemma card_admSet_step (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    letI : Fintype (AdmSet (n + 1) d) := Fintype.ofFinite _
    letI : ∀ d', Fintype (AdmSet n d') := fun _ => Fintype.ofFinite _
    Fintype.card (AdmSet (n + 1) d) =
      ∑ r ∈ Finset.range d, if 2 ^ r ∣ (d - 1) then Fintype.card (AdmSet n ((d - 1) / 2 ^ r)) else 0 := by
  classical
  letI : Fintype (AdmSet (n + 1) d) := Fintype.ofFinite _
  letI : ∀ d', Fintype (AdmSet n d') := fun _ => Fintype.ofFinite _
  let R := { r : Fin d // 2 ^ r.1 ∣ (d - 1) }
  let toAdm : (Σ r : R, AdmSet n ((d - 1) / 2 ^ r.1.1)) → AdmSet (n + 1) d :=
    fun ⟨⟨⟨r, _⟩, hdvd⟩, I⟩ =>
    ⟨prependPow r ((d - 1) / 2 ^ r) I.1, by
      have hd_eq : 2 ^ r * ((d - 1) / 2 ^ r) = d - 1 := Nat.mul_div_cancel' hdvd
      have hI_sum : n + I.1.sum = (d - 1) / 2 ^ r := I.2.2.2
      have hI_exc : excess I.1 < n := I.2.2.1
      have hd'_pos : 0 < (d - 1) / 2 ^ r := by omega
      have hstrict : ∀ a rest, I.1 = a :: rest → 2 * a < (d - 1) / 2 ^ r := by
        intro a rest hI
        have h1 := excess_add_sum (hI ▸ I.2.1)
        rw [hI] at hI_exc hI_sum
        omega
      refine ⟨prependPow_isAdmissible r _ I.1 hd'_pos I.2.1 (fun a rest h => (hstrict a rest h).le), ?_, ?_⟩
      · cases r with
        | zero => simp only [prependPow]; omega
        | succ r =>
          rw [prependPow_excess (r + 1) _ I.1 (by omega)]
          omega
      · rw [prependPow_sum]
        have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        have hmul : (2 ^ r - 1) * ((d - 1) / 2 ^ r) + (d - 1) / 2 ^ r =
            2 ^ r * ((d - 1) / 2 ^ r) := by zify [hpow]; ring
        omega⟩
  have hbij : Function.Bijective toAdm := by
    constructor
    · rintro ⟨⟨⟨r₁, hr₁⟩, hdvd₁⟩, I₁⟩ ⟨⟨⟨r₂, hr₂⟩, hdvd₂⟩, I₂⟩ h
      have hval : prependPow r₁ ((d - 1) / 2 ^ r₁) I₁.1 =
          prependPow r₂ ((d - 1) / 2 ^ r₂) I₂.1 := congrArg Subtype.val h
      have h1_exc : excess I₁.1 < n := I₁.2.2.1
      have h1_sum : n + I₁.1.sum = (d - 1) / 2 ^ r₁ := I₁.2.2.2
      have h2_exc : excess I₂.1 < n := I₂.2.2.1
      have h2_sum : n + I₂.1.sum = (d - 1) / 2 ^ r₂ := I₂.2.2.2
      have hr_eq : r₁ = r₂ := by
        cases r₁ with
        | zero =>
          cases r₂ with
          | zero => rfl
          | succ r₂ =>
            have hex2 : excess (prependPow (r₂ + 1) ((d - 1) / 2 ^ (r₂ + 1)) I₂.1) = n := by
              rw [prependPow_excess _ _ _ (by omega)]; omega
            change I₁.1 = prependPow (r₂ + 1) ((d - 1) / 2 ^ (r₂ + 1)) I₂.1 at hval
            rw [hval] at h1_exc; omega
        | succ r₁ =>
          cases r₂ with
          | zero =>
            have hex1 : excess (prependPow (r₁ + 1) ((d - 1) / 2 ^ (r₁ + 1)) I₁.1) = n := by
              rw [prependPow_excess _ _ _ (by omega)]; omega
            change prependPow (r₁ + 1) ((d - 1) / 2 ^ (r₁ + 1)) I₁.1 = I₂.1 at hval
            rw [← hval] at h2_exc; omega
          | succ r₂ =>
            have hs1 : ∀ a rest, I₁.1 = a :: rest → 2 * a < (d - 1) / 2 ^ (r₁ + 1) := by
              intro a rest hI; have := excess_add_sum (hI ▸ I₁.2.1); rw [hI] at h1_exc h1_sum; omega
            have hs2 : ∀ a rest, I₂.1 = a :: rest → 2 * a < (d - 1) / 2 ^ (r₂ + 1) := by
              intro a rest hI; have := excess_add_sum (hI ▸ I₂.2.1); rw [hI] at h2_exc h2_sum; omega
            have hlen1 := (doublingPrefixLen_prependPow (r₁ + 1) _ I₁.1 (by omega) hs1).1
            have hlen2 := (doublingPrefixLen_prependPow (r₂ + 1) _ I₂.1 (by omega) hs2).1
            rw [hval] at hlen1; omega
      subst hr_eq
      have hI : I₁ = I₂ := by
        apply Subtype.ext
        cases r₁ with
        | zero => simpa [prependPow] using hval
        | succ r₁ =>
          have hs1 : ∀ a rest, I₁.1 = a :: rest → 2 * a < (d - 1) / 2 ^ (r₁ + 1) := by
            intro a rest hI; have := excess_add_sum (hI ▸ I₁.2.1); rw [hI] at h1_exc h1_sum; omega
          have hs2 : ∀ a rest, I₂.1 = a :: rest → 2 * a < (d - 1) / 2 ^ (r₁ + 1) := by
            intro a rest hI; have := excess_add_sum (hI ▸ I₂.2.1); rw [hI] at h2_exc h2_sum; omega
          have hd1 := (doublingPrefixLen_prependPow (r₁ + 1) _ I₁.1 (by omega) hs1).2
          have hd2 := (doublingPrefixLen_prependPow (r₁ + 1) _ I₂.1 (by omega) hs2).2
          rw [← hd1, hval, hd2]
      subst hI
      rfl
    · rintro ⟨l, hadm, hex, hsum⟩
      by_cases hex_lt : excess l < n
      · refine ⟨⟨⟨⟨0, by omega⟩, by simp⟩, ⟨l, hadm, hex_lt, by simp; omega⟩⟩, ?_⟩
        apply Subtype.ext; simp [toAdm, prependPow]
      · have hex_eq : excess l = n := by omega
        have hne : l ≠ [] := by rintro rfl; simp [excess] at hex_eq; omega
        obtain ⟨d', hd', hrep, hstrict⟩ := eq_prependPow_of_doubling l hne hadm
        set r := doublingPrefixLen l
        set I := l.drop r
        have hr_pos : 1 ≤ r := doublingPrefixLen_pos hne
        have hI_adm : IsAdmissible I := isAdmissible_drop r hadm
        have hex_I : d' - I.sum = n := by
          have := prependPow_excess r d' I hr_pos
          rw [← hrep] at this; omega
        have hsum_l : l.sum = (2 ^ r - 1) * d' + I.sum := by rw [hrep, prependPow_sum]
        have hI_sum : n + I.sum = d' := by
          have hle : I.sum ≤ d' := by
            cases hI : I with
            | nil => simp
            | cons a rest =>
              have hlt := hstrict a rest hI
              have htail := isAdmissible_tail_sum_lt (hI ▸ hI_adm)
              simp only [List.sum_cons]; omega
          omega
        have hd_eq : 2 ^ r * d' = d - 1 := by
          have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
          have hmul : (2 ^ r - 1) * d' + d' = 2 ^ r * d' := by zify [hpow]; ring
          omega
        have hdvd : 2 ^ r ∣ (d - 1) := ⟨d', hd_eq.symm⟩
        have hdiv : (d - 1) / 2 ^ r = d' := by
          rw [← hd_eq, Nat.mul_div_cancel_left d' (Nat.pos_of_ne_zero (by positivity))]
        have hr_lt : r < d := by
          have h1 : r < 2 ^ r := Nat.lt_two_pow_self
          have h2 : 2 ^ r ≤ 2 ^ r * d' := Nat.le_mul_of_pos_right _ hd'
          omega
        have hexI_lt : excess I < n := by
          cases hI : I with
          | nil => simpa [excess] using hn
          | cons a rest =>
            have h1 := excess_add_sum (hI ▸ hI_adm)
            have h2 := hstrict a rest hI
            rw [hI] at hI_sum; omega
        refine ⟨⟨⟨⟨r, hr_lt⟩, hdvd⟩, ⟨I, hI_adm, hexI_lt, by rw [hdiv]; exact hI_sum⟩⟩, ?_⟩
        apply Subtype.ext
        simp only [toAdm, hdiv]
        exact hrep.symm
  rw [← Fintype.card_congr (Equiv.ofBijective toAdm hbij), Fintype.card_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun r => if 2 ^ r ∣ (d - 1) then Fintype.card (AdmSet n ((d - 1) / 2 ^ r)) else 0) d]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (r : R) _ => r.1) ?_ ?_ ?_ ?_
  · intro r _; simp [r.2]
  · intro r₁ _ r₂ _ h; exact Subtype.ext h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
  · intro r _; rfl

theorem cartanGenCount_eq_card_admSet :
    ∀ n d, 1 ≤ n →
      letI : Fintype (AdmSet n d) := Fintype.ofFinite _
      cartanGenCount n d = Fintype.card (AdmSet n d)
  | 0, _, hn => by omega
  | 1, d, _ => by
    letI : Fintype (AdmSet 1 d) := Fintype.ofFinite _
    by_cases hd : d = 1
    · subst hd
      haveI : Unique (AdmSet 1 1) :=
        { default := ⟨[], trivial, by simp [excess], by simp⟩
          uniq := fun ⟨l, hadm, hex, _⟩ => by
            apply Subtype.ext
            cases l with
            | nil => rfl
            | cons a rest => have := excess_pos hadm; omega }
      simp [cartanGenCount]
    · haveI : IsEmpty (AdmSet 1 d) :=
        ⟨fun ⟨l, hadm, hex, hsum⟩ => by
          cases l with
          | nil => simp at hsum; exact hd hsum.symm
          | cons a rest => have := excess_pos hadm; omega⟩
      simp [cartanGenCount, hd]
  | n + 2, d, _ => by
    letI : Fintype (AdmSet (n + 2) d) := Fintype.ofFinite _
    letI : ∀ d', Fintype (AdmSet (n + 1) d') := fun _ => Fintype.ofFinite _
    simp only [cartanGenCount, cartanStep]
    split_ifs with hlt
    · haveI : IsEmpty (AdmSet (n + 2) d) := ⟨fun ⟨_, _, _, hsum⟩ => by omega⟩
      simp
    · rw [card_admSet_step (n + 1) d (by omega) (by omega)]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · exact cartanGenCount_eq_card_admSet (n + 1) ((d - 1) / 2 ^ r) (by omega)
      · rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount
