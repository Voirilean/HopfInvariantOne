import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

/-!
# Leading Exponent Combinatorics for Admissible Steenrod Sequences

Establishes:
1. Lexicographic linear order `expLexLT` / `expLexLE` on `Fin n → ℕ`.
2. Explicit leading exponent `leadExp n J` for admissible sequences `J` with `excess J ≤ n`,
   together with `monomDeg_leadExp` and `leadExp_injective`.
3. Recursive coefficient function `sqListCoeff` and leading-term theorem `sqListCoeff_leading`.
4. Doubling-prefix `prependPow` with admissibility, excess, and injectivity lemmas.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.AdmCount
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

/-! ### 1. Lexicographic Order on `Fin n → ℕ` -/

def expLexLT {n : ℕ} (e₁ e₂ : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → e₁ j = e₂ j) ∧ e₁ i < e₂ i

def expLexLE {n : ℕ} (e₁ e₂ : Fin n → ℕ) : Prop :=
  e₁ = e₂ ∨ expLexLT e₁ e₂

instance instDecidableRelExpLexLT {n : ℕ} : DecidableRel (expLexLT (n := n)) :=
  fun _ _ => by unfold expLexLT; infer_instance

instance instDecidableRelExpLexLE {n : ℕ} : DecidableRel (expLexLE (n := n)) :=
  fun _ _ => by unfold expLexLE; infer_instance

lemma expLexLT_irrefl {n : ℕ} (e : Fin n → ℕ) : ¬ expLexLT e e := by
  rintro ⟨i, _, hlt⟩; exact Nat.lt_irrefl _ hlt

lemma expLexLT_trans {n : ℕ} {a b c : Fin n → ℕ}
    (hab : expLexLT a b) (hbc : expLexLT b c) : expLexLT a c := by
  rcases hab with ⟨i, hi, hlti⟩
  rcases hbc with ⟨j, hj, hltj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (lt_trans hk hij)), (hj i hij) ▸ hlti⟩
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), lt_trans hlti hltj⟩
  · exact ⟨j, fun k hk => (hi k (lt_trans hk hji)).trans (hj k hk), (hi j hji).symm ▸ hltj⟩

lemma expLexLT_total {n : ℕ} (a b : Fin n → ℕ) :
    a = b ∨ expLexLT a b ∨ expLexLT b a := by
  by_cases h : ∃ i : Fin n, a i ≠ b i
  · classical
    let S : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ b i)
    have hS : S.Nonempty := by
      rcases h with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := S.min' hS
    have hiS : i ∈ S := Finset.min'_mem S hS
    have hne : a i ≠ b i := (Finset.mem_filter.mp hiS).2
    have hlt_eq : ∀ j : Fin n, j < i → a j = b j := by
      intro j hj
      by_contra hne'
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
      have hle : i ≤ j := Finset.min'_le S j hjS
      exact not_lt_of_ge hle hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (Or.inl ⟨i, hlt_eq, hlt⟩)
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hlt_eq j hj).symm, hgt⟩)
  · push_neg at h
    exact Or.inl (funext h)

instance instIsTransExpLexLE {n : ℕ} : IsTrans (Fin n → ℕ) (expLexLE (n := n)) where
  trans _ _ _ hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (expLexLT_trans hab hbc)

instance instIsAntisymmExpLexLE {n : ℕ} : IsAntisymm (Fin n → ℕ) (expLexLE (n := n)) where
  antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact absurd (expLexLT_trans hab hba) (expLexLT_irrefl a)

instance instIsTotalExpLexLE {n : ℕ} : IsTotal (Fin n → ℕ) (expLexLE (n := n)) where
  total a b := by
    rcases expLexLT_total a b with rfl | h | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-! ### 2. Leading Exponent Tuple `leadExp` -/

lemma monomDeg_ite_add_one (n : ℕ) (e : Fin n → ℕ) (s : Finset (Fin n)) :
    monomDeg n (fun i => if i ∈ s then e i + 1 else e i) =
      monomDeg n e + ∑ i ∈ s, 2 ^ (e i) := by
  unfold monomDeg
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)
    (fun i => 2 ^ (if i ∈ s then e i + 1 else e i))]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)
    (fun i => 2 ^ (e i))]
  have h1 : Finset.univ.filter (fun i : Fin n => i ∈ s) = s := by ext i; simp
  rw [h1]
  have h2 : ∑ i ∈ s, 2 ^ (if i ∈ s then e i + 1 else e i) = 2 * ∑ i ∈ s, 2 ^ (e i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => by simp [hi, pow_succ, mul_comm]
  have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ s),
      2 ^ (if i ∈ s then e i + 1 else e i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ s), 2 ^ (e i) :=
    Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  rw [h2, h3]; ring

lemma excess_le_of_cons {a : ℕ} {rest : List ℕ} (h : IsAdmissible (a :: rest)) :
    excess rest ≤ excess (a :: rest) := by
  cases rest with
  | nil => simp [excess]
  | cons b rest' =>
    have hab : 2 * b ≤ a := h.1
    have hlt1 := isAdmissible_tail_sum_lt h
    have hlt2 := isAdmissible_tail_sum_lt h.2
    simp only [excess, List.sum_cons] at hlt1 hlt2 ⊢
    omega

def leadExp (n : ℕ) : List ℕ → (Fin n → ℕ)
  | [] => fun _ => 0
  | a :: rest => fun i =>
      if i.1 < excess (a :: rest) then leadExp n rest i + 1 else leadExp n rest i

lemma leadExp_eq_zero_of_ge_excess (n : ℕ) :
    ∀ {J : List ℕ}, IsAdmissible J → ∀ i : Fin n, excess J ≤ i.1 → leadExp n J i = 0
  | [], _, _, _ => rfl
  | a :: rest, h, i, hi => by
    have hrest : IsAdmissible rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    have hex_le := excess_le_of_cons h
    have hnot : ¬ i.1 < excess (a :: rest) := by omega
    simp only [leadExp, if_neg hnot]
    exact leadExp_eq_zero_of_ge_excess n hrest i (le_trans hex_le hi)

lemma monomDeg_leadExp (n : ℕ) :
    ∀ {J : List ℕ}, IsAdmissible J → excess J ≤ n →
      monomDeg n (leadExp n J) = n + J.sum
  | [], _, _ => by simp [monomDeg, leadExp]
  | a :: rest, h, hex => by
    have hrest : IsAdmissible rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    have hex_le := excess_le_of_cons h
    have ih := monomDeg_leadExp n hrest (le_trans hex_le hex)
    let s₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < excess (a :: rest))
    have hfun : leadExp n (a :: rest) = fun i => if i ∈ s₀ then leadExp n rest i + 1 else leadExp n rest i := by
      ext i; simp [leadExp, s₀]
    have hsplit : monomDeg n (leadExp n (a :: rest)) =
        monomDeg n (leadExp n rest) + ∑ i ∈ s₀, 2 ^ (leadExp n rest i) := by
      rw [hfun]; exact monomDeg_ite_add_one n (leadExp n rest) s₀
    have hzero : ∀ i : Fin n, ¬ i.1 < excess (a :: rest) → leadExp n rest i = 0 :=
      fun i hi => leadExp_eq_zero_of_ge_excess n hrest i (by omega)
    have hge_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < excess (a :: rest)),
        2 ^ (leadExp n rest i) = n - excess (a :: rest) := by
      have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < excess (a :: rest)),
          2 ^ (leadExp n rest i) =
          (Finset.univ.filter (fun i : Fin n => ¬ i.1 < excess (a :: rest))).card := by
        trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < excess (a :: rest)), 1
        · refine Finset.sum_congr rfl fun i hi => by
            rw [hzero i (Finset.mem_filter.mp hi).2]; simp
        · simp
      rw [hconst]
      have hlt_card : s₀.card = excess (a :: rest) := by
        trans (Finset.univ : Finset (Fin (excess (a :: rest)))).card
        · refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ hval
            exact Fin.ext (by simpa using congrArg Fin.val hval)
          · intro j _
            exact ⟨⟨j.1, lt_of_lt_of_le j.2 hex⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · simp
      have htot := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i.1 < excess (a :: rest))
      have huniv : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      change s₀.card + _ = _ at htot
      rw [huniv, hlt_card] at htot
      omega
    have hlt_sum : ∑ i ∈ s₀, 2 ^ (leadExp n rest i) = a := by
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n => i.1 < excess (a :: rest)) (fun i => 2 ^ (leadExp n rest i))
      change (∑ i ∈ s₀, 2 ^ (leadExp n rest i)) + _ = monomDeg n (leadExp n rest) at htot
      rw [ih, hge_sum] at htot
      have hex_eq := excess_add_sum h
      simp only [List.sum_cons] at hex_eq
      omega
    rw [hsplit, ih, hlt_sum]
    simp only [List.sum_cons]; omega

lemma sum_two_pow_leadExp_lt_excess (n : ℕ) {a : ℕ} {rest : List ℕ}
    (h : IsAdmissible (a :: rest)) (hex : excess (a :: rest) ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < excess (a :: rest)),
      2 ^ (leadExp n rest i) = a := by
  have hrest : IsAdmissible rest := by
    cases rest with
    | nil => trivial
    | cons _ _ => exact h.2
  have hex_le := excess_le_of_cons h
  have h1 := monomDeg_leadExp n h hex
  have h2 := monomDeg_leadExp n hrest (le_trans hex_le hex)
  let s₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < excess (a :: rest))
  have hfun : leadExp n (a :: rest) = fun i => if i ∈ s₀ then leadExp n rest i + 1 else leadExp n rest i := by
    ext i; simp [leadExp, s₀]
  have hsplit : monomDeg n (leadExp n (a :: rest)) =
      monomDeg n (leadExp n rest) + ∑ i ∈ s₀, 2 ^ (leadExp n rest i) := by
    rw [hfun]; exact monomDeg_ite_add_one n (leadExp n rest) s₀
  simp only [List.sum_cons] at h1
  change ∑ i ∈ s₀, 2 ^ (leadExp n rest i) = a
  omega

lemma leadExp_injective (n : ℕ) :
    ∀ {J₁ J₂ : List ℕ}, IsAdmissible J₁ → excess J₁ ≤ n →
      IsAdmissible J₂ → excess J₂ ≤ n → leadExp n J₁ = leadExp n J₂ → J₁ = J₂
  | [], [], _, _, _, _, _ => rfl
  | [], a :: rest, _, _, h2, hex2, heq => by
    have hpos : 0 < excess (a :: rest) := excess_pos h2
    have h0 := congrFun heq ⟨0, lt_of_lt_of_le hpos hex2⟩
    simp [leadExp, hpos] at h0
  | a :: rest, [], h1, hex1, _, _, heq => by
    have hpos : 0 < excess (a :: rest) := excess_pos h1
    have h0 := congrFun heq ⟨0, lt_of_lt_of_le hpos hex1⟩
    simp [leadExp, hpos] at h0
  | a₁ :: r₁, a₂ :: r₂, h1, hex1, h2, hex2, heq => by
    have hr1 : IsAdmissible r₁ := by cases r₁ with | nil => trivial | cons _ _ => exact h1.2
    have hr2 : IsAdmissible r₂ := by cases r₂ with | nil => trivial | cons _ _ => exact h2.2
    have hpos_iff : ∀ (a : ℕ) (r : List ℕ) (h : IsAdmissible (a :: r)) (i : Fin n),
        0 < leadExp n (a :: r) i ↔ i.1 < excess (a :: r) := by
      intro a r h i
      by_cases hi : i.1 < excess (a :: r)
      · simp [leadExp, hi]
      · simp only [leadExp, if_neg hi, iff_false]
        have hr : IsAdmissible r := by cases r with | nil => trivial | cons _ _ => exact h.2
        have h0 := leadExp_eq_zero_of_ge_excess n hr i (le_trans (excess_le_of_cons h) (by omega))
        omega
    have hex_eq : excess (a₁ :: r₁) = excess (a₂ :: r₂) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let i : Fin n := ⟨excess (a₁ :: r₁), lt_of_lt_of_le hlt hex2⟩
        have h10 : ¬ 0 < leadExp n (a₁ :: r₁) i := by
          rw [hpos_iff a₁ r₁ h1 i]; exact Nat.lt_irrefl _
        have h20 : 0 < leadExp n (a₂ :: r₂) i := (hpos_iff a₂ r₂ h2 i).mpr hlt
        rw [heq] at h10; exact h10 h20
      · let i : Fin n := ⟨excess (a₂ :: r₂), lt_of_lt_of_le hgt hex1⟩
        have h20 : ¬ 0 < leadExp n (a₂ :: r₂) i := by
          rw [hpos_iff a₂ r₂ h2 i]; exact Nat.lt_irrefl _
        have h10 : 0 < leadExp n (a₁ :: r₁) i := (hpos_iff a₁ r₁ h1 i).mpr hgt
        rw [heq] at h10; exact h20 h10
    have hpred : leadExp n r₁ = leadExp n r₂ := by
      ext i
      have hi := congrFun heq i
      by_cases hlt : i.1 < excess (a₁ :: r₁)
      · have hlt2 : i.1 < excess (a₂ :: r₂) := hex_eq ▸ hlt
        simp only [leadExp, if_pos hlt, if_pos hlt2] at hi
        omega
      · have hlt2 : ¬ i.1 < excess (a₂ :: r₂) := hex_eq ▸ hlt
        simp only [leadExp, if_neg hlt, if_neg hlt2] at hi
        exact hi
    have hr_eq : r₁ = r₂ :=
      leadExp_injective n hr1 (le_trans (excess_le_of_cons h1) hex1)
        hr2 (le_trans (excess_le_of_cons h2) hex2) hpred
    subst hr_eq
    have ha1 := excess_add_sum h1
    have ha2 := excess_add_sum h2
    simp only [List.sum_cons] at ha1 ha2
    have ha_eq : a₁ = a₂ := by omega
    subst ha_eq; rfl

/-! ### 3. Coefficient Function `sqListCoeff` and Leading Term Theorem -/

def sqListCoeff (n : ℕ) : List ℕ → (Fin n → ℕ) → ZMod 2
  | [], e => if e = fun _ => 0 then 1 else 0
  | a :: rest, e =>
      ∑ s : Finset (Fin n),
        if (∀ i ∈ s, 1 ≤ e i) ∧ ∑ i ∈ s, 2 ^ (e i - 1) = a then
          sqListCoeff n rest (fun i => if i ∈ s then e i - 1 else e i)
        else 0

lemma sqListCoeff_leading (n : ℕ) :
    ∀ {J : List ℕ}, IsAdmissible J → excess J ≤ n →
      sqListCoeff n J (leadExp n J) = 1 ∧
        ∀ e : Fin n → ℕ, sqListCoeff n J e ≠ 0 → expLexLE e (leadExp n J)
  | [], _, _ => by
    refine ⟨by simp [sqListCoeff, leadExp], fun e he => ?_⟩
    by_cases h0 : e = fun _ => 0
    · exact Or.inl h0
    · simp [sqListCoeff, h0] at he
  | a :: rest, h, hex => by
    have hrest : IsAdmissible rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    have hex_le := excess_le_of_cons h
    obtain ⟨ih_one, ih_le⟩ := sqListCoeff_leading n hrest (le_trans hex_le hex)
    let k := excess (a :: rest)
    let s₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k)
    have hs₀_sum : ∑ i ∈ s₀, 2 ^ (leadExp n rest i) = a :=
      sum_two_pow_leadExp_lt_excess n h hex
    have hstep : ∀ (e : Fin n → ℕ) (s : Finset (Fin n)),
        (∀ i ∈ s, 1 ≤ e i) →
        (∑ i ∈ s, 2 ^ (e i - 1) = a) →
        sqListCoeff n rest (fun i => if i ∈ s then e i - 1 else e i) ≠ 0 →
        expLexLE e (leadExp n (a :: rest)) ∧
          (e = leadExp n (a :: rest) → s = s₀) := by
      intro e s hs1 hsum hne
      let d : Fin n → ℕ := fun i => if i ∈ s then e i - 1 else e i
      have hd_le : expLexLE d (leadExp n rest) := ih_le d hne
      have hge_imp : expLexLE (leadExp n (a :: rest)) e →
          ∀ (m : ℕ) (hm : m < n),
            d ⟨m, hm⟩ = leadExp n rest ⟨m, hm⟩ ∧
            ((⟨m, hm⟩ : Fin n) ∈ s ↔ m < k) ∧
            e ⟨m, hm⟩ = leadExp n (a :: rest) ⟨m, hm⟩ := by
        intro hge m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm
          let i : Fin n := ⟨m, hm⟩
          have hprev_d : ∀ j : Fin n, j < i → d j = leadExp n rest j :=
            fun j hj => (ihm j.1 hj j.2).1
          have hprev_e : ∀ j : Fin n, j < i → e j = leadExp n (a :: rest) j :=
            fun j hj => (ihm j.1 hj j.2).2.2
          have hdi_le : d i ≤ leadExp n rest i := by
            rcases hd_le with hdeq | ⟨j, hj, hlt⟩
            · exact le_of_eq (congrFun hdeq i)
            · rcases lt_trichotomy j i with hji | rfl | hij
              · exact absurd (hprev_d j hji) (ne_of_lt hlt)
              · exact le_of_lt hlt
              · exact le_of_eq (hj i hij)
          have hei_ge : leadExp n (a :: rest) i ≤ e i := by
            rcases hge with heeq | ⟨j, hj, hlt⟩
            · exact le_of_eq (congrFun heeq i)
            · rcases lt_trichotomy j i with hji | rfl | hij
              · exact absurd (hprev_e j hji).symm (ne_of_lt hlt)
              · exact le_of_lt hlt
              · exact le_of_eq (hj i hij)
          by_cases hmk : m < k
          · have he0 : leadExp n (a :: rest) i = leadExp n rest i + 1 := by
              simp [leadExp, k, i, hmk]
            have hei_le : e i ≤ d i + 1 := by
              by_cases his : i ∈ s
              · have := hs1 i his; simp only [d, if_pos his]; omega
              · simp only [d, if_neg his]; omega
            have hdeq : d i = leadExp n rest i := by omega
            have heeq : e i = leadExp n (a :: rest) i := by omega
            have his : i ∈ s := by
              by_contra hnot
              have : d i = e i := by simp [d, hnot]
              omega
            exact ⟨hdeq, ⟨fun _ => hmk, fun _ => his⟩, heeq⟩
          · have hs0_sub : s₀ ⊆ s := by
              intro j hj
              have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
              have hjm : j.1 < m := by omega
              exact (ihm j.1 hjm j.2).2.1.mpr hjk
            have hsum_s0 : ∑ j ∈ s₀, 2 ^ (e j - 1) = a := by
              rw [← hs₀_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
              have hjm : j.1 < m := by omega
              have hjs : j ∈ s := hs0_sub hj
              have hdj : d j = leadExp n rest j := (ihm j.1 hjm j.2).1
              have hdj' : e j - 1 = leadExp n rest j := by simpa [d, hjs] using hdj
              rw [hdj']
            have hnot_s : i ∉ s := by
              intro his
              have hi_not_s0 : i ∉ s₀ := by simp [s₀, i, hmk]
              have hle_sum : ∑ j ∈ insert i s₀, 2 ^ (e j - 1) ≤ ∑ j ∈ s, 2 ^ (e j - 1) :=
                Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨his, hs0_sub⟩)
              rw [Finset.sum_insert hi_not_s0, hsum_s0, hsum] at hle_sum
              have hpos : 0 < 2 ^ (e i - 1) := Nat.two_pow_pos _
              omega
            have he0 : leadExp n (a :: rest) i = leadExp n rest i := by
              simp [leadExp, k, i, hmk]
            have hei_eq_d : e i = d i := by simp [d, hnot_s]
            have hdeq : d i = leadExp n rest i := by omega
            have heeq : e i = leadExp n (a :: rest) i := by omega
            exact ⟨hdeq, ⟨fun h => absurd h hnot_s, fun h => absurd h hmk⟩, heeq⟩
      refine ⟨?_, ?_⟩
      · rcases expLexLT_total e (leadExp n (a :: rest)) with heq | hlt | hgt
        · exact Or.inl heq
        · exact Or.inr hlt
        · have hall := hge_imp (Or.inr hgt)
          exact Or.inl (funext fun i => (hall i.1 i.2).2.2)
      · intro heq
        have hall := hge_imp (Or.inl heq.symm)
        ext i
        simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hall i.1 i.2).2.1
    constructor
    · unfold sqListCoeff
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
      have hother : ∑ s ∈ Finset.univ.erase s₀,
          (if (∀ i ∈ s, 1 ≤ leadExp n (a :: rest) i) ∧
              ∑ i ∈ s, 2 ^ (leadExp n (a :: rest) i - 1) = a then
            sqListCoeff n rest (fun i => if i ∈ s then leadExp n (a :: rest) i - 1 else leadExp n (a :: rest) i)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        have hne_s0 : s ≠ s₀ := (Finset.mem_erase.mp hs).1
        split_ifs with hcond
        · by_contra hnz
          exact hne_s0 ((hstep (leadExp n (a :: rest)) s hcond.1 hcond.2 hnz).2 rfl)
        · rfl
      rw [hother, add_zero]
      have hs0_cond : (∀ i ∈ s₀, 1 ≤ leadExp n (a :: rest) i) ∧
          ∑ i ∈ s₀, 2 ^ (leadExp n (a :: rest) i - 1) = a := by
        refine ⟨fun i hi => ?_, ?_⟩
        · have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
          simp [leadExp, k, hlt]
        · have hsum_eq : ∑ i ∈ s₀, 2 ^ (leadExp n (a :: rest) i - 1) =
              ∑ i ∈ s₀, 2 ^ (leadExp n rest i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
            simp [leadExp, k, hlt]
          rw [hsum_eq, hs₀_sum]
      rw [if_pos hs0_cond]
      have hfun : (fun i : Fin n => if i ∈ s₀ then leadExp n (a :: rest) i - 1 else leadExp n (a :: rest) i) =
          leadExp n rest := by
        ext i
        by_cases hlt : i.1 < k
        · have hi : i ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
          simp [leadExp, k, hlt, hi]
        · have hi : i ∉ s₀ := by simp [s₀, hlt]
          simp [leadExp, k, hlt, hi]
      rw [hfun, ih_one]
    · intro e he
      unfold sqListCoeff at he
      obtain ⟨s, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      split_ifs at hne with hcond
      · exact (hstep e s hcond.1 hcond.2 hne).1
      · exact absurd rfl hne

/-! ### 4. Doubling Prefix `prependPow` -/

def prependPow : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, I => I
  | r + 1, d, I => (2 ^ r * d) :: prependPow r d I

lemma prependPow_sum : ∀ r d I, (prependPow r d I).sum = (2 ^ r - 1) * d + I.sum
  | 0, _, _ => by simp [prependPow]
  | r + 1, d, I => by
    simp only [prependPow, List.sum_cons, prependPow_sum r d I]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by norm_num)
    zify [h1, h2]; ring

lemma prependPow_isAdmissible {n d : ℕ} {I : List ℕ}
    (hn : 1 ≤ n) (hI : IsAdmissible I) (hex : excess I < n) (hsum : n + I.sum = d) :
    ∀ r : ℕ, IsAdmissible (prependPow r d I)
  | 0 => hI
  | 1 => by
    cases I with
    | nil => change 0 < 2 ^ 0 * d; omega
    | cons a rest =>
      change 2 * a ≤ 2 ^ 0 * d ∧ IsAdmissible (a :: rest)
      have h1 := excess_add_sum hI
      exact ⟨by omega, hI⟩
  | r + 2 => by
    have ih := prependPow_isAdmissible hn hI hex hsum (r + 1)
    change 2 * (2 ^ r * d) ≤ 2 ^ (r + 1) * d ∧ IsAdmissible (prependPow (r + 1) d I)
    exact ⟨le_of_eq (by ring), ih⟩

lemma prependPow_excess_eq {n d : ℕ} {I : List ℕ} (hsum : n + I.sum = d) :
    ∀ {r : ℕ}, 1 ≤ r → excess (prependPow r d I) = n
  | 0, hr => by omega
  | r + 1, _ => by
    simp only [prependPow, excess, List.sum_cons, prependPow_sum r d I]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h2 : 2 * (2 ^ r * d) = (2 ^ r * d + (2 ^ r - 1) * d) + d := by zify [h1]; ring
    omega

lemma prependPow_excess_le {n d : ℕ} {I : List ℕ}
    (hex : excess I < n) (hsum : n + I.sum = d) (r : ℕ) :
    excess (prependPow r d I) ≤ n := by
  cases r with
  | zero => exact le_of_lt hex
  | succ r => rw [prependPow_excess_eq hsum (Nat.succ_pos r)]

lemma prependPow_injective {n : ℕ} :
    ∀ {r₁ r₂ d₁ d₂ : ℕ} {I₁ I₂ : List ℕ},
      excess I₁ < n → n + I₁.sum = d₁ →
      excess I₂ < n → n + I₂.sum = d₂ →
      prependPow r₁ d₁ I₁ = prependPow r₂ d₂ I₂ →
      r₁ = r₂ ∧ d₁ = d₂ ∧ I₁ = I₂
  | 0, 0, _, _, _, _, _, hsum1, _, hsum2, heq => by
    simp only [prependPow] at heq
    subst heq; exact ⟨rfl, by omega, rfl⟩
  | 0, r₂ + 1, _, _, _, _, hex1, _, _, hsum2, heq => by
    have h1 := congrArg excess heq
    rw [prependPow_excess_eq hsum2 (Nat.succ_pos r₂)] at h1
    simp only [prependPow] at h1; omega
  | r₁ + 1, 0, _, _, _, _, _, hsum1, hex2, _, heq => by
    have h1 := congrArg excess heq
    rw [prependPow_excess_eq hsum1 (Nat.succ_pos r₁)] at h1
    simp only [prependPow] at h1; omega
  | r₁ + 1, r₂ + 1, d₁, d₂, I₁, I₂, hex1, hsum1, hex2, hsum2, heq => by
    simp only [prependPow, List.cons.injEq] at heq
    obtain ⟨hr, hd, hI⟩ := prependPow_injective hex1 hsum1 hex2 hsum2 heq.2
    exact ⟨congrArg Nat.succ hr, hd, hI⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp
