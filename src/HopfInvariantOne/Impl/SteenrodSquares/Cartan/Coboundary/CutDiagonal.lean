import HopfInvariantOne.Specs.CartanWordChains
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

open HopfInvariantOne.Specs.CartanWordChains
open scoped BigOperators

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

noncomputable section

attribute [local instance] Classical.propDecidable

private def PairCut {M : ℕ} (A B : Finset (Fin M)) : Prop :=
  (∀ x ∈ A, ∀ y ∈ B, x ≤ y) ∧ (A ∩ B).Nonempty

private lemma pairCut_iff_max_min {M : ℕ} {A B : Finset (Fin M)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    PairCut A B ↔ A.max' hA = B.min' hB := by
  constructor
  · rintro ⟨hord, hInt⟩
    apply le_antisymm
    · refine Finset.max'_le A hA (B.min' hB) ?_
      intro y hy
      exact hord y hy (B.min' hB) (Finset.min'_mem B hB)
    · obtain ⟨z, hz⟩ := hInt
      rw [Finset.mem_inter] at hz
      exact le_trans (Finset.min'_le B z hz.2) (Finset.le_max' A z hz.1)
  · intro hEq
    constructor
    · intro x hx y hy
      have h1 : x ≤ A.max' hA := Finset.le_max' A x hx
      have h2 : B.min' hB ≤ y := Finset.min'_le B y hy
      rw [hEq] at h1
      exact le_trans h1 h2
    · refine ⟨A.max' hA, ?_⟩
      rw [Finset.mem_inter]
      exact ⟨Finset.max'_mem A hA, hEq ▸ Finset.min'_mem B hB⟩

private lemma isCutTuple_iff_max_min {L M : ℕ} (S : Fin L → Finset (Fin M)) :
    IsCutTuple S ↔
      (∀ i, (S i).Nonempty) ∧
        ∀ i j : Fin L, i.val + 1 = j.val →
          ∀ (hi : (S i).Nonempty) (hj : (S j).Nonempty),
            (S i).max' hi = (S j).min' hj := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i j hij hi hj
    exact (pairCut_iff_max_min hi hj).mp ⟨h.2.1 i j hij, h.2.2 i j hij⟩
  · rintro ⟨hne, hm⟩
    refine ⟨hne, ?_, ?_⟩
    · intro i j hij x hx y hy
      exact ((pairCut_iff_max_min (hne i) (hne j)).mpr (hm i j hij (hne i) (hne j))).1 x hx y hy
    · intro i j hij
      exact ((pairCut_iff_max_min (hne i) (hne j)).mpr (hm i j hij (hne i) (hne j))).2

private lemma isCutTuple_two_iff (S : Fin 2 → Finset (Fin M)) :
    IsCutTuple S ↔ (S 0).Nonempty ∧ (S 1).Nonempty ∧ PairCut (S 0) (S 1) := by
  rw [isCutTuple_iff_max_min]
  constructor
  · rintro ⟨hne, hm⟩
    refine ⟨hne 0, hne 1, (pairCut_iff_max_min (hne 0) (hne 1)).mpr ?_⟩
    exact hm 0 1 (by norm_num) (hne 0) (hne 1)
  · rintro ⟨h0, h1, hpc⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j hij hi hj
      fin_cases i <;> fin_cases j
      · simp at hij
      · exact (pairCut_iff_max_min h0 h1).mp hpc
      · simp at hij
      · simp at hij

private lemma min'_union_eq_left {M : ℕ} {A B : Finset (Fin M)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : A.max' hA = B.min' hB) :
    (A ∪ B).min' (hA.mono Finset.subset_union_left) = A.min' hA := by
  have hle : A.min' hA ≤ B.min' hB := by
    rw [← h]
    exact Finset.min'_le A (A.max' hA) (Finset.max'_mem A hA)
  apply le_antisymm
  · exact Finset.min'_le (A ∪ B) (A.min' hA)
      (Finset.mem_union_left B (Finset.min'_mem A hA))
  · have hmem := Finset.min'_mem (A ∪ B) (hA.mono Finset.subset_union_left)
    rcases Finset.mem_union.mp hmem with hA' | hB'
    · exact Finset.min'_le A _ hA'
    · exact hle.trans (Finset.min'_le B _ hB')

private lemma max'_union_eq_right {M : ℕ} {A B : Finset (Fin M)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : A.max' hA = B.min' hB) :
    (A ∪ B).max' (hA.mono Finset.subset_union_left) = B.max' hB := by
  have hle : A.max' hA ≤ B.max' hB := by
    rw [h]
    exact Finset.le_max' B (B.min' hB) (Finset.min'_mem B hB)
  apply le_antisymm
  · have hmem := Finset.max'_mem (A ∪ B) (hA.mono Finset.subset_union_left)
    rcases Finset.mem_union.mp hmem with hA' | hB'
    · exact (Finset.le_max' A _ hA').trans hle
    · exact Finset.le_max' B _ hB'
  · exact Finset.le_max' (A ∪ B) (B.max' hB)
      (Finset.mem_union_right A (Finset.max'_mem B hB))

private lemma pairCut_nonempty_left {M : ℕ} {A B : Finset (Fin M)} (h : PairCut A B) :
    A.Nonempty := by
  obtain ⟨z, hz⟩ := h.2
  exact ⟨z, (Finset.mem_inter.mp hz).1⟩

private lemma pairCut_nonempty_right {M : ℕ} {A B : Finset (Fin M)} (h : PairCut A B) :
    B.Nonempty := by
  obtain ⟨z, hz⟩ := h.2
  exact ⟨z, (Finset.mem_inter.mp hz).2⟩

private lemma isCutTuple_snoc_snoc_iff {n M : ℕ}
    (P : Fin n → Finset (Fin M)) (A B : Finset (Fin M)) :
    IsCutTuple (Fin.snoc (Fin.snoc P A) B) ↔
      IsCutTuple (Fin.snoc P (A ∪ B)) ∧ PairCut A B := by
  rw [isCutTuple_iff_max_min, isCutTuple_iff_max_min]
  constructor
  · rintro ⟨hne, hm⟩
    have hA : A.Nonempty := by
      have := hne (Fin.castSucc (Fin.last n))
      simpa using this
    have hB : B.Nonempty := by
      have := hne (Fin.last (n + 1))
      simpa using this
    have hpcAB : PairCut A B := by
      refine (pairCut_iff_max_min hA hB).mpr ?_
      have h := hm (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) (by simp) ?_ ?_
      · simpa using h
      · simpa using hA
      · simpa using hB
    have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    refine ⟨⟨?_, ?_⟩, hpcAB⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hAB
      · intro k
        have := hne (k.castSucc.castSucc)
        simpa using this
    · intro i j hij hi hj
      by_cases hjn : j.val = n
      · have hn : 0 < n := by omega
        have hj_eq : j = Fin.last n := Fin.ext hjn
        let k : Fin n := ⟨n - 1, by omega⟩
        have hi_eq : i = k.castSucc := by
          apply Fin.ext
          simp [k]
          omega
        simp only [hj_eq, hi_eq] at hij hi hj ⊢
        have hkne : (P k).Nonempty := by
          have := hne (k.castSucc.castSucc); simpa using this
        have hmaxA : A.max' hA = B.min' hB := (pairCut_iff_max_min hA hB).mp hpcAB
        have hminu := min'_union_eq_left hA hB hmaxA
        have hmk := hm (k.castSucc.castSucc) (Fin.castSucc (Fin.last n))
          (by simp [k]; omega) (by simpa using hkne) (by simpa using hA)
        have h1 : (P k).max' hkne = A.min' hA := by
          simpa using hmk
        have hgoal : (P k).max' hkne = (A ∪ B).min' (hA.mono Finset.subset_union_left) := by
          rw [hminu]; exact h1
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using hgoal
      · let j' : Fin n := ⟨j.val, by omega⟩
        have hj_eq : j = j'.castSucc := by apply Fin.ext; simp [j']
        let i' : Fin n := ⟨i.val, by omega⟩
        have hi_eq : i = i'.castSucc := by apply Fin.ext; simp [i']
        simp only [hj_eq, hi_eq] at hij hi hj ⊢
        have hmS := hm (i'.castSucc.castSucc) (j'.castSucc.castSucc)
          (by simpa [i', j'] using hij)
          (by simpa using hne (i'.castSucc.castSucc))
          (by simpa using hne (j'.castSucc.castSucc))
        simpa [Fin.snoc_castSucc] using hmS
  · rintro ⟨⟨hneU, hmU⟩, hpcAB⟩
    have hA : A.Nonempty := pairCut_nonempty_left hpcAB
    have hB : B.Nonempty := pairCut_nonempty_right hpcAB
    have hmaxA : A.max' hA = B.min' hB := (pairCut_iff_max_min hA hB).mp hpcAB
    have hminu : (A ∪ B).min' (hA.mono Finset.subset_union_left) = A.min' hA :=
      min'_union_eq_left hA hB hmaxA
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hB
      · intro i'
        refine Fin.lastCases ?_ ?_ i'
        · simpa using hA
        · intro i''
          have := hneU i''
          simpa using this
    · intro i j hij hi hj
      by_cases hjn1 : j.val = n + 1
      · have hj_eq : j = Fin.last (n + 1) := Fin.ext hjn1
        have hi_eq : i = Fin.castSucc (Fin.last n) := by
          apply Fin.ext; simp; omega
        simp only [hj_eq, hi_eq] at hij hi hj ⊢
        have hAB' := (pairCut_iff_max_min hA hB).mp hpcAB
        simpa using hAB'
      · by_cases hjn : j.val = n
        · have hn : 0 < n := by omega
          have hj_eq : j = Fin.castSucc (Fin.last n) := by
            apply Fin.ext; simp; omega
          let k : Fin n := ⟨n - 1, by omega⟩
          have hi_eq : i = k.castSucc.castSucc := by
            apply Fin.ext; simp [k]; omega
          simp only [hj_eq, hi_eq] at hij hi hj ⊢
          have hmk := hmU k.castSucc (Fin.last n) (by simp [k]; omega)
            (by simpa using hneU k.castSucc)
            (by simpa using hneU (Fin.last n))
          have hmk' : (P k).max' (by simpa using hi) = A.min' hA := by
            have h1 := hmk
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
            rw [hminu] at h1
            exact h1
          simpa [Fin.snoc_castSucc, Fin.snoc_last] using hmk'
        · let j' : Fin n := ⟨j.val, by omega⟩
          have hj_eq : j = j'.castSucc.castSucc := by apply Fin.ext; simp [j']
          let i' : Fin n := ⟨i.val, by omega⟩
          have hi_eq : i = i'.castSucc.castSucc := by apply Fin.ext; simp [i']
          simp only [hj_eq, hi_eq] at hij hi hj ⊢
          have hmS := hmU i'.castSucc j'.castSucc
            (by simpa [i', j'] using hij)
            (by simpa using hneU i'.castSucc)
            (by simpa using hneU j'.castSucc)
          simpa [Fin.snoc_castSucc] using hmS

/-- The 2-tuple with entries `A` and `B`. -/
private def PairTuple {α : Type} (A B : α) : Fin 2 → α := fun i => if i = 0 then A else B

private lemma pairTuple_zero {α : Type} (A B : α) : PairTuple A B 0 = A := by simp [PairTuple]

private lemma pairTuple_one {α : Type} (A B : α) : PairTuple A B 1 = B := by simp [PairTuple]

private lemma update_pairTuple_zero {α : Type} (A B Y : α) :
    Function.update (PairTuple A B) 0 Y = PairTuple Y B := by
  funext i
  fin_cases i <;> simp [PairTuple, Function.update]

private lemma update_pairTuple_one {α : Type} (A B Y : α) :
    Function.update (PairTuple A B) 1 Y = PairTuple A Y := by
  funext i
  fin_cases i <;> simp [PairTuple, Function.update]

private lemma biUnion_pairTuple {M : ℕ} (A B : Finset (Fin M)) :
    Finset.univ.biUnion (PairTuple A B) = A ∪ B := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, PairTuple]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left; simpa using hi
    · right; simpa using hi
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

private lemma isCutTuple_pairTuple {M : ℕ} (A B : Finset (Fin M)) :
    IsCutTuple (PairTuple A B) ↔ A.Nonempty ∧ B.Nonempty ∧ PairCut A B := by
  have := isCutTuple_two_iff (PairTuple A B)
  simpa [PairTuple] using this

private lemma cutDiag_two_pair {M : ℕ} (c : Chain M) (A B : Finset (Fin M)) :
    cutDiag 2 M c (PairTuple A B) =
      if A.Nonempty ∧ B.Nonempty ∧ PairCut A B then c (A ∪ B) else 0 := by
  rw [cutDiag]
  have hiff := isCutTuple_pairTuple A B
  have hunion := biUnion_pairTuple A B
  simp only [hiff, hunion]

private lemma dTensor_two_pair {M : ℕ} (w : TChain 2 M) (A B : Finset (Fin M)) :
    dTensor 2 M w (PairTuple A B) =
      (if A = ∅ then 0
        else ∑ x : Fin M, if x ∈ A then 0
          else w (Function.update (PairTuple A B) 0 (insert x A))) +
      (if B = ∅ then 0
        else ∑ x : Fin M, if x ∈ B then 0
          else w (Function.update (PairTuple A B) 1 (insert x B))) := by
  rw [dTensor, Fin.sum_univ_two]
  simp [PairTuple]

private lemma insert_union_eq_union_insert {α : Type} [DecidableEq α]
    (x : α) (A B : Finset α) :
    (insert x A) ∪ B = (A ∪ B) ∪ {x} := by
  ext y
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma union_insert_eq_union_insert {α : Type} [DecidableEq α]
    (x : α) (A B : Finset α) :
    A ∪ insert x B = (A ∪ B) ∪ {x} := by
  ext y
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma insert_eq_union_singleton {α : Type} [DecidableEq α]
    (x : α) (A : Finset α) : insert x A = A ∪ {x} := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

private lemma union_singleton_eq_self {α : Type} [DecidableEq α]
    {x : α} {A : Finset α} (h : x ∈ A) : A ∪ {x} = A := by
  ext y
  simp only [Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro (hy | rfl); exact hy; exact h
  · exact Or.inl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc x + x = (2 : ZMod 2) * x := by ring
    _ = 0 := by rw [h2, zero_mul]


private lemma max'_insert_eq {α : Type} [LinearOrder α] [DecidableEq α]
    (x : α) (A : Finset α) (hA : A.Nonempty) :
    (insert x A).max' (Finset.insert_nonempty x A) = max x (A.max' hA) := by
  apply le_antisymm
  · refine Finset.max'_le (insert x A) (Finset.insert_nonempty x A) (max x (A.max' hA)) ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with hxy | hyA
    · rw [hxy]; exact le_max_left x (A.max' hA)
    · exact (Finset.le_max' A y hyA).trans (le_max_right x (A.max' hA))
  · rw [max_le_iff]
    constructor
    · exact Finset.le_max' (insert x A) x (Finset.mem_insert_self x A)
    · refine Finset.le_max' (insert x A) (A.max' hA) ?_
      exact Finset.mem_insert_of_mem (Finset.max'_mem A hA)

private lemma min'_insert_eq {α : Type} [LinearOrder α] [DecidableEq α]
    (x : α) (A : Finset α) (hA : A.Nonempty) :
    (insert x A).min' (Finset.insert_nonempty x A) = min x (A.min' hA) := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · exact Finset.min'_le (insert x A) x (Finset.mem_insert_self x A)
    · refine Finset.min'_le (insert x A) (A.min' hA) ?_
      exact Finset.mem_insert_of_mem (Finset.min'_mem A hA)
  · rw [min_le_iff]
    rcases Finset.mem_insert.mp (Finset.min'_mem (insert x A) (Finset.insert_nonempty x A)) with hx | hA'
    · left
      exact le_of_eq hx.symm
    · right
      exact Finset.min'_le A _ hA'

private lemma cutDiag_two_update_zero {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (hA : A.Nonempty) (hB : B.Nonempty) (x : Fin M) :
    cutDiag 2 M c (Function.update (PairTuple A B) 0 (insert x A)) =
      if max x (A.max' hA) = B.min' hB then c ((A ∪ B) ∪ {x}) else 0 := by
  rw [update_pairTuple_zero, cutDiag_two_pair]
  have hins : (insert x A).Nonempty := Finset.insert_nonempty x A
  have hmax : (insert x A).max' hins = max x (A.max' hA) := by
    simpa using max'_insert_eq x A hA
  have hpc : PairCut (insert x A) B ↔ max x (A.max' hA) = B.min' hB := by
    rw [pairCut_iff_max_min hins hB, hmax]
  simp only [hins, hB, true_and, hpc, insert_union_eq_union_insert]

private lemma cutDiag_two_update_one {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (hA : A.Nonempty) (hB : B.Nonempty) (x : Fin M) :
    cutDiag 2 M c (Function.update (PairTuple A B) 1 (insert x B)) =
      if A.max' hA = min x (B.min' hB) then c ((A ∪ B) ∪ {x}) else 0 := by
  rw [update_pairTuple_one, cutDiag_two_pair]
  have hins : (insert x B).Nonempty := Finset.insert_nonempty x B
  have hmin : (insert x B).min' hins = min x (B.min' hB) := by
    simpa using min'_insert_eq x B hB
  have hpc : PairCut A (insert x B) ↔ A.max' hA = min x (B.min' hB) := by
    rw [pairCut_iff_max_min hA hins, hmin]
  simp only [hA, hins, true_and, hpc, union_insert_eq_union_insert]

private lemma cut_two_pointwise_eq {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (a b : Fin M) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : a = A.max' hA) (hb : b = B.min' hB) (hab : a = b) (x : Fin M) :
    (if x ∈ A then 0
        else if max x a = b then c ((A ∪ B) ∪ {x}) else 0) +
      (if x ∈ B then 0
        else if a = min x b then c ((A ∪ B) ∪ {x}) else 0) =
      if x ∈ A ∪ B then 0 else c ((A ∪ B) ∪ {x}) := by
  have ha_mem : a ∈ A := by rw [ha]; exact Finset.max'_mem A hA
  have hb_mem : b ∈ B := by rw [hb]; exact Finset.min'_mem B hB
  have ha_upper : ∀ y ∈ A, y ≤ a := by
    intro y hy; rw [ha]; exact Finset.le_max' A y hy
  have hb_lower : ∀ y ∈ B, b ≤ y := by
    intro y hy; rw [hb]; exact Finset.min'_le B y hy
  rw [← hab] at hb_mem hb_lower ⊢
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · simp [hxA, hxB]
    · have hxle : x ≤ a := ha_upper x hxA
      have hxne : x ≠ a := by
        intro h; exact hxB (h.symm ▸ hb_mem)
      have hmin : min x a = x := min_eq_left hxle
      have hcond : ¬ a = min x a := by
        rw [hmin]; exact fun h => hxne h.symm
      simp [hxA, hxB, hcond]
  · by_cases hxB : x ∈ B
    · have hmax : max x a = x := max_eq_left (hb_lower x hxB)
      have hxne : x ≠ a := by
        intro h; exact hxA (h.symm ▸ ha_mem)
      have hcond : ¬ max x a = a := by
        rw [hmax]; exact hxne
      simp [hxA, hxB, hcond]
    · by_cases hxle : x ≤ a
      · have hmax : max x a = a := max_eq_right hxle
        have hxne : x ≠ a := by
          intro h; exact hxA (h.symm ▸ ha_mem)
        have hmin : min x a = x := min_eq_left hxle
        have hcond : ¬ a = min x a := by
          rw [hmin]; exact fun h => hxne h.symm
        simp [hxA, hxB, hmax, hcond]
      · have hlt : a < x := lt_of_not_ge hxle
        have hle : a ≤ x := le_of_lt hlt
        have hmax : max x a = x := max_eq_left hle
        have hmin : min x a = a := min_eq_right hle
        have hcond : ¬ max x a = a := by
          rw [hmax]; exact fun h => (lt_irrefl a) (h ▸ hlt)
        simp [hxA, hxB, hcond, hmin]
private lemma sum0_eq_of_lt {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (a b : Fin M) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : a = A.max' hA) (hb : b = B.min' hB) (hab : a < b) :
    (∑ x : Fin M, if x ∈ A then 0
      else if max x a = b then c ((A ∪ B) ∪ {x}) else 0) = c (A ∪ B) := by
  have hbAB : b ∈ A ∪ B := by
    apply Finset.mem_union_right
    exact hb.symm ▸ Finset.min'_mem B hB
  have hUb : (A ∪ B) ∪ {b} = A ∪ B := union_singleton_eq_self hbAB
  have hAle : a = A.max' hA := ha
  have hbA : b ∉ A := by
    intro hmem
    have hle : b ≤ A.max' hA := Finset.le_max' A b hmem
    rw [← hAle] at hle
    exact (not_le_of_gt hab) hle
  have hmaxb : max b a = b := max_eq_left (le_of_lt hab)
  have hfb : (if b ∈ A then 0
      else if max b a = b then c ((A ∪ B) ∪ {b}) else 0) = c (A ∪ B) := by
    simp [hbA, hmaxb, hUb]
  rw [← hfb]
  refine Finset.sum_eq_single b ?_ ?_
  · intro x _ hxb
    by_cases hxA : x ∈ A
    · simp [hxA]
    · have hne : max x a ≠ b := by
        intro h
        by_cases hxle : x ≤ a
        · have hm : max x a = a := max_eq_right hxle
          rw [hm] at h
          exact absurd h (ne_of_lt hab)
        · have hxa : a ≤ x := le_of_not_ge hxle
          have hm : max x a = x := max_eq_left hxa
          rw [hm] at h
          exact hxb h
      simp [hxA, hne]
  · intro hbnot
    simp at hbnot

private lemma sum1_eq_of_lt {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (a b : Fin M) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : a = A.max' hA) (hb : b = B.min' hB) (hab : a < b) :
    (∑ x : Fin M, if x ∈ B then 0
      else if a = min x b then c ((A ∪ B) ∪ {x}) else 0) = c (A ∪ B) := by
  have haAB : a ∈ A ∪ B := by
    apply Finset.mem_union_left
    exact ha.symm ▸ Finset.max'_mem A hA
  have hUa : (A ∪ B) ∪ {a} = A ∪ B := union_singleton_eq_self haAB
  have hbB : a ∉ B := by
    intro hmem
    have hle : B.min' hB ≤ a := Finset.min'_le B a hmem
    rw [← hb] at hle
    exact (not_le_of_gt hab) hle
  have hmina : min a b = a := min_eq_left (le_of_lt hab)
  have hfa : (if a ∈ B then 0
      else if a = min a b then c ((A ∪ B) ∪ {a}) else 0) = c (A ∪ B) := by
    simp [hbB, hmina, hUa]
  rw [← hfa]
  refine Finset.sum_eq_single a ?_ ?_
  · intro x _ hxa
    by_cases hxB : x ∈ B
    · simp [hxB]
    · have hne : ¬ a = min x b := by
        intro h
        by_cases hxle : b ≤ x
        · have hm : min x b = b := min_eq_right hxle
          rw [hm] at h
          exact absurd h (ne_of_lt hab)
        · have hxb : x < b := lt_of_not_ge hxle
          have hm : min x b = x := min_eq_left (le_of_lt hxb)
          rw [hm] at h
          exact hxa h.symm
      simp [hxB, hne]
  · intro hanot
    simp at hanot

private lemma sum0_eq_zero_of_lt {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (a b : Fin M) (hA : A.Nonempty) (hB : B.Nonempty)
    (_ha : a = A.max' hA) (_hb : b = B.min' hB) (hba : b < a) :
    (∑ x : Fin M, if x ∈ A then 0
      else if max x a = b then c ((A ∪ B) ∪ {x}) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hxA : x ∈ A
  · simp [hxA]
  · have hne : max x a ≠ b := by
      intro h
      have hle : a ≤ max x a := le_max_right x a
      rw [h] at hle
      exact (not_le_of_gt hba) hle
    simp [hxA, hne]

private lemma sum1_eq_zero_of_lt {M : ℕ} (c : Chain M) (A B : Finset (Fin M))
    (a b : Fin M) (hA : A.Nonempty) (hB : B.Nonempty)
    (_ha : a = A.max' hA) (_hb : b = B.min' hB) (hba : b < a) :
    (∑ x : Fin M, if x ∈ B then 0
      else if a = min x b then c ((A ∪ B) ∪ {x}) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hxB : x ∈ B
  · simp [hxB]
  · have hne : ¬ a = min x b := by
      intro h
      have hle : min x b ≤ b := min_le_right x b
      rw [← h] at hle
      exact (not_le_of_gt hba) hle
    simp [hxB, hne]

private theorem chainMap_two_pair {M : ℕ} (c : Chain M) (A B : Finset (Fin M)) :
    dTensor 2 M (cutDiag 2 M c) (PairTuple A B) =
      cutDiag 2 M (bdry c) (PairTuple A B) := by
  by_cases hA0 : A = ∅
  · rw [dTensor_two_pair, cutDiag_two_pair, if_pos hA0]
    have hzero : ∀ x : Fin M,
        cutDiag 2 M c (Function.update (PairTuple A B) 1 (insert x B)) = 0 := by
      intro x
      rw [update_pairTuple_one, cutDiag_two_pair]
      simp [hA0]
    have hsum : (∑ x : Fin M, if x ∈ B then 0
        else cutDiag 2 M c (Function.update (PairTuple A B) 1 (insert x B))) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxB : x ∈ B
      · simp [hxB]
      · simp [hxB, hzero x]
    have hfalse : ¬ (A.Nonempty ∧ B.Nonempty ∧ PairCut A B) := by
      intro h; exact Finset.not_nonempty_empty (hA0 ▸ h.1)
    rw [hsum, zero_add, if_neg hfalse]
    by_cases hB : B = ∅
    · rw [if_pos hB]
    · rw [if_neg hB]
  · by_cases hB0 : B = ∅
    · rw [dTensor_two_pair, cutDiag_two_pair, if_pos hB0]
      have hzero : ∀ x : Fin M,
          cutDiag 2 M c (Function.update (PairTuple A B) 0 (insert x A)) = 0 := by
        intro x
        rw [update_pairTuple_zero, cutDiag_two_pair]
        simp [hB0]
      have hsum : (∑ x : Fin M, if x ∈ A then 0
          else cutDiag 2 M c (Function.update (PairTuple A B) 0 (insert x A))) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        by_cases hxA : x ∈ A
        · simp [hxA]
        · simp [hxA, hzero x]
      have hfalse : ¬ (A.Nonempty ∧ B.Nonempty ∧ PairCut A B) := by
        intro h; exact Finset.not_nonempty_empty (hB0 ▸ h.2.1)
      rw [hsum, add_zero, if_neg hfalse]
      by_cases hA : A = ∅
      · rw [if_pos hA]
      · rw [if_neg hA]
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
      have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
      set a : Fin M := A.max' hAne with ha
      set b : Fin M := B.min' hBne with hb
      have hupd0 : ∀ x : Fin M,
          cutDiag 2 M c (Function.update (PairTuple A B) 0 (insert x A)) =
            if max x a = b then c ((A ∪ B) ∪ {x}) else 0 := by
        intro x
        have h0 := cutDiag_two_update_zero c A B hAne hBne x
        simpa [← ha, ← hb] using h0
      have hupd1 : ∀ x : Fin M,
          cutDiag 2 M c (Function.update (PairTuple A B) 1 (insert x B)) =
            if a = min x b then c ((A ∪ B) ∪ {x}) else 0 := by
        intro x
        have h1 := cutDiag_two_update_one c A B hAne hBne x
        simpa [← ha, ← hb] using h1
      have hpc : PairCut A B ↔ a = b := by
        rw [pairCut_iff_max_min hAne hBne]
      have hUne : (A ∪ B).Nonempty := hAne.mono Finset.subset_union_left
      have hU : A ∪ B ≠ ∅ := by
        intro h
        rw [h] at hUne
        exact Finset.not_nonempty_empty hUne
      have hbdry : bdry c (A ∪ B) =
          ∑ x : Fin M, if x ∈ A ∪ B then 0 else c ((A ∪ B) ∪ {x}) := by
        rw [bdry]
        rw [if_neg hU]
        apply Finset.sum_congr rfl
        intro x _
        rw [insert_eq_union_singleton]
      rw [dTensor_two_pair, cutDiag_two_pair]
      rw [if_neg hA0, if_neg hB0]
      simp only [hupd0, hupd1]
      simp only [hAne, hBne, true_and, hpc]
      by_cases hab : a = b
      · rw [if_pos hab]
        rw [hbdry]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        exact cut_two_pointwise_eq c A B a b hAne hBne ha hb hab x
      · rw [if_neg hab]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [sum0_eq_of_lt c A B a b hAne hBne ha hb hlt,
              sum1_eq_of_lt c A B a b hAne hBne ha hb hlt]
          rw [zmod2_add_self]
        · rw [sum0_eq_zero_of_lt c A B a b hAne hBne ha hb hgt,
              sum1_eq_zero_of_lt c A B a b hAne hBne ha hb hgt]
          simp

private theorem chainMap_two {M : ℕ} (c : Chain M) :
    dTensor 2 M (cutDiag 2 M c) = cutDiag 2 M (bdry c) := by
  funext S
  have hS : S = PairTuple (S 0) (S 1) := by
    funext i
    fin_cases i <;> simp [PairTuple]
  rw [hS]
  exact chainMap_two_pair c (S 0) (S 1)

private lemma isCutTuple_one_iff {M : ℕ} (S : Fin 1 → Finset (Fin M)) :
    IsCutTuple S ↔ (S 0).Nonempty := by
  constructor
  · intro h; exact h.1 0
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i; exact h
    · intro i j hij; fin_cases i; fin_cases j; simp at hij
    · intro i j hij; fin_cases i; fin_cases j; simp at hij

private lemma biUnion_fin_one {M : ℕ} (S : Fin 1 → Finset (Fin M)) :
    Finset.univ.biUnion S = S 0 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i; exact hi
  · intro h; exact ⟨0, h⟩

private lemma cutDiag_one_apply {M : ℕ} (c : Chain M) (S : Fin 1 → Finset (Fin M)) :
    cutDiag 1 M c S = if (S 0).Nonempty then c (S 0) else 0 := by
  rw [cutDiag, isCutTuple_one_iff, biUnion_fin_one]
  by_cases h : (S 0).Nonempty <;> simp [h]

private lemma update_fin_one {M : ℕ} (S : Fin 1 → Finset (Fin M)) (Y : Finset (Fin M)) :
    Function.update S 0 Y = fun _ : Fin 1 => Y := by
  funext i; fin_cases i; simp

private theorem chainMap_one {M : ℕ} (c : Chain M) :
    dTensor 1 M (cutDiag 1 M c) = cutDiag 1 M (bdry c) := by
  funext S
  by_cases hA : S 0 = ∅
  · rw [dTensor]
    simp [hA, cutDiag_one_apply]
  · have hAne : (S 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hterm : ∀ x : Fin M,
        cutDiag 1 M c (Function.update S 0 (insert x (S 0))) = c (insert x (S 0)) := by
      intro x
      rw [update_fin_one, cutDiag_one_apply]
      have hins : (insert x (S 0)).Nonempty := Finset.insert_nonempty x (S 0)
      simp [hins]
    have hrhs : cutDiag 1 M (bdry c) S = bdry c (S 0) := by
      rw [cutDiag_one_apply]
      simp [hAne]
    rw [dTensor, Fin.sum_univ_one]
    simp only [hA, if_false]
    rw [hrhs, bdry, if_neg hA]
    apply Finset.sum_congr rfl
    intro x _
    rw [hterm x]

private theorem chainMap_zero (M : ℕ) (c : Chain M) :
    dTensor 0 M (cutDiag 0 M c) = cutDiag 0 M (bdry c) := by
  funext S
  have hcut : IsCutTuple S := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  simp [dTensor, cutDiag, hcut, bdry]

private lemma biUnion_univ_snoc {n : ℕ} {α : Type} [DecidableEq α]
    (f : Fin n → Finset α) (a : Finset α) :
    Finset.univ.biUnion (Fin.snoc f a) = Finset.univ.biUnion f ∪ a := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hi
      rw [Fin.snoc_last] at hi
      exact Or.inr hi
    · intro j hi
      rw [Fin.snoc_castSucc] at hi
      exact Or.inl ⟨j, hi⟩
  · rintro (⟨j, hj⟩ | ha)
    · exact ⟨j.castSucc, by simpa [Fin.snoc_castSucc] using hj⟩
    · exact ⟨Fin.last n, by simpa [Fin.snoc_last] using ha⟩

private lemma update_snoc_last {n : ℕ} {α : Type} (f : Fin n → α) (a Y : α) :
    Function.update (Fin.snoc f a) (Fin.last n) Y = (Fin.snoc f Y : Fin (n + 1) → α) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last, Function.update]
  · intro j
    have hne : j.castSucc ≠ Fin.last n := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      exact absurd hv (Nat.ne_of_lt j.isLt)
    simp [Fin.snoc_castSucc, Function.update_of_ne hne]

private lemma update_snoc_castSucc {n : ℕ} {α : Type} (f : Fin n → α) (a Y : α) (i : Fin n) :
    Function.update (Fin.snoc f a) i.castSucc Y =
      (Fin.snoc (Function.update f i Y) a : Fin (n + 1) → α) := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · have hne : (Fin.last n) ≠ i.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      exact absurd hv.symm (Nat.ne_of_lt i.isLt)
    simp [Fin.snoc_last, Function.update_of_ne hne]
  · intro j
    by_cases hji : j = i
    · subst hji
      simp [Fin.snoc_castSucc, Function.update]
    · have hcast : j.castSucc ≠ i.castSucc := by
        intro hh
        exact hji (Fin.ext (by simpa using congrArg Fin.val hh))
      simp [Fin.snoc_castSucc, Function.update_of_ne hcast, Function.update_of_ne hji]

private lemma dTensor_snoc_snoc {n M : ℕ} (w : TChain (n + 2) M)
    (P : Fin n → Finset (Fin M)) (A B : Finset (Fin M)) :
    dTensor (n + 2) M w (Fin.snoc (Fin.snoc P A) B) =
      (∑ i : Fin n, if P i = ∅ then 0
        else ∑ x : Fin M, if x ∈ P i then 0
          else w (Fin.snoc (Fin.snoc (Function.update P i (insert x (P i))) A) B)) +
      (if A = ∅ then 0
        else ∑ x : Fin M, if x ∈ A then 0
          else w (Fin.snoc (Fin.snoc P (insert x A)) B)) +
      (if B = ∅ then 0
        else ∑ x : Fin M, if x ∈ B then 0
          else w (Fin.snoc (Fin.snoc P A) (insert x B))) := by
  rw [dTensor]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, update_snoc_castSucc, update_snoc_last]

private lemma cutDiag_succ_snoc_snoc {n M : ℕ} (c : Chain M)
    (P : Fin n → Finset (Fin M)) (A B : Finset (Fin M)) :
    cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P A) B) =
      if PairCut A B then cutDiag (n + 1) M c (Fin.snoc P (A ∪ B)) else 0 := by
  have hcut := isCutTuple_snoc_snoc_iff P A B
  have hUnion : Finset.univ.biUnion (Fin.snoc (Fin.snoc P A) B) =
      Finset.univ.biUnion (Fin.snoc P (A ∪ B)) := by
    simp only [biUnion_univ_snoc]
    ext x
    simp only [Finset.mem_union]
    tauto
  by_cases hpc : PairCut A B
  · by_cases hU : IsCutTuple (Fin.snoc P (A ∪ B))
    · have hS : IsCutTuple (Fin.snoc (Fin.snoc P A) B) := hcut.mpr ⟨hU, hpc⟩
      simp [cutDiag, hS, hU, hpc, hUnion]
    · have hS : ¬ IsCutTuple (Fin.snoc (Fin.snoc P A) B) :=
        fun h => hU (hcut.mp h).1
      simp [cutDiag, hS, hU, hpc]
  · have hS : ¬ IsCutTuple (Fin.snoc (Fin.snoc P A) B) :=
      fun h => hpc (hcut.mp h).2
    simp [cutDiag, hS, hpc]

private lemma dTensor_snoc_last {n M : ℕ} (w : TChain (n + 1) M)
    (P : Fin n → Finset (Fin M)) (Z : Finset (Fin M)) :
    dTensor (n + 1) M w (Fin.snoc P Z) =
      (∑ i : Fin n, if P i = ∅ then 0
        else ∑ x : Fin M, if x ∈ P i then 0
          else w (Fin.snoc (Function.update P i (insert x (P i))) Z)) +
      (if Z = ∅ then 0
        else ∑ x : Fin M, if x ∈ Z then 0
          else w (Fin.snoc P (insert x Z))) := by
  rw [dTensor, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, update_snoc_castSucc, update_snoc_last]

private lemma cutDiag_two_slice_eq {n M : ℕ} (c : Chain M)
    (P : Fin n → Finset (Fin M)) (A B : Finset (Fin M)) :
    cutDiag 2 M (fun Y => cutDiag (n + 1) M c (Fin.snoc P Y)) (PairTuple A B) =
      cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P A) B) := by
  rw [cutDiag_two_pair, cutDiag_succ_snoc_snoc]
  by_cases h : PairCut A B
  · have hA := pairCut_nonempty_left h
    have hB := pairCut_nonempty_right h
    simp [h, hA, hB]
  · simp [h]

private theorem chainMap_succ {n : ℕ}
    (ih : ∀ (M : ℕ) (c : Chain M),
      dTensor (n + 1) M (cutDiag (n + 1) M c) = cutDiag (n + 1) M (bdry c)) :
    ∀ (M : ℕ) (c : Chain M),
      dTensor (n + 2) M (cutDiag (n + 2) M c) = cutDiag (n + 2) M (bdry c) := by
  intro M c
  funext S
  let P : Fin n → Finset (Fin M) := Fin.init (Fin.init S)
  let A : Finset (Fin M) := (Fin.init S) (Fin.last n)
  let B : Finset (Fin M) := S (Fin.last (n + 1))
  have hSdecomp : S = Fin.snoc (Fin.snoc P A) B := by
    dsimp [P, A, B]
    have h1 : Fin.init S = Fin.snoc (Fin.init (Fin.init S)) ((Fin.init S) (Fin.last n)) :=
      (Fin.snoc_init_self (Fin.init S)).symm
    calc S = Fin.snoc (Fin.init S) (S (Fin.last (n + 1))) := (Fin.snoc_init_self S).symm
      _ = Fin.snoc (Fin.snoc (Fin.init (Fin.init S)) ((Fin.init S) (Fin.last n)))
            (S (Fin.last (n + 1))) := by
          conv_lhs => rw [h1]
  rw [hSdecomp]
  rw [dTensor_snoc_snoc, cutDiag_succ_snoc_snoc]
  let g : Chain M := fun Y => cutDiag (n + 1) M c (Fin.snoc P Y)
  have hAterm : (if A = ∅ then 0
      else ∑ x : Fin M, if x ∈ A then 0
        else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P (insert x A)) B)) =
      (if A = ∅ then 0
        else ∑ x : Fin M, if x ∈ A then 0
          else cutDiag 2 M g (PairTuple (insert x A) B)) := by
    by_cases hAe : A = ∅
    · simp [hAe]
    · simp only [hAe, if_false]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, if_false]
        exact (cutDiag_two_slice_eq c P (insert x A) B).symm
  have hBterm : (if B = ∅ then 0
      else ∑ x : Fin M, if x ∈ B then 0
        else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P A) (insert x B))) =
      (if B = ∅ then 0
        else ∑ x : Fin M, if x ∈ B then 0
          else cutDiag 2 M g (PairTuple A (insert x B))) := by
    by_cases hBe : B = ∅
    · simp [hBe]
    · simp only [hBe, if_false]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ B
      · simp [hx]
      · simp only [hx, if_false]
        exact (cutDiag_two_slice_eq c P A (insert x B)).symm
  have hATB : (if A = ∅ then 0
      else ∑ x : Fin M, if x ∈ A then 0
        else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P (insert x A)) B)) +
      (if B = ∅ then 0
      else ∑ x : Fin M, if x ∈ B then 0
        else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P A) (insert x B))) =
      dTensor 2 M (cutDiag 2 M g) (PairTuple A B) := by
    rw [dTensor_two_pair]
    simp only [update_pairTuple_zero, update_pairTuple_one]
    rw [← hAterm, ← hBterm]
  have hABval_gen : dTensor 2 M (cutDiag 2 M g) (PairTuple A B) =
      if A.Nonempty ∧ B.Nonempty ∧ PairCut A B then (bdry g) (A ∪ B) else 0 := by
    rw [chainMap_two (M := M) g, cutDiag_two_pair]
  by_cases hpc : PairCut A B
  · rw [if_pos hpc]
    have hPre : (∑ i : Fin n, if P i = ∅ then 0
        else ∑ x : Fin M, if x ∈ P i then 0
          else cutDiag (n + 2) M c
            (Fin.snoc (Fin.snoc (Function.update P i (insert x (P i))) A) B)) =
        (∑ i : Fin n, if P i = ∅ then 0
          else ∑ x : Fin M, if x ∈ P i then 0
            else cutDiag (n + 1) M c
              (Fin.snoc (Function.update P i (insert x (P i))) (A ∪ B))) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hPi : P i = ∅
      · simp [hPi]
      · simp only [hPi, if_false]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ P i
        · simp [hx]
        · simp only [hx, if_false]
          rw [cutDiag_succ_snoc_snoc c (Function.update P i (insert x (P i))) A B, if_pos hpc]
    have hABval : dTensor 2 M (cutDiag 2 M g) (PairTuple A B) =
        (if A ∪ B = ∅ then 0
          else ∑ x : Fin M, if x ∈ A ∪ B then 0
            else cutDiag (n + 1) M c (Fin.snoc P (insert x (A ∪ B)))) := by
      rw [hABval_gen]
      have hAn : A.Nonempty := pairCut_nonempty_left hpc
      have hBn : B.Nonempty := pairCut_nonempty_right hpc
      rw [if_pos ⟨hAn, hBn, hpc⟩]
      rw [bdry]
    have hFull := dTensor_snoc_last (M := M) (w := cutDiag (n + 1) M c) (P := P) (Z := A ∪ B)
    calc (∑ i : Fin n, if P i = ∅ then 0
          else ∑ x : Fin M, if x ∈ P i then 0
            else cutDiag (n + 2) M c
              (Fin.snoc (Fin.snoc (Function.update P i (insert x (P i))) A) B)) +
        (if A = ∅ then 0
          else ∑ x : Fin M, if x ∈ A then 0
            else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P (insert x A)) B)) +
        (if B = ∅ then 0
          else ∑ x : Fin M, if x ∈ B then 0
            else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P A) (insert x B)))
        = (∑ i : Fin n, if P i = ∅ then 0
            else ∑ x : Fin M, if x ∈ P i then 0
              else cutDiag (n + 1) M c
                (Fin.snoc (Function.update P i (insert x (P i))) (A ∪ B))) +
          (if A ∪ B = ∅ then 0
            else ∑ x : Fin M, if x ∈ A ∪ B then 0
              else cutDiag (n + 1) M c (Fin.snoc P (insert x (A ∪ B)))) := by
          rw [add_assoc, hPre, hATB, hABval]
      _ = dTensor (n + 1) M (cutDiag (n + 1) M c) (Fin.snoc P (A ∪ B)) := hFull.symm
      _ = cutDiag (n + 1) M (bdry c) (Fin.snoc P (A ∪ B)) :=
          congrFun (ih M c) (Fin.snoc P (A ∪ B))
  · rw [if_neg hpc]
    have hPre0 : (∑ i : Fin n, if P i = ∅ then 0
        else ∑ x : Fin M, if x ∈ P i then 0
          else cutDiag (n + 2) M c
            (Fin.snoc (Fin.snoc (Function.update P i (insert x (P i))) A) B)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hPi : P i = ∅
      · simp [hPi]
      · simp only [hPi, if_false]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x ∈ P i
        · simp [hx]
        · simp only [hx, if_false]
          rw [cutDiag_succ_snoc_snoc c (Function.update P i (insert x (P i))) A B, if_neg hpc]
    have hAB0 : dTensor 2 M (cutDiag 2 M g) (PairTuple A B) = 0 := by
      rw [hABval_gen, if_neg]
      intro hcond
      exact hpc hcond.2.2
    have hATB0 : (if A = ∅ then 0
        else ∑ x : Fin M, if x ∈ A then 0
          else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P (insert x A)) B)) +
        (if B = ∅ then 0
        else ∑ x : Fin M, if x ∈ B then 0
          else cutDiag (n + 2) M c (Fin.snoc (Fin.snoc P A) (insert x B))) = 0 := by
      rw [hATB, hAB0]
    rw [add_assoc, hPre0, hATB0]
    simp

private theorem chainMap_ge_one : ∀ (n : ℕ) (M : ℕ) (c : Chain M),
    dTensor (n + 1) M (cutDiag (n + 1) M c) = cutDiag (n + 1) M (bdry c) := by
  intro n
  induction n with
  | zero =>
      intro M c
      exact chainMap_one c
  | succ n ih =>
      intro M c
      exact chainMap_succ (n := n) ih M c

private theorem cut_diagonal_chain_map_univ :
    ∀ (L : ℕ) (M : ℕ) (c : Chain M),
      dTensor L M (cutDiag L M c) = cutDiag L M (bdry c) := by
  intro L M c
  cases L with
  | zero => exact chainMap_zero M c
  | succ n => exact chainMap_ge_one n M c

theorem cut_diagonal_chain_map :
    CutDiagonalChainMapStatement := by
  intro L M c _
  exact cut_diagonal_chain_map_univ L M c

end
end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
