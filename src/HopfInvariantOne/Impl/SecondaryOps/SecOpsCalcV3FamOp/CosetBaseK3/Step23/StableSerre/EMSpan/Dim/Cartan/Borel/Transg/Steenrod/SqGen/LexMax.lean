import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp

/-!
# Descending Lexicographic Ordering on Fixed-Size Sets of Exponents

Given a finite set `T` of `L` exponent vectors in `Fin n → ℕ`, sorts `T` in strictly descending
`expLexLT` order as `descVec n T hT : Fin L → (Fin n → ℕ)`, defines the lexicographic order
`vecLexLT` on `Fin L → (Fin n → ℕ)`, and proves the pigeonhole maximality lemma:
if `T` is maximal in a family and `g : Fin L → (Fin n → ℕ)` is a bijection onto `T'` (from the
same family) with `descVec n T hT r ≤_{lex} g r` for all `r`, then `T' = T` and `g = descVec n T hT`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LexMax

open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp

/-! ### 1. Order Lemmas for `expLexLE` and Reverse Relation `expLexGE` -/

lemma expLexLE_trans {n : ℕ} {a b c : Fin n → ℕ}
    (hab : expLexLE a b) (hbc : expLexLE b c) : expLexLE a c := by
  rcases hab with rfl | h1
  · exact hbc
  · rcases hbc with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (expLexLT_trans h1 h2)

lemma expLexLE_antisymm {n : ℕ} {a b : Fin n → ℕ}
    (hab : expLexLE a b) (hba : expLexLE b a) : a = b := by
  rcases hab with rfl | h1
  · rfl
  · rcases hba with rfl | h2
    · rfl
    · exact absurd (expLexLT_trans h1 h2) (expLexLT_irrefl a)

lemma expLexLE_total {n : ℕ} (a b : Fin n → ℕ) : expLexLE a b ∨ expLexLE b a := by
  rcases expLexLT_total a b with rfl | hlt | hgt
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr hlt)
  · exact Or.inr (Or.inr hgt)

def expLexGE (n : ℕ) (a b : Fin n → ℕ) : Prop := expLexLE b a

noncomputable instance instDecidableRelExpLexGE (n : ℕ) : DecidableRel (expLexGE n) := by
  classical
  infer_instance

instance instIsTransExpLexGE (n : ℕ) : IsTrans (Fin n → ℕ) (expLexGE n) where
  trans _ _ _ hab hbc := expLexLE_trans hbc hab

instance instIsAntisymmExpLexGE (n : ℕ) : IsAntisymm (Fin n → ℕ) (expLexGE n) where
  antisymm _ _ hab hba := expLexLE_antisymm hba hab

instance instIsTotalExpLexGE (n : ℕ) : IsTotal (Fin n → ℕ) (expLexGE n) where
  total a b := expLexLE_total b a

/-! ### 2. Descending Vector `descVec` of a Finset of Size `L` -/

noncomputable def descVec (n : ℕ) {L : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.card = L) :
    Fin L → (Fin n → ℕ) :=
  fun r => (s.sort (expLexGE n)).get ⟨r.1, by rw [Finset.length_sort, hs]; exact r.2⟩

lemma descVec_mem {n L : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.card = L) (r : Fin L) :
    descVec n s hs r ∈ s := by
  rw [← Finset.mem_sort (expLexGE n)]
  exact List.get_mem _ _

lemma descVec_injective {n L : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.card = L) :
    Function.Injective (descVec n s hs) := by
  intro i j hij
  have hnd : (s.sort (expLexGE n)).Nodup := Finset.sort_nodup (expLexGE n) s
  have heq := (List.nodup_iff_injective_get.mp hnd) hij
  exact Fin.ext (by simpa using congrArg Fin.val heq)

lemma descVec_surjective {n L : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.card = L)
    {x : Fin n → ℕ} (hx : x ∈ s) :
    ∃ r : Fin L, descVec n s hs r = x := by
  rw [← Finset.mem_sort (expLexGE n)] at hx
  obtain ⟨⟨i, hi⟩, hget⟩ := List.mem_iff_get.mp hx
  have hiL : i < L := by rw [← hs, ← Finset.length_sort (expLexGE n)]; exact hi
  exact ⟨⟨i, hiL⟩, hget⟩

lemma descVec_antitone {n L : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.card = L)
    {i j : Fin L} (hij : i ≤ j) :
    expLexLE (descVec n s hs j) (descVec n s hs i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Or.inl rfl
  · have hpair : (s.sort (expLexGE n)).Pairwise (expLexGE n) := Finset.sort_sorted (expLexGE n) s
    exact List.pairwise_iff_get.mp hpair
      ⟨i.1, by rw [Finset.length_sort, hs]; exact i.2⟩
      ⟨j.1, by rw [Finset.length_sort, hs]; exact j.2⟩ hlt

lemma descVec_eq_imp_finset_eq {n L : ℕ} {s t : Finset (Fin n → ℕ)}
    {hs : s.card = L} {ht : t.card = L}
    (heq : descVec n s hs = descVec n t ht) : s = t := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := descVec_surjective s hs hx
    rw [← hr, heq]
    exact descVec_mem t ht r
  · intro hx
    obtain ⟨r, hr⟩ := descVec_surjective t ht hx
    rw [← hr, ← heq]
    exact descVec_mem s hs r

/-! ### 3. Lexicographic Order on `Fin L → (Fin n → ℕ)` -/

def vecLexLT (n : ℕ) {L : ℕ} (a b : Fin L → (Fin n → ℕ)) : Prop :=
  ∃ i : Fin L, (∀ j : Fin L, j < i → a j = b j) ∧ expLexLT (a i) (b i)

lemma vecLexLT_irrefl {n L : ℕ} (a : Fin L → (Fin n → ℕ)) : ¬ vecLexLT n a a := by
  rintro ⟨i, _, hlt⟩
  exact expLexLT_irrefl (a i) hlt

lemma vecLexLT_trans {n L : ℕ} {a b c : Fin L → (Fin n → ℕ)}
    (hab : vecLexLT n a b) (hbc : vecLexLT n b c) : vecLexLT n a c := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases hbc with ⟨k, hk_eq, hk_lt⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · refine ⟨i, fun j hj => (hi_eq j hj).trans (hk_eq j (lt_trans hj hik)), ?_⟩
    rw [← hk_eq i hik]; exact hi_lt
  · exact ⟨i, fun j hj => (hi_eq j hj).trans (hk_eq j hj), expLexLT_trans hi_lt hk_lt⟩
  · refine ⟨k, fun j hj => (hi_eq j (lt_trans hj hki)).trans (hk_eq j hj), ?_⟩
    rw [hi_eq k hki]; exact hk_lt

lemma vecLexLT_trichotomy {n L : ℕ} (a b : Fin L → (Fin n → ℕ)) :
    vecLexLT n a b ∨ a = b ∨ vecLexLT n b a := by
  classical
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hne : (Finset.univ.filter fun i : Fin L => a i ≠ b i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq; funext i
      by_contra h
      have : i ∈ Finset.univ.filter (fun i : Fin L => a i ≠ b i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hempty] at this; exact Finset.not_mem_empty _ this
    let i := (Finset.univ.filter fun i : Fin L => a i ≠ b i).min' hne
    have hi_mem : i ∈ Finset.univ.filter fun i : Fin L => a i ≠ b i := Finset.min'_mem _ hne
    have hi_ne : a i ≠ b i := (Finset.mem_filter.mp hi_mem).2
    have hi_min : ∀ j : Fin L, j < i → a j = b j := by
      intro j hj
      by_contra hne_j
      have hmem : j ∈ Finset.univ.filter fun k : Fin L => a k ≠ b k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
      exact not_le_of_gt hj (Finset.min'_le _ j hmem)
    rcases expLexLT_total (a i) (b i) with heqi | hlt | hgt
    · exact absurd heqi hi_ne
    · exact Or.inl ⟨i, hi_min, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hi_min j hj).symm, hgt⟩)

lemma exists_vecLex_max {n L : ℕ} {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (v : α → Fin L → (Fin n → ℕ)) :
    ∃ m₀ ∈ s, ∀ m ∈ s, ¬ vecLexLT n (v m₀) (v m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨m₀, hm₀, hmax⟩ := ih hse
      rcases vecLexLT_trichotomy (v m₀) (v a) with hlt | heq | hgt
      · refine ⟨a, Finset.mem_insert_self a s, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with hma | hms
        · rw [hma]; exact vecLexLT_irrefl (v a)
        · exact fun hc => hmax m hms (vecLexLT_trans hlt hc)
      · refine ⟨m₀, Finset.mem_insert_of_mem hm₀, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with hma | hms
        · rw [hma, ← heq]; exact vecLexLT_irrefl (v m₀)
        · exact hmax m hms
      · refine ⟨m₀, Finset.mem_insert_of_mem hm₀, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with hma | hms
        · rw [hma]; exact fun hc => vecLexLT_irrefl (v m₀) (vecLexLT_trans hc hgt)
        · exact hmax m hms
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      exact ⟨a, Finset.mem_singleton_self a, fun m hm => by
        rw [Finset.mem_singleton.mp hm]; exact vecLexLT_irrefl (v a)⟩

/-! ### 4. Pigeonhole Dominance & Uniqueness -/

/-- If `g : Fin L → T` is injective and `e₀ r ≤_{lex} g r` for all `r`, where `e₀` is descending,
then `e₀ r ≤_{lex} descVec n T hT r` for all `r`. -/
lemma descVec_ge_of_dom {n L : ℕ} {e₀ : Fin L → (Fin n → ℕ)}
    (he₀_anti : ∀ {i j : Fin L}, i ≤ j → expLexLE (e₀ j) (e₀ i))
    {T : Finset (Fin n → ℕ)} (hT : T.card = L)
    {g : Fin L → (Fin n → ℕ)} (hg_mem : ∀ r, g r ∈ T) (hg_inj : Function.Injective g)
    (hdom : ∀ r : Fin L, expLexLE (e₀ r) (g r)) :
    ∀ r : Fin L, expLexLE (e₀ r) (descVec n T hT r) := by
  classical
  intro r
  by_contra hnot
  have hlt : expLexLT (descVec n T hT r) (e₀ r) := by
    rcases expLexLE_total (e₀ r) (descVec n T hT r) with hle | hge
    · exact absurd hle hnot
    · exact hge.resolve_left fun heq => hnot (Or.inl heq.symm)
  let A : Finset (Fin L) := Finset.univ.filter fun j : Fin L => j ≤ r
  let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => k < r
  have hsub : A.image g ⊆ B.image (descVec n T hT) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hjA, rfl⟩
    have hjr : j ≤ r := (Finset.mem_filter.mp hjA).2
    obtain ⟨k, hk⟩ := descVec_surjective T hT (hg_mem j)
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, hk⟩
    by_contra hkr
    have hrk : r ≤ k := le_of_not_gt hkr
    have h1 : expLexLE (descVec n T hT k) (descVec n T hT r) := descVec_antitone T hT hrk
    have h2 : expLexLE (e₀ r) (g j) := expLexLE_trans (he₀_anti hjr) (hdom j)
    rw [← hk] at h2
    have h3 : expLexLT (descVec n T hT k) (descVec n T hT k) := by
      rcases h1 with h1eq | h1lt
      · rw [h1eq] at h2 ⊢
        rcases h2 with h2eq | h2lt
        · rw [h2eq] at hlt; exact hlt
        · exact expLexLT_trans hlt h2lt
      · rcases h2 with h2eq | h2lt
        · rw [h2eq] at hlt; exact expLexLT_trans h1lt hlt
        · exact expLexLT_trans (expLexLT_trans h1lt hlt) h2lt
    exact expLexLT_irrefl _ h3
  have hcard_le : (A.image g).card ≤ (B.image (descVec n T hT)).card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ (descVec_injective T hT)] at hcard_le
  have hA : A.card = r.1 + 1 := by
    have : A = (Finset.range (r.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.1, Nat.lt_succ_of_le hj, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact Nat.le_of_lt_succ hx
    rw [this, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hB : B.card = r.1 := by
    have : B = (Finset.range r.1).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext j; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.1, hj, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [this, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  omega

/-- If `e₀ r ≤_{lex} e₁ r` for all `r` and `¬ vecLexLT n e₀ e₁`, then `e₁ = e₀`. -/
lemma eq_of_pointwise_ge_not_lt {n L : ℕ} {e₀ e₁ : Fin L → (Fin n → ℕ)}
    (hge : ∀ r : Fin L, expLexLE (e₀ r) (e₁ r))
    (hnot : ¬ vecLexLT n e₀ e₁) : e₁ = e₀ := by
  rcases vecLexLT_trichotomy e₀ e₁ with hlt | heq | hgt
  · exact absurd hlt hnot
  · exact heq.symm
  · rcases hgt with ⟨i, _, hi_lt⟩
    rcases hge i with heq | hlt
    · rw [heq] at hi_lt; exact absurd hi_lt (expLexLT_irrefl _)
    · exact absurd (expLexLT_trans hi_lt hlt) (expLexLT_irrefl _)

/-- If `g : Fin L → T` is injective onto `T` (`T.card = L`) and `descVec n T hT r ≤_{lex} g r`
for all `r`, then `g = descVec n T hT`. -/
lemma eq_descVec_of_ge {n L : ℕ} {T : Finset (Fin n → ℕ)} (hT : T.card = L)
    {g : Fin L → (Fin n → ℕ)} (hg_mem : ∀ r, g r ∈ T) (hg_inj : Function.Injective g)
    (hdom : ∀ r : Fin L, expLexLE (descVec n T hT r) (g r)) :
    g = descVec n T hT := by
  have hind : ∀ k : ℕ, ∀ (hk : k < L), g ⟨k, hk⟩ = descVec n T hT ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      obtain ⟨j, hj⟩ := descVec_surjective T hT (hg_mem ⟨k, hk⟩)
      have hjk_not_lt : ¬ j.1 < k := by
        intro hlt
        have hprev := ih j.1 hlt (lt_trans hlt hk)
        have hgf : g ⟨j.1, lt_trans hlt hk⟩ = g ⟨k, hk⟩ := by
          rw [hprev]; exact hj
        have : (⟨j.1, lt_trans hlt hk⟩ : Fin L) = ⟨k, hk⟩ := hg_inj hgf
        have : j.1 = k := congrArg Fin.val this
        omega
      have hkj : (⟨k, hk⟩ : Fin L) ≤ j := Nat.le_of_not_lt hjk_not_lt
      have hle1 : expLexLE (descVec n T hT j) (descVec n T hT ⟨k, hk⟩) :=
        descVec_antitone T hT hkj
      have hle2 : expLexLE (descVec n T hT ⟨k, hk⟩) (descVec n T hT j) := by
        rw [hj]; exact hdom ⟨k, hk⟩
      rw [← hj]
      exact expLexLE_antisymm hle1 hle2
  funext ⟨k, hk⟩
  exact hind k hk

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LexMax
