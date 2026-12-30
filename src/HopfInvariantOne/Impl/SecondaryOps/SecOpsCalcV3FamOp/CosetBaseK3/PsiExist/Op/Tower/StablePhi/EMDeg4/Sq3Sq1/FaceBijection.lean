import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.Shuffle

/-!
# Combinatorial Face Bijection for Shuffle Simplices

Provides the involution-cancellation lemma over `ZMod 2`, the 3-way face classification
(`isCorner`, `isFaceOf false`, `isFaceOf true`), and the bijection `face_sum_eq` matching
`c`-faces of `(N+1)`-step shuffles with `N`-step shuffles times a face index.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1

open CategoryTheory

lemma toTop_map_comp_apply {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (t : SimplexCategory.toTop.obj a) :
    SimplexCategory.toTop.map g (SimplexCategory.toTop.map f t) =
      SimplexCategory.toTop.map (f ≫ g) t := by
  rw [SimplexCategory.toTop.map_comp]; rfl

/-! ### Involution cancellation over `ZMod 2` -/

lemma sum_eq_zero_of_invol {α M : Type*} [Fintype α] [AddCommGroup M]
    [Module (ZMod 2) M] (s : Finset α) (inv : α → α) (f : α → M)
    (hmem : ∀ x ∈ s, inv x ∈ s) (hinv : ∀ x ∈ s, inv (inv x) = x)
    (hne : ∀ x ∈ s, inv x ≠ x) (heq : ∀ x ∈ s, f (inv x) = f x) :
    ∑ x ∈ s, f x = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · simp [hempty]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hia : inv a ∈ s := hmem a ha
      have hne_a : inv a ≠ a := hne a ha
      let s' := (s.erase (inv a)).erase a
      have hs' : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
        intro heq'; exact (Finset.not_mem_erase a _) (heq' ▸ ha)
      have hsplit : ∑ x ∈ s, f x = f a + f (inv a) + ∑ x ∈ s', f x := by
        rw [← Finset.add_sum_erase s f ha]
        have hia' : inv a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hia⟩
        rw [← Finset.add_sum_erase (s.erase a) f hia', ← add_assoc]
        congr 1; congr 1; exact Finset.erase_right_comm
      rw [hsplit, heq a ha]
      have h2 : f a + f a = 0 := by
        have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        calc f a + f a = (1 : ZMod 2) • f a + (1 : ZMod 2) • f a := by simp
          _ = ((1 : ZMod 2) + 1) • f a := (add_smul _ _ _).symm
          _ = 0 := by rw [h11, zero_smul]
      rw [h2, zero_add]
      apply ih s' hs'
      · intro x hx
        have hx1 : x ≠ a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ inv a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        refine Finset.mem_erase.mpr ⟨fun h => hx2 (by rw [← hinv x hxs, h]),
          Finset.mem_erase.mpr ⟨fun h => hx1 (by rw [← hinv x hxs, h, hinv a ha]), hmem x hxs⟩⟩
      · intro x hx; exact hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · intro x hx; exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · intro x hx; exact heq x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))

/-! ### Face classification and combinatorial helpers -/

def isCorner {N : ℕ} (π : Fin N → Bool) (i : Fin (N + 1)) : Prop :=
  ∃ (h0 : 0 < i.1) (h1 : i.1 < N), π ⟨i.1 - 1, by omega⟩ ≠ π ⟨i.1, h1⟩

instance instDecidableIsCorner {N : ℕ} (π : Fin N → Bool) (i : Fin (N + 1)) :
    Decidable (isCorner π i) :=
  if h0 : 0 < i.1 then
    if h1 : i.1 < N then
      if hne : π ⟨i.1 - 1, by omega⟩ ≠ π ⟨i.1, h1⟩ then isTrue ⟨h0, h1, hne⟩
      else isFalse (fun ⟨_, _, h⟩ => hne h)
    else isFalse (fun ⟨_, h, _⟩ => h1 h)
  else isFalse (fun ⟨h, _, _⟩ => h0 h)

def isFaceOf {N : ℕ} (c : Bool) (π : Fin N → Bool) (i : Fin (N + 1)) : Prop :=
  (∃ hN : 0 < N, i.1 = 0 ∧ π ⟨0, hN⟩ = c) ∨
  (∃ hN : 0 < N, i.1 = N ∧ π ⟨N - 1, by omega⟩ = c) ∨
  (∃ (h0 : 0 < i.1) (h1 : i.1 < N), π ⟨i.1 - 1, by omega⟩ = c ∧ π ⟨i.1, h1⟩ = c)

instance instDecidableIsFaceOf {N : ℕ} (c : Bool) (π : Fin N → Bool) (i : Fin (N + 1)) :
    Decidable (isFaceOf c π i) :=
  if hN : 0 < N then
    if h0 : i.1 = 0 then
      if hc : π ⟨0, hN⟩ = c then isTrue (Or.inl ⟨hN, h0, hc⟩)
      else isFalse (by rintro (⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _, _⟩) <;> [exact hc h; omega; omega])
    else if hlast : i.1 = N then
      if hc : π ⟨N - 1, by omega⟩ = c then isTrue (Or.inr (Or.inl ⟨hN, hlast, hc⟩))
      else isFalse (by rintro (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _, _⟩) <;> [omega; exact hc h; omega])
    else
      have hpos : 0 < i.1 := by omega
      have hlt : i.1 < N := by omega
      if hc : π ⟨i.1 - 1, by omega⟩ = c ∧ π ⟨i.1, hlt⟩ = c then
        isTrue (Or.inr (Or.inr ⟨hpos, hlt, hc.1, hc.2⟩))
      else isFalse (by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h1, h2⟩) <;> [omega; omega; exact hc ⟨h1, h2⟩])
  else isFalse (by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h0, h1, _, _⟩) <;> omega)

lemma swap_shIdx {N : ℕ} (π : Fin N → Bool) (i : Fin (N + 1))
    (h0 : 0 < i.1) (h1 : i.1 < N) (c : Bool) (m : Fin (N + 1)) (hm : m ≠ i) :
    let e : Equiv.Perm (Fin N) := Equiv.swap ⟨i.1 - 1, by omega⟩ ⟨i.1, h1⟩
    shIdx (π ∘ e) c m = shIdx π c m := by
  intro e; unfold shIdx
  have hlt_iff : ∀ k : Fin N, (e k).1 < m.1 ↔ k.1 < m.1 := by
    intro k
    have hm' : m.1 ≠ i.1 := fun h => hm (Fin.ext h)
    by_cases hlt : m.1 < i.1
    · by_cases hk1 : k = ⟨i.1 - 1, by omega⟩
      · subst hk1; rw [Equiv.swap_apply_left]; simp; omega
      · by_cases hk2 : k = ⟨i.1, h1⟩
        · subst hk2; rw [Equiv.swap_apply_right]; simp; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    · by_cases hk1 : k = ⟨i.1 - 1, by omega⟩
      · subst hk1; rw [Equiv.swap_apply_left]; simp; omega
      · by_cases hk2 : k = ⟨i.1, h1⟩
        · subst hk2; rw [Equiv.swap_apply_right]; simp; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  refine Finset.card_bij (fun k _ => e k) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact ⟨(hlt_iff k).mpr hk.1, hk.2⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have he2 : e (e j) = j := Equiv.swap_apply_self _ _ _
    refine ⟨e j, ?_, he2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, he2]
    exact ⟨(hlt_iff (e j)).mp (by rw [he2]; exact hj.1), hj.2⟩

def delStep {N : ℕ} (i : Fin (N + 2)) : Fin (N + 1) :=
  if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 - 1, by omega⟩

lemma pi_delStep {N : ℕ} {c : Bool} {π : Fin (N + 1) → Bool} {i : Fin (N + 2)}
    (hf : isFaceOf c π i) : π (delStep i) = c := by
  unfold delStep
  rcases hf with ⟨_, h0, hc⟩ | ⟨_, hN, hc⟩ | ⟨h0, _, hc, _⟩
  · rw [if_pos h0]; exact hc
  · rw [if_neg (by omega)]; convert hc using 2; exact Fin.ext (by simp [hN])
  · rw [if_neg (by omega)]; exact hc

private lemma succAbove_lt_iff {N : ℕ} (d : Fin (N + 1)) (k : Fin N) (m : ℕ) :
    ((d.succAbove k).1 < m) ↔ (if d.1 < m then k.1 < m - 1 else k.1 < m) := by
  by_cases hkd : k.1 < d.1
  · rw [Fin.succAbove_of_castSucc_lt d k (Fin.lt_def.mpr (by rw [Fin.coe_castSucc]; exact hkd))]
    rw [Fin.coe_castSucc]; split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc d k (Fin.le_def.mpr (by rw [Fin.coe_castSucc]; omega))]
    rw [Fin.val_succ]; split_ifs <;> omega

private lemma delStep_succAbove_lt_iff {N : ℕ} (i : Fin (N + 2)) (m : Fin (N + 1)) (k : Fin N) :
    ((delStep i).succAbove k).1 < (i.succAbove m).1 ↔ k.1 < m.1 := by
  rw [succAbove_lt_iff]
  by_cases hlt : m.1 < i.1
  · rw [Fin.succAbove_of_castSucc_lt i m (Fin.lt_def.mpr (by rw [Fin.coe_castSucc]; exact hlt)),
      Fin.coe_castSucc]
    have hdel : (delStep i).1 = i.1 - 1 := by unfold delStep; rw [if_neg (by omega)]
    rw [hdel, if_neg (by omega)]
  · rw [Fin.succAbove_of_le_castSucc i m (Fin.le_def.mpr (by rw [Fin.coe_castSucc]; omega)),
      Fin.val_succ]
    have hdel : (delStep i).1 < m.1 + 1 := by
      unfold delStep; split_ifs with h0
      · simp
      · simp; omega
    rw [if_pos hdel]; simp only [Nat.add_sub_cancel]

lemma shIdx_delStep_ne {N : ℕ} {c d : Bool} (hcd : c ≠ d)
    {π : Fin (N + 1) → Bool} {i : Fin (N + 2)} (hf : isFaceOf c π i) (m : Fin (N + 1)) :
    shIdx (fun k : Fin N => π ((delStep i).succAbove k)) d m =
      shIdx π d (i.succAbove m) := by
  have hdel : π (delStep i) = c := pi_delStep hf
  have hlim := delStep_succAbove_lt_iff i m
  unfold shIdx
  refine Finset.card_bij (fun k _ => (delStep i).succAbove k) ?_
    (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨(hlim k).mpr hk.1, hk.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show x ≠ delStep i from fun h => hcd (hdel ▸ h ▸ hx.2))
    exact ⟨k, by simp [(hlim k).mp hx.1, hx.2], rfl⟩

lemma shIdx_delStep_eq {N : ℕ} {c : Bool}
    {π : Fin (N + 1) → Bool} {i : Fin (N + 2)} (hf : isFaceOf c π i) (m : Fin (N + 1)) :
    (if shIdx (fun k : Fin N => π ((delStep i).succAbove k)) c m < shIdx π c i then
      shIdx (fun k : Fin N => π ((delStep i).succAbove k)) c m
     else shIdx (fun k : Fin N => π ((delStep i).succAbove k)) c m + 1) =
    shIdx π c (i.succAbove m) := by
  set j := shIdx π c i
  set v := shIdx (fun k : Fin N => π ((delStep i).succAbove k)) c m
  have hdel : π (delStep i) = c := pi_delStep hf
  have hlim := delStep_succAbove_lt_iff i m
  by_cases hlt : m.1 < i.1
  · have hsucc : i.succAbove m = m.castSucc :=
      Fin.succAbove_of_castSucc_lt i m (Fin.lt_def.mpr (by rw [Fin.coe_castSucc]; exact hlt))
    have hv : v = shIdx π c (i.succAbove m) := by
      unfold v shIdx
      refine Finset.card_bij (fun k _ => (delStep i).succAbove k) ?_
        (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨(hlim k).mpr hk.1, hk.2⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hne : x ≠ delStep i := by
          unfold delStep; rw [if_neg (by omega), hsucc] at *; intro h; rw [h] at hx; simp at hx; omega
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨k, by simp [(hlim k).mp hx.1, hx.2], rfl⟩
    have hv_lt : v < j := by
      rw [hv, hsucc]
      let p0 : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
      have h1 : shIdx π c m.castSucc ≤ shIdx π c p0.castSucc :=
        shIdx_mono π c (Fin.le_def.mpr (by rw [Fin.coe_castSucc, Fin.coe_castSucc]; simp only [p0]; omega))
      have h2 := shIdx_succ π c p0
      have h3 : p0.succ = i := Fin.ext (by simp [p0]; omega)
      have h4 : π p0 = c := by
        have := hdel; unfold delStep at this; rw [if_neg (by omega)] at this; exact this
      rw [h3, if_pos h4] at h2; change shIdx π c m.castSucc < shIdx π c i; omega
    rw [if_pos hv_lt, hv]
  · have hsucc : i.succAbove m = m.succ :=
      Fin.succAbove_of_le_castSucc i m (Fin.le_def.mpr (by rw [Fin.coe_castSucc]; omega))
    have hv1 : v + 1 = shIdx π c (i.succAbove m) := by
      have hmem : delStep i ∈ Finset.univ.filter (fun x : Fin (N + 1) => x.1 < (i.succAbove m).1 ∧ π x = c) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsucc, Fin.val_succ]
        refine ⟨?_, hdel⟩; unfold delStep
        by_cases h0 : i.1 = 0
        · rw [if_pos h0]; simp
        · rw [if_neg h0]; simp; omega
      change v + 1 = (Finset.univ.filter (fun x : Fin (N + 1) => x.1 < (i.succAbove m).1 ∧ π x = c)).card
      rw [← Finset.card_erase_add_one hmem]; congr 1
      unfold v shIdx
      refine Finset.card_bij (fun k _ => (delStep i).succAbove k) ?_
        (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, by simp [(hlim k).mpr hk.1, hk.2]⟩
      · intro x hx
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
        have hxf := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        exact ⟨k, by simp [(hlim k).mp hxf.1, hxf.2], rfl⟩
    have hv_ge : j ≤ v := by
      have hi_lt : i.1 < N + 1 := by omega
      have hpi : π ⟨i.1, hi_lt⟩ = c := by
        rcases hf with ⟨_, h0, hc⟩ | ⟨_, hN, _⟩ | ⟨_, _, _, hc⟩
        · convert hc using 2; exact Fin.ext h0
        · omega
        · exact hc
      have h1 := shIdx_succ π c ⟨i.1, hi_lt⟩
      rw [if_pos hpi, show (⟨i.1, hi_lt⟩ : Fin (N + 1)).castSucc = i from Fin.ext rfl] at h1
      have h2 : shIdx π c (⟨i.1, hi_lt⟩ : Fin (N + 1)).succ ≤ shIdx π c (i.succAbove m) :=
        shIdx_mono π c (Fin.le_def.mpr (by rw [hsucc]; simp; omega))
      change shIdx π c i ≤ v; omega
    rw [if_neg (Nat.not_lt.mpr hv_ge), hv1]

/-! ### Discrete IVT and bijection for `c`-faces -/

private lemma exists_step_with_shIdx {N : ℕ} (π : Fin N → Bool) (c : Bool) (t : ℕ)
    (ht : t < (Finset.univ.filter (fun k : Fin N => π k = c)).card) :
    ∃ r : Fin N, π r = c ∧ shIdx π c r.castSucc = t := by
  have hlast : t < shIdx π c (Fin.last N) := by rwa [shIdx_last]
  let S := Finset.univ.filter (fun m : Fin (N + 1) => t < shIdx π c m)
  have hS : S.Nonempty := ⟨Fin.last N, by simp [S, hlast]⟩
  let m0 := S.min' hS
  have hm0_gt : t < shIdx π c m0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hm0_pos : 0 < m0.1 := by
    by_contra h0; have : m0 = 0 := Fin.ext (by simp; omega); rw [this, shIdx_zero] at hm0_gt; omega
  let r : Fin N := ⟨m0.1 - 1, by omega⟩
  have hr_succ : r.succ = m0 := Fin.ext (by simp [r]; omega)
  have hr_le : shIdx π c r.castSucc ≤ t := by
    by_contra hgt; push_neg at hgt
    have hmem : r.castSucc ∈ S := by simp [S, hgt]
    have hle : m0 ≤ r.castSucc := S.min'_le r.castSucc hmem
    have : m0.1 ≤ r.1 := hle; simp [r] at this; omega
  have hstep := shIdx_succ π c r
  rw [hr_succ] at hstep
  by_cases hrc : π r = c
  · rw [if_pos hrc] at hstep; exact ⟨r, hrc, by omega⟩
  · rw [if_neg hrc, add_zero] at hstep; omega

private lemma card_delStep_eq {N k : ℕ} {c : Bool} {π : Fin (N + 1) → Bool}
    (hπ : (Finset.univ.filter (fun x => π x = c)).card = k + 1)
    {i : Fin (N + 2)} (hf : isFaceOf c π i) :
    (Finset.univ.filter (fun x : Fin N => π ((delStep i).succAbove x) = c)).card = k := by
  have hmem : delStep i ∈ Finset.univ.filter (fun x : Fin (N + 1) => π x = c) := by
    simp [pi_delStep hf]
  have herase : ((Finset.univ.filter (fun x : Fin (N + 1) => π x = c)).erase (delStep i)).card = k := by
    have := Finset.card_erase_add_one hmem; omega
  rw [← herase]
  refine Finset.card_bij (fun x _ => (delStep i).succAbove x) ?_
    (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
  · intro x hx; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, by simpa using hx⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hy).1
    exact ⟨x, by simpa using (Finset.mem_erase.mp hy).2, rfl⟩

private def insertAt {N : ℕ} (d : Fin (N + 1)) (c : Bool) (π' : Fin N → Bool) : Fin (N + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) d c π'

private lemma insertAt_same {N : ℕ} (d : Fin (N + 1)) (c : Bool) (π' : Fin N → Bool) :
    insertAt d c π' d = c :=
  Fin.insertNth_apply_same (α := fun _ => Bool) d c π'

private lemma insertAt_succAbove {N : ℕ} (d : Fin (N + 1)) (c : Bool) (π' : Fin N → Bool) (y : Fin N) :
    insertAt d c π' (d.succAbove y) = π' y :=
  Fin.insertNth_apply_succAbove (α := fun _ => Bool) d c π' y

private lemma card_insertNth_eq {N k : ℕ} {c : Bool} {π' : Fin N → Bool}
    (hπ' : (Finset.univ.filter (fun x => π' x = c)).card = k) (d : Fin (N + 1)) :
    (Finset.univ.filter (fun x : Fin (N + 1) => insertAt d c π' x = c)).card = k + 1 := by
  have hmem : d ∈ Finset.univ.filter (fun x : Fin (N + 1) => insertAt d c π' x = c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, insertAt_same d c π'⟩
  rw [← Finset.card_erase_add_one hmem, ← hπ']
  congr 1; symm
  refine Finset.card_bij (fun y _ => d.succAbove y) ?_
    (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
  · intro y hy
    refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne d y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [insertAt_succAbove]
    exact (Finset.mem_filter.mp hy).2
  · intro x hx
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
    have hxf := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    rw [insertAt_succAbove] at hxf
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxf⟩, rfl⟩

private lemma face_shIdx_zero_eq {N : ℕ} {c : Bool} {π : Fin (N + 1) → Bool} {i : Fin (N + 2)}
    (hf : isFaceOf c π i) (h0 : shIdx π c i = 0) : i.1 = 0 := by
  by_contra hpos
  let p0 : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
  have h1 := shIdx_succ π c p0
  have h2 : p0.succ = i := Fin.ext (by simp [p0]; omega)
  have h3 : π p0 = c := by
    have := pi_delStep hf; unfold delStep at this; rw [if_neg hpos] at this; exact this
  rw [h2, if_pos h3, h0] at h1; omega

private lemma face_shIdx_top_eq {N k : ℕ} {c : Bool} {π : Fin (N + 1) → Bool}
    (hπ : (Finset.univ.filter (fun x => π x = c)).card = k + 1)
    {i : Fin (N + 2)} (hf : isFaceOf c π i) (hk1 : shIdx π c i = k + 1) : i.1 = N + 1 := by
  by_contra hlt
  let p0 : Fin (N + 1) := ⟨i.1, by omega⟩
  have hpi : π p0 = c := by
    rcases hf with ⟨_, h0, hc⟩ | ⟨_, hN, _⟩ | ⟨_, _, _, hc⟩
    · convert hc using 2; exact Fin.ext h0
    · omega
    · exact hc
  have h1 := shIdx_succ π c p0
  rw [if_pos hpi, show p0.castSucc = i from Fin.ext rfl] at h1
  have h2 := shIdx_le_total π c p0.succ
  rw [hπ] at h2; omega

private lemma face_interior_step {N : ℕ} {c : Bool} {π : Fin (N + 1) → Bool} {i : Fin (N + 2)}
    (hf : isFaceOf c π i) (hpos : 0 < i.1) (hlt : i.1 < N + 1) :
    π ((delStep i).succAbove ⟨i.1 - 1, by omega⟩) = c ∧
    shIdx (fun x : Fin N => π ((delStep i).succAbove x)) c (⟨i.1 - 1, by omega⟩ : Fin N).castSucc + 1 =
      shIdx π c i := by
  let r : Fin N := ⟨i.1 - 1, by omega⟩
  let p0 : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
  have hdel : delStep i = p0 := by unfold delStep; rw [if_neg (by omega)]
  constructor
  · have hle : p0 ≤ r.castSucc := Fin.le_def.mpr (by rw [Fin.coe_castSucc])
    rw [hdel, Fin.succAbove_of_le_castSucc p0 r hle]
    rcases hf with ⟨_, h0, _⟩ | ⟨_, hN, _⟩ | ⟨_, _, _, hc⟩
    · omega
    · omega
    · have hreq : r.succ = ⟨i.1, hlt⟩ := Fin.ext (by rw [Fin.val_succ]; simp only [r]; omega)
      rw [hreq]; exact hc
  · change shIdx (fun x : Fin N => π ((delStep i).succAbove x)) c r.castSucc + 1 = shIdx π c i
    have h := shIdx_delStep_eq hf r.castSucc
    have hlt_r : r.castSucc.castSucc < i :=
      Fin.lt_def.mpr (by rw [Fin.coe_castSucc, Fin.coe_castSucc]; simp only [r]; omega)
    have hsucc : i.succAbove r.castSucc = p0.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt i r.castSucc hlt_r]
      exact Fin.ext (by rw [Fin.coe_castSucc, Fin.coe_castSucc, Fin.coe_castSucc])
    have hstep := shIdx_succ π c p0
    have hpi : π p0 = c := by have := pi_delStep hf; rw [hdel] at this; exact this
    have hp0s : p0.succ = i := Fin.ext (by rw [Fin.val_succ]; simp only [p0]; omega)
    rw [hp0s, if_pos hpi] at hstep
    rw [hsucc] at h
    by_cases hlt' : shIdx (fun x : Fin N => π ((delStep i).succAbove x)) c r.castSucc < shIdx π c i
    · rw [if_pos hlt'] at h; omega
    · rw [if_neg hlt'] at h; omega

private lemma face_bij_i_eq {N k : ℕ} {c : Bool}
    {π₁ π₂ : Fin (N + 1) → Bool}
    (hπ₁ : (Finset.univ.filter (fun x => π₁ x = c)).card = k + 1)
    (hπ₂ : (Finset.univ.filter (fun x => π₂ x = c)).card = k + 1)
    {i₁ i₂ : Fin (N + 2)} (hf₁ : isFaceOf c π₁ i₁) (hf₂ : isFaceOf c π₂ i₂)
    (hfun : (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) =
            (fun x : Fin N => π₂ ((delStep i₂).succAbove x)))
    (hj : shIdx π₁ c i₁ = shIdx π₂ c i₂) : i₁ = i₂ := by
  by_cases hj0 : shIdx π₁ c i₁ = 0
  · exact Fin.ext ((face_shIdx_zero_eq hf₁ hj0).trans (face_shIdx_zero_eq hf₂ (hj ▸ hj0)).symm)
  · by_cases hjk : shIdx π₁ c i₁ = k + 1
    · exact Fin.ext ((face_shIdx_top_eq hπ₁ hf₁ hjk).trans (face_shIdx_top_eq hπ₂ hf₂ (hj ▸ hjk)).symm)
    · have hi1_pos : 0 < i₁.1 := by
        by_contra h0; have : i₁ = 0 := Fin.ext (by simp; omega); rw [this, shIdx_zero] at hj0; exact hj0 rfl
      have hi2_pos : 0 < i₂.1 := by
        by_contra h0; have : i₂ = 0 := Fin.ext (by simp; omega); rw [this, shIdx_zero] at hj; exact hj0 hj
      have hi1_lt : i₁.1 < N + 1 := by
        by_contra hge; have : i₁ = Fin.last (N + 1) := Fin.ext (by simp; omega)
        rw [this, shIdx_last, hπ₁] at hjk; exact hjk rfl
      have hi2_lt : i₂.1 < N + 1 := by
        by_contra hge; have : i₂ = Fin.last (N + 1) := Fin.ext (by simp; omega)
        rw [this, shIdx_last, hπ₂] at hj; exact hjk hj
      let r₁ : Fin N := ⟨i₁.1 - 1, by omega⟩
      let r₂ : Fin N := ⟨i₂.1 - 1, by omega⟩
      obtain ⟨hr1_eq, hidx1⟩ := face_interior_step hf₁ hi1_pos hi1_lt
      obtain ⟨hr2_eq, hidx2⟩ := face_interior_step hf₂ hi2_pos hi2_lt
      change shIdx (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) c r₁.castSucc + 1 = shIdx π₁ c i₁ at hidx1
      change shIdx (fun x : Fin N => π₂ ((delStep i₂).succAbove x)) c r₂.castSucc + 1 = shIdx π₂ c i₂ at hidx2
      have hr2_eq' : π₁ ((delStep i₁).succAbove r₂) = c := (congrFun hfun r₂).trans hr2_eq
      rw [← hfun] at hidx2
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (show r₁.1 ≠ r₂.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · have hs := shIdx_succ (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) c r₁
          rw [if_pos hr1_eq] at hs
          have hm := shIdx_mono (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) c
            (Fin.le_def.mpr (by rw [Fin.val_succ, Fin.coe_castSucc]; omega) : r₁.succ ≤ r₂.castSucc)
          omega
        · have hs := shIdx_succ (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) c r₂
          rw [if_pos hr2_eq'] at hs
          have hm := shIdx_mono (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) c
            (Fin.le_def.mpr (by rw [Fin.val_succ, Fin.coe_castSucc]; omega) : r₂.succ ≤ r₁.castSucc)
          omega
      exact Fin.ext (by have := congrArg Fin.val hr_eq; simp [r₁, r₂] at this; omega)

private lemma face_bij_surj {N k : ℕ} (c : Bool) (π' : Fin N → Bool)
    (hπ' : (Finset.univ.filter (fun x => π' x = c)).card = k) (j : Fin (k + 2)) :
    ∃ (π : Fin (N + 1) → Bool) (i : Fin (N + 2)),
      (Finset.univ.filter (fun x => π x = c)).card = k + 1 ∧
      isFaceOf c π i ∧
      (fun x : Fin N => π ((delStep i).succAbove x)) = π' ∧
      shIdx π c i = j.1 := by
  by_cases hj0 : j.1 = 0
  · refine ⟨insertAt (0 : Fin (N + 1)) c π', 0, card_insertNth_eq hπ' 0,
      Or.inl ⟨by omega, rfl, insertAt_same 0 c π'⟩, ?_, by rw [shIdx_zero, hj0]⟩
    funext x
    have hd : delStep (0 : Fin (N + 2)) = (0 : Fin (N + 1)) := by
      unfold delStep; rw [if_pos (Fin.val_zero _)]; rfl
    rw [hd]; exact insertAt_succAbove 0 c π' x
  · by_cases hjk : j.1 = k + 1
    · refine ⟨insertAt (Fin.last N) c π', Fin.last (N + 1), card_insertNth_eq hπ' (Fin.last N),
        Or.inr (Or.inl ⟨by omega, rfl, ?_⟩), ?_,
        by rw [shIdx_last, card_insertNth_eq hπ' (Fin.last N), hjk]⟩
      · have hlast : (⟨N + 1 - 1, by omega⟩ : Fin (N + 1)) = Fin.last N :=
          Fin.ext (by change N + 1 - 1 = N; omega)
        rw [hlast]; exact insertAt_same (Fin.last N) c π'
      · funext x
        have hd : delStep (Fin.last (N + 1)) = Fin.last N := by
          unfold delStep
          rw [if_neg (by intro h; have : N + 1 = 0 := h; omega)]
          exact Fin.ext (by change N + 1 - 1 = N; omega)
        rw [hd]; exact insertAt_succAbove (Fin.last N) c π' x
    · obtain ⟨r, hrc, hidx⟩ := exists_step_with_shIdx π' c (j.1 - 1) (by rw [hπ']; omega)
      have hi_lt : r.1 + 1 < N + 2 := by omega
      have hd : delStep (⟨r.1 + 1, hi_lt⟩ : Fin (N + 2)) = r.castSucc := by
        unfold delStep
        rw [if_neg (by change r.1 + 1 ≠ 0; omega)]
        exact Fin.ext (by rw [Fin.coe_castSucc]; change r.1 + 1 - 1 = r.1; omega)
      have hpi_prev : insertAt r.castSucc c π' ⟨r.1 + 1 - 1, by omega⟩ = c := by
        have h1 : (⟨r.1 + 1 - 1, by omega⟩ : Fin (N + 1)) = r.castSucc :=
          Fin.ext (by rw [Fin.coe_castSucc]; change r.1 + 1 - 1 = r.1; omega)
        rw [h1]; exact insertAt_same r.castSucc c π'
      have hpi_curr : insertAt r.castSucc c π' ⟨r.1 + 1, by omega⟩ = c := by
        have h1 : (⟨r.1 + 1, by omega⟩ : Fin (N + 1)) = r.castSucc.succAbove r := by
          rw [Fin.succAbove_of_le_castSucc r.castSucc r (le_refl _)]
          exact Fin.ext (by rw [Fin.val_succ])
        rw [h1, insertAt_succAbove]; exact hrc
      have hf : isFaceOf c (insertAt r.castSucc c π') ⟨r.1 + 1, hi_lt⟩ :=
        Or.inr (Or.inr ⟨by change 0 < r.1 + 1; omega, by change r.1 + 1 < N + 1; omega,
          hpi_prev, hpi_curr⟩)
      have hfun : (fun x : Fin N =>
          insertAt r.castSucc c π' ((delStep (⟨r.1 + 1, hi_lt⟩ : Fin (N + 2))).succAbove x)) = π' := by
        funext x; rw [hd]; exact insertAt_succAbove r.castSucc c π' x
      refine ⟨insertAt r.castSucc c π', ⟨r.1 + 1, hi_lt⟩,
        card_insertNth_eq hπ' r.castSucc, hf, hfun, ?_⟩
      have h := shIdx_delStep_eq hf r.castSucc
      rw [hfun, hidx] at h
      have hlt_r : r.castSucc.castSucc < (⟨r.1 + 1, hi_lt⟩ : Fin (N + 2)) :=
        Fin.lt_def.mpr (by rw [Fin.coe_castSucc, Fin.coe_castSucc]; change r.1 < r.1 + 1; omega)
      have hsucc : (⟨r.1 + 1, hi_lt⟩ : Fin (N + 2)).succAbove r.castSucc = r.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt (⟨r.1 + 1, hi_lt⟩ : Fin (N + 2)) r.castSucc hlt_r
      rw [hsucc] at h
      have hstep := shIdx_succ (insertAt r.castSucc c π') c r.castSucc
      have hsucc_eq : r.castSucc.succ = (⟨r.1 + 1, hi_lt⟩ : Fin (N + 2)) :=
        Fin.ext (by rw [Fin.val_succ, Fin.coe_castSucc])
      rw [hsucc_eq, if_pos (insertAt_same r.castSucc c π')] at hstep
      by_cases hlt' : j.1 - 1 < shIdx (insertAt r.castSucc c π') c ⟨r.1 + 1, hi_lt⟩
      · rw [if_pos hlt'] at h; omega
      · rw [if_neg hlt'] at h; omega

/-- Bijection between `c`-faces of `(N+1)`-bit sequences (with `k+1` `c`'s) and `(N`-bit sequences
with `k` `c`'s) `× Fin (k + 2)`. -/
lemma face_sum_eq {N k : ℕ} (c : Bool) {M : Type*} [AddCommGroup M]
    (f : (π : Fin (N + 1) → Bool) → (Finset.univ.filter (fun x => π x = c)).card = k + 1 →
         Fin (N + 2) → M)
    (g : (π' : Fin N → Bool) → (Finset.univ.filter (fun x => π' x = c)).card = k →
         Fin (k + 2) → M)
    (hmatch : ∀ (π : Fin (N + 1) → Bool) (hπ : (Finset.univ.filter (fun x => π x = c)).card = k + 1)
        (i : Fin (N + 2)) (_hf : isFaceOf c π i)
        (hπ' : (Finset.univ.filter (fun x : Fin N => π ((delStep i).succAbove x) = c)).card = k),
        f π hπ i = g (fun x => π ((delStep i).succAbove x)) hπ'
          ⟨shIdx π c i, by have := shIdx_le_total π c i; rw [hπ] at this; omega⟩) :
    (∑ p ∈ Finset.univ.filter (fun p : { π : Fin (N + 1) → Bool //
        (Finset.univ.filter (fun x => π x = c)).card = k + 1 } × Fin (N + 2) =>
        isFaceOf c p.1.1 p.2), f p.1.1 p.1.2 p.2) =
    ∑ q : { π' : Fin N → Bool // (Finset.univ.filter (fun x => π' x = c)).card = k } × Fin (k + 2),
      g q.1.1 q.1.2 q.2 := by
  refine Finset.sum_bij
    (fun p hp =>
      let hf := (Finset.mem_filter.mp hp).2
      (⟨fun x => p.1.1 ((delStep p.2).succAbove x), card_delStep_eq p.1.2 hf⟩,
       ⟨shIdx p.1.1 c p.2, by have := shIdx_le_total p.1.1 c p.2; rw [p.1.2] at this; omega⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ⟨⟨π₁, hπ₁⟩, i₁⟩ hp₁ ⟨⟨π₂, hπ₂⟩, i₂⟩ hp₂ heq
    have hf₁ := (Finset.mem_filter.mp hp₁).2
    have hf₂ := (Finset.mem_filter.mp hp₂).2
    have hfun : (fun x : Fin N => π₁ ((delStep i₁).succAbove x)) =
        (fun x : Fin N => π₂ ((delStep i₂).succAbove x)) :=
      congrArg (fun q => q.1.1) heq
    have hj : shIdx π₁ c i₁ = shIdx π₂ c i₂ := congrArg (fun q => q.2.1) heq
    have hi : i₁ = i₂ := face_bij_i_eq hπ₁ hπ₂ hf₁ hf₂ hfun hj
    subst hi
    refine Prod.ext (Subtype.ext ?_) rfl
    funext x
    by_cases hx : x = delStep i₁
    · subst hx; exact (pi_delStep hf₁).trans (pi_delStep hf₂).symm
    · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
      exact congrFun hfun y
  · rintro ⟨⟨π', hπ'⟩, j⟩ _
    obtain ⟨π, i, hπ, hf, hfun, hsh⟩ := face_bij_surj c π' hπ' j
    refine ⟨(⟨π, hπ⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, ?_⟩
    exact Prod.ext (Subtype.ext hfun) (Fin.ext hsh)
  · intro p hp
    exact hmatch p.1.1 p.1.2 p.2 (Finset.mem_filter.mp hp).2
      (card_delStep_eq p.1.2 (Finset.mem_filter.mp hp).2)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1
