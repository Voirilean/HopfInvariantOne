import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase

/-!
# Left-Face Bijection for the Eilenberg–Zilber Shuffle Product

Provides combinatorial helpers for shuffle deletion/insertion and proves `isLeftFace_inj`,
`isLeftFace_surj`, and `isLeftFace_simplex_eq` for the left-face terms in the boundary of
a shuffle simplex.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleLeftFace

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase

noncomputable section

/-- Face inclusion `Δ^n → Δ^m` along a degree equality `m = n + 1`. -/
def faceMapCast {m n : ℕ} (h : m = n + 1) (i : Fin (m + 1)) :
    C(StdSimplex n, StdSimplex m) :=
  SimplexCategory.toTop.map
    (SimplexCategory.δ ⟨i.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk h.symm))

lemma eqToHom_toOrderHom_val {m n : ℕ} (h : m = n) (k : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom k).1 = k.1 := by
  subst h; rfl

def delPos {n : ℕ} (i : Fin (n + 2)) : Fin (n + 1) :=
  ⟨min i.1 n, by omega⟩

def delShuf {n : ℕ} (π : Fin (n + 1) → Bool) (i : Fin (n + 2)) : Fin n → Bool :=
  fun k => π ((delPos i).succAbove k)

def insShuf {n : ℕ} (π' : Fin n → Bool) (pos : Fin (n + 1)) (val : Bool) :
    Fin (n + 1) → Bool := fun k =>
  if h : k.1 < pos.1 then π' ⟨k.1, by have := pos.2; omega⟩
  else if h2 : k.1 = pos.1 then val
  else π' ⟨k.1 - 1, by have := k.2; omega⟩

@[simp] lemma insShuf_self {n : ℕ} (π' : Fin n → Bool) (pos : Fin (n + 1)) (val : Bool) :
    insShuf π' pos val pos = val := by
  simp [insShuf]

@[simp] lemma insShuf_succAbove {n : ℕ} (π' : Fin n → Bool) (pos : Fin (n + 1)) (val : Bool)
    (k : Fin n) : insShuf π' pos val (pos.succAbove k) = π' k := by
  by_cases hlt : k.castSucc < pos
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have h1 : k.1 < pos.1 := hlt
    simp [insShuf, h1]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
    have h1 : pos.1 ≤ k.1 := not_lt.mp hlt
    simp [insShuf, show ¬ k.1 + 1 < pos.1 by omega, show k.1 + 1 ≠ pos.1 by omega]

lemma succAbove_inv {n : ℕ} (p k : Fin (n + 1)) (hk : k ≠ p) :
    ∃ j : Fin n, p.succAbove j = k ∧ j.1 = if k.1 < p.1 then k.1 else k.1 - 1 := by
  by_cases hlt : k.1 < p.1
  · have hkn : k.1 < n := by have := p.2; omega
    refine ⟨⟨k.1, hkn⟩, ?_, by simp [hlt]⟩
    have h1 : (⟨k.1, hkn⟩ : Fin n).castSucc < p := hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
  · have hgt : p.1 < k.1 := by
      have hne : k.1 ≠ p.1 := fun h => hk (Fin.ext h); omega
    have hkn : k.1 - 1 < n := by have := k.2; omega
    refine ⟨⟨k.1 - 1, hkn⟩, ?_, by simp [hlt]⟩
    have h1 : p ≤ (⟨k.1 - 1, hkn⟩ : Fin n).castSucc := by change p.1 ≤ k.1 - 1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1]
    exact Fin.ext (by change k.1 - 1 + 1 = k.1; omega)

lemma shufCount_eq_total {n : ℕ} (π : Fin n → Bool) (b : Bool) :
    shufCount π b n = (Finset.univ.filter (fun k : Fin n => π k = b)).card := by
  unfold shufCount; congr 1; ext k; simp [k.2]

lemma shufCount_del_le {n : ℕ} (π : Fin (n + 1) → Bool) (i : Fin (n + 2))
    (b : Bool) (m : ℕ) (hm : m ≤ (delPos i).1) :
    shufCount (delShuf π i) b m = shufCount π b m := by
  unfold shufCount delShuf
  refine Finset.card_bij (fun k _ => (delPos i).succAbove k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hlt : k.castSucc < delPos i := by change k.1 < (delPos i).1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hk ⊢
    exact ⟨hk.1, hk.2⟩
  · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkn : k.1 < n := by have := (delPos i).2; omega
    have hlt : (⟨k.1, hkn⟩ : Fin n).castSucc < delPos i := by change k.1 < (delPos i).1; omega
    refine ⟨⟨k.1, hkn⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact hk
    · dsimp only; rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl

lemma shufCount_del_ge {n : ℕ} (π : Fin (n + 1) → Bool) (i : Fin (n + 2))
    (b : Bool) (m : ℕ) (hm : (delPos i).1 ≤ m) :
    shufCount π b (m + 1) =
      shufCount (delShuf π i) b m + if π (delPos i) = b then 1 else 0 := by
  let S := Finset.univ.filter (fun k : Fin (n + 1) => k.1 < m + 1 ∧ π k = b)
  let T := Finset.univ.filter (fun k : Fin n => k.1 < m ∧ delShuf π i k = b)
  change S.card = T.card + _
  have hbij : T.card = (S.erase (delPos i)).card := by
    refine Finset.card_bij (fun k _ => (delPos i).succAbove k) ?_ ?_ ?_
    · intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, delShuf] at hk
      refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hk.2⟩
      by_cases hlt : k.castSucc < delPos i
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; change k.1 < m + 1; omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; change k.1 + 1 < m + 1; omega
    · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
    · intro k hk
      have hne : k ≠ delPos i := (Finset.mem_erase.mp hk).1
      have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
      obtain ⟨j, hj, hjval⟩ := succAbove_inv (delPos i) k hne
      refine ⟨j, ?_, hj⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, delShuf, hj]
      refine ⟨?_, hmem.2⟩
      split_ifs at hjval <;> omega
  by_cases hpb : π (delPos i) = b
  · rw [if_pos hpb, hbij]
    exact (Finset.card_erase_add_one
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hpb⟩)).symm
  · rw [if_neg hpb, add_zero, hbij]
    rw [Finset.erase_eq_of_not_mem
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; intro h; exact hpb h.2)]

lemma shufCount_exists_hit {n : ℕ} (π : Fin n → Bool) (b : Bool) (j : ℕ)
    (hj : j ≤ shufCount π b n) :
    ∃ m : Fin (n + 1), shufCount π b m.1 = j := by
  induction n with
  | zero =>
    rw [shufCount_zero] at hj
    exact ⟨0, by rw [show j = 0 by omega]; exact shufCount_zero _ _⟩
  | succ n ih =>
    by_cases htop : j = shufCount π b (n + 1)
    · exact ⟨⟨n + 1, by omega⟩, htop.symm⟩
    · have hstep := shufCount_succ π b n (by omega)
      have hj' : j ≤ shufCount π b n := by split_ifs at hstep <;> omega
      let π' : Fin n → Bool := fun k => π k.castSucc
      have hcnt : ∀ m ≤ n, shufCount π' b m = shufCount π b m := by
        intro m hm
        induction m with
        | zero => simp [shufCount_zero]
        | succ m ihm =>
          rw [shufCount_succ π' b m (by omega), shufCount_succ π b m (by omega), ihm (by omega)]; rfl
      rw [← hcnt n le_rfl] at hj'
      obtain ⟨m, hm⟩ := ih π' hj'
      exact ⟨m.castSucc, by simp only [Fin.coe_castSucc]; rw [← hcnt m.1 (by omega)]; exact hm⟩

/-- Left-face predicate on `(π, i)` for a `(p' + 1, q)`-shuffle (with `p' + q + 1` steps). -/
def IsLeftFace (p' q : ℕ) (x : (Fin (p' + q + 1) → Bool) × Fin (p' + q + 2)) : Prop :=
  (Finset.univ.filter (fun k : Fin (p' + q + 1) => x.1 k = false)).card = p' + 1 ∧
  ((x.2.1 = 0 ∧ x.1 ⟨0, by omega⟩ = false) ∨
   (x.2.1 = p' + q + 1 ∧ x.1 ⟨p' + q, by omega⟩ = false) ∨
   (∃ (h0 : 0 < x.2.1) (hn : x.2.1 < p' + q + 1),
     x.1 ⟨x.2.1 - 1, by omega⟩ = false ∧ x.1 ⟨x.2.1, hn⟩ = false))

lemma isLeftFace_del_false {p' q : ℕ} {x : (Fin (p' + q + 1) → Bool) × Fin (p' + q + 2)}
    (hx : IsLeftFace p' q x) : x.1 (delPos x.2) = false := by
  rcases hx.2 with ⟨h0, hf⟩ | ⟨hn, hf⟩ | ⟨h0, hn, _, hf⟩
  · have : delPos x.2 = ⟨0, by omega⟩ := Fin.ext (by simp [delPos, h0])
    rw [this]; exact hf
  · have : delPos x.2 = ⟨p' + q, by omega⟩ := Fin.ext (by simp [delPos, hn])
    rw [this]; exact hf
  · have : delPos x.2 = ⟨x.2.1, hn⟩ := Fin.ext (by simp [delPos]; omega)
    rw [this]; exact hf

lemma isLeftFace_del_isShuffle {p' q : ℕ} {x : (Fin (p' + q + 1) → Bool) × Fin (p' + q + 2)}
    (hx : IsLeftFace p' q x) : IsShuffle p' q (delShuf x.1 x.2) := by
  have hge := shufCount_del_ge x.1 x.2 false (p' + q) (by have := (delPos x.2).2; omega)
  rw [shufCount_eq_total, shufCount_eq_total, isLeftFace_del_false hx, if_pos rfl, hx.1] at hge
  unfold IsShuffle; omega

lemma isLeftFace_inj {p' q : ℕ} {x₁ x₂ : (Fin (p' + q + 1) → Bool) × Fin (p' + q + 2)}
    (hx₁ : IsLeftFace p' q x₁) (hx₂ : IsLeftFace p' q x₂)
    (hdel : delShuf x₁.1 x₁.2 = delShuf x₂.1 x₂.2)
    (hcnt : shufCount x₁.1 false x₁.2.1 = shufCount x₂.1 false x₂.2.1) :
    x₁ = x₂ := by
  have hchar : ∀ x, IsLeftFace p' q x →
      (shufCount x.1 false x.2.1 = 0 ↔ x.2.1 = 0) ∧
      (shufCount x.1 false x.2.1 = p' + 1 ↔ x.2.1 = p' + q + 1) := by
    intro x hx
    rcases hx.2 with ⟨h0, _⟩ | ⟨hn, _⟩ | ⟨h0, hn, hf1, hf2⟩
    · constructor <;> [simp [h0, shufCount_zero]; (rw [h0, shufCount_zero]; omega)]
    · have htot : shufCount x.1 false (p' + q + 1) = p' + 1 := by rw [shufCount_eq_total]; exact hx.1
      constructor <;> [(rw [hn, htot]; omega); (rw [hn, htot]; simp)]
    · have h1 : shufCount x.1 false x.2.1 = shufCount x.1 false (x.2.1 - 1) + 1 := by
        have hs := shufCount_succ x.1 false (x.2.1 - 1) (by omega)
        rw [show x.2.1 - 1 + 1 = x.2.1 by omega, if_pos hf1] at hs; exact hs
      have h2 : shufCount x.1 false (x.2.1 + 1) = shufCount x.1 false x.2.1 + 1 := by
        rw [shufCount_succ x.1 false x.2.1 hn, if_pos hf2]
      have hle := shufCount_le_card x.1 false (x.2.1 + 1)
      rw [hx.1] at hle; constructor <;> omega
  have hi_eq : x₁.2 = x₂.2 := by
    by_cases h0 : x₁.2.1 = 0
    · exact Fin.ext (by have := (hchar x₂ hx₂).1.mp (hcnt ▸ (hchar x₁ hx₁).1.mpr h0); omega)
    · by_cases hn : x₁.2.1 = p' + q + 1
      · exact Fin.ext (by have := (hchar x₂ hx₂).2.mp (hcnt ▸ (hchar x₁ hx₁).2.mpr hn); omega)
      · have h0' : x₂.2.1 ≠ 0 := fun h => h0 ((hchar x₁ hx₁).1.mp (hcnt.symm ▸ (hchar x₂ hx₂).1.mpr h))
        have hn' : x₂.2.1 ≠ p' + q + 1 := fun h => hn ((hchar x₁ hx₁).2.mp (hcnt.symm ▸ (hchar x₂ hx₂).2.mpr h))
        have hprev : ∀ x, IsLeftFace p' q x → 0 < x.2.1 → x.2.1 < p' + q + 1 →
            shufCount (delShuf x.1 x.2) false (x.2.1 - 1) + 1 = shufCount x.1 false x.2.1 ∧
            shufCount (delShuf x.1 x.2) false x.2.1 = shufCount x.1 false x.2.1 := by
          intro x hx ha hb
          have hdp : (delPos x.2).1 = x.2.1 := by simp [delPos]; omega
          have hf1 : x.1 ⟨x.2.1 - 1, by omega⟩ = false := by
            rcases hx.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hf, _⟩ <;> [omega; omega; exact hf]
          have hs := shufCount_succ x.1 false (x.2.1 - 1) (by omega)
          rw [show x.2.1 - 1 + 1 = x.2.1 by omega, if_pos hf1] at hs
          rw [shufCount_del_le x.1 x.2 false (x.2.1 - 1) (by omega),
            shufCount_del_le x.1 x.2 false x.2.1 (by omega)]
          exact ⟨hs.symm, rfl⟩
        have hp1 := hprev x₁ hx₁ (by omega) (by have := x₁.2.2; omega)
        have hp2 := hprev x₂ hx₂ (by omega) (by have := x₂.2.2; omega)
        rw [hdel] at hp1
        by_contra hne
        have hne' : x₁.2.1 ≠ x₂.2.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hm := shufCount_mono (delShuf x₂.1 x₂.2) false (show x₁.2.1 ≤ x₂.2.1 - 1 by omega); omega
        · have hm := shufCount_mono (delShuf x₂.1 x₂.2) false (show x₂.2.1 ≤ x₁.2.1 - 1 by omega); omega
  ext k
  · by_cases hk : k = delPos x₁.2
    · rw [hk, isLeftFace_del_false hx₁, hi_eq, isLeftFace_del_false hx₂]
    · obtain ⟨j, hj, _⟩ := succAbove_inv (delPos x₁.2) k hk
      have h1 := congrFun hdel j
      simp only [delShuf, hj, ← hi_eq] at h1; exact h1
  · exact congrArg Fin.val hi_eq

lemma isLeftFace_surj {p' q : ℕ} (π' : Fin (p' + q) → Bool) (hπ' : IsShuffle p' q π')
    (j : Fin (p' + 2)) :
    ∃ x : (Fin (p' + q + 1) → Bool) × Fin (p' + q + 2),
      IsLeftFace p' q x ∧ delShuf x.1 x.2 = π' ∧ shufCount x.1 false x.2.1 = j.1 := by
  have htot : shufCount π' false (p' + q) = p' := by rw [shufCount_eq_total]; exact hπ'
  by_cases hj0 : j.1 = 0
  · let π := insShuf π' 0 false
    have hdp0 : delPos (0 : Fin (p' + q + 2)) = 0 := Fin.ext (by simp [delPos])
    have hdel : delShuf π 0 = π' := by ext k; simp [delShuf, hdp0, π, insShuf]
    have hp0 : π 0 = false := by simp [π, insShuf]
    have hcard : (Finset.univ.filter (fun k : Fin (p' + q + 1) => π k = false)).card = p' + 1 := by
      have hge := shufCount_del_ge π 0 false (p' + q) (by simp [hdp0])
      rw [shufCount_eq_total, shufCount_eq_total, hdel, hdp0, hp0, if_pos rfl] at hge
      unfold IsShuffle at hπ'; omega
    exact ⟨(π, 0), ⟨hcard, Or.inl ⟨rfl, hp0⟩⟩, hdel, by simp [shufCount_zero, hj0]⟩
  · by_cases hjtop : j.1 = p' + 1
    · let pos : Fin (p' + q + 1) := ⟨p' + q, by omega⟩
      let π := insShuf π' pos false
      let i : Fin (p' + q + 2) := ⟨p' + q + 1, by omega⟩
      have hdp : delPos i = pos := Fin.ext (by simp [delPos, i, pos])
      have hdel : delShuf π i = π' := by ext k; simp [delShuf, hdp, π, insShuf]
      have hp0 : π pos = false := by simp [π, insShuf]
      have hcard : (Finset.univ.filter (fun k : Fin (p' + q + 1) => π k = false)).card = p' + 1 := by
        have hge := shufCount_del_ge π i false (p' + q) (by simp [hdp, pos])
        rw [shufCount_eq_total, shufCount_eq_total, hdel, hdp, hp0, if_pos rfl] at hge
        unfold IsShuffle at hπ'; omega
      exact ⟨(π, i), ⟨hcard, Or.inr (Or.inl ⟨rfl, hp0⟩)⟩, hdel,
        by change shufCount π false (p' + q + 1) = j.1; rw [shufCount_eq_total, hcard, hjtop]⟩
    · have hjle : j.1 ≤ shufCount π' false (p' + q) := by rw [htot]; omega
      let S := Finset.univ.filter (fun m : Fin (p' + q + 1) => shufCount π' false m.1 = j.1)
      have hSne : S.Nonempty := by
        obtain ⟨m, hm⟩ := shufCount_exists_hit π' false j.1 hjle
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      let m := S.min' hSne
      have hm_mem : shufCount π' false m.1 = j.1 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hm_pos : 0 < m.1 := by
        by_contra h0; push_neg at h0
        rw [show m.1 = 0 by omega, shufCount_zero] at hm_mem; omega
      have hm_prev : shufCount π' false (m.1 - 1) < j.1 := by
        have hlt : (⟨m.1 - 1, by omega⟩ : Fin (p' + q + 1)) < m := by change m.1 - 1 < m.1; omega
        have hnot : (⟨m.1 - 1, by omega⟩ : Fin (p' + q + 1)) ∉ S := fun h =>
          not_le_of_gt hlt (Finset.min'_le S _ h)
        have hne : shufCount π' false (m.1 - 1) ≠ j.1 := by simpa [S] using hnot
        have hle := shufCount_mono π' false (show m.1 - 1 ≤ m.1 by omega); omega
      have hy_prev : π' ⟨m.1 - 1, by omega⟩ = false := by
        have hs := shufCount_succ π' false (m.1 - 1) (by omega)
        rw [show m.1 - 1 + 1 = m.1 by omega] at hs
        by_contra hf; rw [if_neg hf] at hs; omega
      let pos : Fin (p' + q + 1) := ⟨m.1, by omega⟩
      let π := insShuf π' pos false
      let i : Fin (p' + q + 2) := ⟨m.1, by omega⟩
      have hdp : delPos i = pos := Fin.ext (by simp [delPos, i, pos]; omega)
      have hdel : delShuf π i = π' := by ext k; simp [delShuf, hdp, π, insShuf]
      have hp0 : π pos = false := by simp [π, insShuf]
      have hp1 : π ⟨m.1 - 1, by omega⟩ = false := by
        simp [π, insShuf, pos, show m.1 - 1 < m.1 by omega, hy_prev]
      have hcard : (Finset.univ.filter (fun k : Fin (p' + q + 1) => π k = false)).card = p' + 1 := by
        have hge := shufCount_del_ge π i false (p' + q) (by simp [hdp, pos]; omega)
        rw [shufCount_eq_total, shufCount_eq_total, hdel, hdp, hp0, if_pos rfl] at hge
        unfold IsShuffle at hπ'; omega
      refine ⟨(π, i), ⟨hcard, Or.inr (Or.inr ⟨hm_pos, m.2, hp1, hp0⟩)⟩, hdel, ?_⟩
      change shufCount π false m.1 = j.1
      rw [← shufCount_del_le π i false m.1 (by simp [hdp, pos]), hdel, hm_mem]

private lemma isLeftFace_mapL_eq {p' q : ℕ}
    (π : Fin (p' + 1 + q) → Bool) (hπ : IsShuffle (p' + 1) q π)
    (πc : Fin (p' + q + 1) → Bool) (hπc : ∀ k : Fin (p' + q + 1), πc k = π ⟨k.1, by omega⟩)
    (ic : Fin (p' + q + 2)) (hx : IsLeftFace p' q (πc, ic))
    (j : Fin (p' + 2)) (hj : j.1 = shufCount πc false ic.1)
    (heq_dim : p' + q + 1 = p' + 1 + q) :
    (SimplexCategory.δ ic ≫ eqToHom (congrArg SimplexCategory.mk heq_dim)) ≫
      shufMapL π hπ =
    shufMapL (delShuf πc ic) (isLeftFace_del_isShuffle hx) ≫ SimplexCategory.δ j := by
  have hπ' : IsShuffle p' q (delShuf πc ic) := isLeftFace_del_isShuffle hx
  have hdel_f : πc (delPos ic) = false := isLeftFace_del_false hx
  have hcnt_eq : ∀ b n, shufCount πc b n = shufCount π b n := by
    intro b n; unfold shufCount
    refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.1, by rw [← hπc k]; exact hk.2⟩
    · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hk.1, by rw [hπc]; exact hk.2⟩
  ext m
  have hm : m.1 ≤ p' + q := Nat.lt_succ_iff.mp m.2
  have hLHS : (((SimplexCategory.δ ic ≫ eqToHom (congrArg SimplexCategory.mk heq_dim)) ≫
      shufMapL π hπ).toOrderHom m).1 = shufCount πc false (ic.succAbove m).1 := by
    change shufCount π false ((eqToHom (congrArg SimplexCategory.mk heq_dim)).toOrderHom
      (ic.succAbove m)).1 = _
    rw [eqToHom_toOrderHom_val heq_dim, ← hcnt_eq]
  have hRHS : ((shufMapL (delShuf πc ic) hπ' ≫ SimplexCategory.δ j).toOrderHom m).1 =
      (j.succAbove ((shufMapL (delShuf πc ic) hπ').toOrderHom m)).1 := rfl
  rw [hLHS, hRHS]
  generalize hk_def : (shufMapL (delShuf πc ic) hπ').toOrderHom m = k
  have hk_val : k.1 = shufCount (delShuf πc ic) false m.1 := by rw [← hk_def]; rfl
  by_cases hmi : m.castSucc < ic
  · rw [Fin.succAbove_of_castSucc_lt ic m hmi]
    have hmi' : m.1 < ic.1 := hmi
    have hle : m.1 ≤ (delPos ic).1 := by simp only [delPos]; omega
    have hltj : k.castSucc < j := by
      change k.1 < j.1
      rw [hk_val, hj, shufCount_del_le πc ic false m.1 hle]
      rcases hx.2 with ⟨h0, _⟩ | ⟨hn, _⟩ | ⟨h0, hn, hf1, _⟩
      · change ic.1 = 0 at h0; omega
      · change ic.1 = p' + q + 1 at hn
        have hle' := shufCount_le_card (delShuf πc ic) false m.1
        rw [hπ'] at hle'
        rw [shufCount_del_le πc ic false m.1 hle] at hle'
        rw [hn, shufCount_eq_total, hx.1]; omega
      · change 0 < ic.1 at h0; change ic.1 < p' + q + 1 at hn
        have hs := shufCount_succ πc false (ic.1 - 1) (by omega)
        rw [show ic.1 - 1 + 1 = ic.1 by omega, if_pos hf1] at hs
        have hmon := shufCount_mono πc false (show m.1 ≤ ic.1 - 1 by omega)
        omega
    rw [Fin.succAbove_of_castSucc_lt j k hltj]
    change shufCount πc false m.1 = k.1
    rw [hk_val]
    exact (shufCount_del_le πc ic false m.1 hle).symm
  · rw [Fin.succAbove_of_le_castSucc ic m (not_lt.mp hmi)]
    have hge_i : ic.1 ≤ m.1 := not_lt.mp hmi
    have hdp : (delPos ic).1 = ic.1 := by simp only [delPos]; omega
    have hge_j : j ≤ k.castSucc := by
      change j.1 ≤ k.1
      rw [hk_val, hj]
      have hmon := shufCount_mono (delShuf πc ic) false hge_i
      rw [shufCount_del_le πc ic false ic.1 (by omega)] at hmon; exact hmon
    rw [Fin.succAbove_of_le_castSucc j k hge_j]
    change shufCount πc false (m.1 + 1) = k.1 + 1
    rw [hk_val]
    have hs := shufCount_del_ge πc ic false m.1 (by omega)
    rw [hdel_f, if_pos rfl] at hs; exact hs

private lemma isLeftFace_mapR_eq {p' q : ℕ}
    (π : Fin (p' + 1 + q) → Bool) (hπ : IsShuffle (p' + 1) q π)
    (πc : Fin (p' + q + 1) → Bool) (hπc : ∀ k : Fin (p' + q + 1), πc k = π ⟨k.1, by omega⟩)
    (ic : Fin (p' + q + 2)) (hx : IsLeftFace p' q (πc, ic))
    (heq_dim : p' + q + 1 = p' + 1 + q) :
    (SimplexCategory.δ ic ≫ eqToHom (congrArg SimplexCategory.mk heq_dim)) ≫
      shufMapR π hπ = shufMapR (delShuf πc ic) (isLeftFace_del_isShuffle hx) := by
  have hdel_f : πc (delPos ic) = false := isLeftFace_del_false hx
  have hcnt_eq : ∀ b n, shufCount πc b n = shufCount π b n := by
    intro b n; unfold shufCount
    refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.1, by rw [← hπc k]; exact hk.2⟩
    · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hk.1, by rw [hπc]; exact hk.2⟩
  ext m
  have hm : m.1 ≤ p' + q := Nat.lt_succ_iff.mp m.2
  have hLHS : (((SimplexCategory.δ ic ≫ eqToHom (congrArg SimplexCategory.mk heq_dim)) ≫
      shufMapR π hπ).toOrderHom m).1 = shufCount πc true (ic.succAbove m).1 := by
    change shufCount π true ((eqToHom (congrArg SimplexCategory.mk heq_dim)).toOrderHom
      (ic.succAbove m)).1 = _
    rw [eqToHom_toOrderHom_val heq_dim, ← hcnt_eq]
  rw [hLHS]
  change _ = shufCount (delShuf πc ic) true m.1
  by_cases hmi : m.castSucc < ic
  · rw [Fin.succAbove_of_castSucc_lt ic m hmi]
    have hmi' : m.1 < ic.1 := hmi
    have hle : m.1 ≤ (delPos ic).1 := by simp only [delPos]; omega
    exact (shufCount_del_le πc ic true m.1 hle).symm
  · rw [Fin.succAbove_of_le_castSucc ic m (not_lt.mp hmi)]
    have hge_i : ic.1 ≤ m.1 := not_lt.mp hmi
    have hdp : (delPos ic).1 = ic.1 := by simp only [delPos]; omega
    have hs := shufCount_del_ge πc ic true m.1 (by omega)
    rw [hdel_f] at hs; simpa using hs

lemma isLeftFace_simplex_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p' q : ℕ} (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y q)
    (π : Fin (p' + 1 + q) → Bool) (hπ : IsShuffle (p' + 1) q π)
    (i : Fin (p' + 1 + q + 1))
    (hx : IsLeftFace p' q (fun k => π ⟨k.1, by omega⟩, ⟨i.1, by omega⟩)) :
    let πc : Fin (p' + q + 1) → Bool := fun k => π ⟨k.1, by omega⟩
    let ic : Fin (p' + q + 2) := ⟨i.1, by omega⟩
    let j : Fin (p' + 2) := ⟨shufCount πc false ic.1, by
      have hle := shufCount_le_card πc false ic.1; rw [hx.1] at hle; omega⟩
    (shufSimplex π hπ σ τ).comp (faceMapCast (by omega : p' + 1 + q = p' + q + 1) i) =
      shufSimplex (delShuf πc ic) (isLeftFace_del_isShuffle hx) (σ.comp (faceMap j)) τ := by
  intro πc ic j
  have hL := isLeftFace_mapL_eq π hπ πc (fun _ => rfl) ic hx j rfl (by omega)
  have hR := isLeftFace_mapR_eq π hπ πc (fun _ => rfl) ic hx (by omega)
  ext t
  · change σ ((SimplexCategory.toTop.map (SimplexCategory.δ ic ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : p' + q + 1 = p' + 1 + q))) ≫
        SimplexCategory.toTop.map (shufMapL π hπ)) t) =
      σ ((SimplexCategory.toTop.map (shufMapL (delShuf πc ic) (isLeftFace_del_isShuffle hx)) ≫
        SimplexCategory.toTop.map (SimplexCategory.δ j)) t)
    rw [← Functor.map_comp, ← Functor.map_comp, hL]
  · change τ ((SimplexCategory.toTop.map (SimplexCategory.δ ic ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : p' + q + 1 = p' + 1 + q))) ≫
        SimplexCategory.toTop.map (shufMapR π hπ)) t) =
      τ (SimplexCategory.toTop.map (shufMapR (delShuf πc ic) (isLeftFace_del_isShuffle hx)) t)
    rw [← Functor.map_comp, hR]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleLeftFace
