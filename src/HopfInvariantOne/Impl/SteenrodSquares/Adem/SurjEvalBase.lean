import HopfInvariantOne.Impl.SteenrodSquares.Adem.TableRedComp
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordCoboundary

/-!
# Evaluation of the Surjection Operad on Simplicial Cochains (Base)

Parts 1–3 of `SurjEval`:
1. `surjEval`, `surjEval_surjProj`, `surjEval_mapWordLinear`, `surjEval_surjDiff`.
2. Parameterizing `surjSplits` by monotone functions `splitBy`, `splitLo`, `splitHi`.
3. Block indexing `interleaveBlock`, `blockLen`, `blockStart`, `compWord`, `compWord_getElem`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares

attribute [local instance] Classical.propDecidable

/-! ### Part 1: `surjEval`, `surjProj`, `Σ₄`-invariance, and `surjDiff` -/

/-- Evaluation of a surjection chain on 4 copies of a `ZMod 2` vertex function `a`. -/
noncomputable def surjEval (n N : ℕ) (a : Finset (Fin N) → ZMod 2) :
    SurjChain →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun w : List (Fin 4) =>
    wordAction w n n N a a

lemma surjEval_single (n N : ℕ) (a : Finset (Fin N) → ZMod 2) (w : List (Fin 4)) :
    surjEval n N a (Finsupp.single w 1) = wordAction w n n N a a := by
  simp [surjEval]

lemma surjEval_wordsChain (n N : ℕ) (a : Finset (Fin N) → ZMod 2) (ws : List (List (Fin 4))) :
    surjEval n N a (wordsChain ws) = (ws.map fun w => wordAction w n n N a a).sum := by
  induction ws with
  | nil => simp [wordsChain]
  | cons w ws ih =>
    simp only [wordsChain, List.map_cons, List.sum_cons, LinearMap.map_add, surjEval_single]
    rw [show (List.map (fun w => Finsupp.single w (1 : ZMod 2)) ws).sum = wordsChain ws from rfl, ih]

/-- `wordAction` vanishes on words that are not non-degenerate surjections onto `Fin 4`. -/
lemma wordAction_eq_zero_of_not_good (w : List (Fin 4)) (n N : ℕ)
    (a : Finset (Fin N) → ZMod 2) (hng : ¬ IsGoodWord w) :
    wordAction w n n N a a = 0 := by
  unfold wordAction
  apply Finset.sum_eq_zero
  intro t _
  split_ifs with hN hcond
  · exfalso
    rcases hcond with ⟨hmono, _, _, hdisj, hc0, hc1, hc2, hc3⟩
    apply hng
    refine ⟨fun l _ => ?_, fun i hi => ?_⟩
    · by_contra hnot
      have hempty : wordUnion w t l = ∅ := by
        ext x
        simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.not_mem_empty, iff_false]
        rintro ⟨j, hj, _, _⟩
        exact hnot (hj ▸ List.get_mem w j)
      have hcard0 : (wordUnion w t l).card = 0 := by rw [hempty]; rfl
      fin_cases l
      · change (wordUnion w t f0).card = 0 at hcard0; omega
      · change (wordUnion w t f1).card = 0 at hcard0; omega
      · change (wordUnion w t f2).card = 0 at hcard0; omega
      · change (wordUnion w t f3).card = 0 at hcard0; omega
    · intro heq
      let j : Fin w.length := ⟨i, by omega⟩
      let j' : Fin w.length := ⟨i + 1, hi⟩
      have hne : j ≠ j' := by intro h; have := congrArg Fin.val h; dsimp [j, j'] at this; omega
      have hget : w.get j = w.get j' := by
        simpa [List.get_eq_getElem, j, j'] using heq
      have hd := hdisj j j' hne hget
      have h1 : t j.succ ∈ cutInterval t j := by
        simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hmono (Fin.castSucc_le_succ j), le_rfl⟩
      have h2 : t j.succ ∈ cutInterval t j' := by
        simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_idx : j'.castSucc = j.succ := Fin.ext rfl
        rw [heq_idx]
        exact ⟨le_rfl, hmono (Fin.castSucc_le_succ j' |>.trans (by rfl))⟩
      exact Finset.disjoint_left.mp hd h1 h2
  · rfl
  · rfl

lemma surjEval_surjProj (n N : ℕ) (a : Finset (Fin N) → ZMod 2) (c : SurjChain) :
    surjEval n N a (surjProj c) = surjEval n N a c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [LinearMap.map_add, hx, hy]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [surjProj, surjProjRem_single]
    split_ifs with hg
    · rfl
    · rw [LinearMap.map_zero, surjEval_single]
      exact (wordAction_eq_zero_of_not_good w n N a hg).symm

/-- `wordAction` is invariant under permuting the 4 labels when all 4 inputs are equal. -/
lemma wordAction_map_perm (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)) (n N : ℕ)
    (a : Finset (Fin N) → ZMod 2) :
    wordAction (w.map σ) n n N a a = wordAction w n n N a a := by
  unfold wordAction
  have hlen : (w.map σ).length = w.length := List.length_map _ _
  refine Finset.sum_nbij (fun t : Fin ((w.map σ).length + 1) → Fin N =>
      fun k : Fin (w.length + 1) => t ⟨k.1, by omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun t₁ _ t₂ _ heq => by
      funext k
      have := congrFun heq ⟨k.1, by omega⟩
      exact this)
    (fun t _ => ⟨fun k => t ⟨k.1, by omega⟩, Finset.mem_univ _, by funext k; rfl⟩)
    (fun t _ => ?_)
  dsimp only
  by_cases hN : 0 < N
  · rw [dif_pos hN, dif_pos hN]
    let t' : Fin (w.length + 1) → Fin N := fun k => t ⟨k.1, by omega⟩
    have hunion : ∀ l : Fin 4, wordUnion (w.map σ) t l = wordUnion w t' (σ.symm l) := by
      intro l
      ext x
      simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, h1, h2⟩
        refine ⟨⟨j.1, by omega⟩, ?_, h1, h2⟩
        simp only [List.get_eq_getElem, List.getElem_map] at hj ⊢
        exact ((σ.symm_apply_eq).mpr hj.symm).symm
      · rintro ⟨j, hj, h1, h2⟩
        refine ⟨⟨j.1, by omega⟩, ?_, h1, h2⟩
        simp only [List.get_eq_getElem, List.getElem_map] at hj ⊢
        exact ((σ.symm_apply_eq).mp hj.symm).symm
    have hcond_iff :
        (Monotone t ∧
          t ⟨0, Nat.succ_pos (w.map σ).length⟩ = ⟨0, hN⟩ ∧
          t ⟨(w.map σ).length, Nat.lt_succ_self (w.map σ).length⟩ =
            ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin (w.map σ).length, j ≠ j' → (w.map σ).get j = (w.map σ).get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ∧
          (wordUnion (w.map σ) t f0).card = n + 1 ∧
          (wordUnion (w.map σ) t f1).card = n + 1 ∧
          (wordUnion (w.map σ) t f2).card = n + 1 ∧
          (wordUnion (w.map σ) t f3).card = n + 1) ↔
        (Monotone t' ∧
          t' ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hN⟩ ∧
          t' ⟨w.length, Nat.lt_succ_self w.length⟩ =
            ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
            Disjoint (cutInterval t' j) (cutInterval t' j')) ∧
          (wordUnion w t' f0).card = n + 1 ∧
          (wordUnion w t' f1).card = n + 1 ∧
          (wordUnion w t' f2).card = n + 1 ∧
          (wordUnion w t' f3).card = n + 1) := by
      have hmono_iff : Monotone t ↔ Monotone t' := by
        constructor
        · intro h a b hab; exact h hab
        · intro h a b hab; exact h (a := ⟨a.1, by omega⟩) (b := ⟨b.1, by omega⟩) hab
      have h0_eq : t ⟨0, Nat.succ_pos (w.map σ).length⟩ = t' ⟨0, Nat.succ_pos w.length⟩ := rfl
      have hlast_eq : t ⟨(w.map σ).length, Nat.lt_succ_self (w.map σ).length⟩ =
          t' ⟨w.length, Nat.lt_succ_self w.length⟩ := by
        dsimp [t']; congr 1; exact Fin.ext hlen
      have hdisj_iff :
          (∀ j j' : Fin (w.map σ).length, j ≠ j' → (w.map σ).get j = (w.map σ).get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ↔
          (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
            Disjoint (cutInterval t' j) (cutInterval t' j')) := by
        constructor
        · intro h j j' hne hget
          have h1 := h ⟨j.1, by omega⟩ ⟨j'.1, by omega⟩
            (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
            (by simp only [List.get_eq_getElem, List.getElem_map] at hget ⊢; exact congrArg σ hget)
          exact h1
        · intro h j j' hne hget
          have h1 := h ⟨j.1, by omega⟩ ⟨j'.1, by omega⟩
            (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
            (by simp only [List.get_eq_getElem, List.getElem_map] at hget ⊢; exact σ.injective hget)
          exact h1
      have hcard_iff :
          ((wordUnion (w.map σ) t f0).card = n + 1 ∧
           (wordUnion (w.map σ) t f1).card = n + 1 ∧
           (wordUnion (w.map σ) t f2).card = n + 1 ∧
           (wordUnion (w.map σ) t f3).card = n + 1) ↔
          ((wordUnion w t' f0).card = n + 1 ∧
           (wordUnion w t' f1).card = n + 1 ∧
           (wordUnion w t' f2).card = n + 1 ∧
           (wordUnion w t' f3).card = n + 1) := by
        have hall1 : ((wordUnion (w.map σ) t f0).card = n + 1 ∧
            (wordUnion (w.map σ) t f1).card = n + 1 ∧
            (wordUnion (w.map σ) t f2).card = n + 1 ∧
            (wordUnion (w.map σ) t f3).card = n + 1) ↔
            ∀ l : Fin 4, (wordUnion (w.map σ) t l).card = n + 1 := by
          constructor
          · rintro ⟨h0, h1, h2, h3⟩ l; fin_cases l <;> assumption
          · intro h; exact ⟨h f0, h f1, h f2, h f3⟩
        have hall2 : ((wordUnion w t' f0).card = n + 1 ∧
            (wordUnion w t' f1).card = n + 1 ∧
            (wordUnion w t' f2).card = n + 1 ∧
            (wordUnion w t' f3).card = n + 1) ↔
            ∀ l : Fin 4, (wordUnion w t' l).card = n + 1 := by
          constructor
          · rintro ⟨h0, h1, h2, h3⟩ l; fin_cases l <;> assumption
          · intro h; exact ⟨h f0, h f1, h f2, h f3⟩
        rw [hall1, hall2]
        constructor
        · intro h l
          have := h (σ l)
          rw [hunion (σ l), Equiv.symm_apply_apply] at this
          exact this
        · intro h l
          rw [hunion l]
          exact h (σ.symm l)
      rw [hmono_iff, h0_eq, hlast_eq, hdisj_iff, hcard_iff]
    simp only [hcond_iff]
    split_ifs with h1
    · have hprod : ∀ g : Fin 4 → ZMod 2, g f0 * g f1 * g f2 * g f3 = ∏ l : Fin 4, g l := by
        intro g
        rw [Fin.prod_univ_four]
        rfl
      rw [hprod (fun l => a (wordUnion (w.map σ) t l)),
          hprod (fun l => a (wordUnion w t' l))]
      simp_rw [hunion]
      exact Equiv.prod_comp σ.symm (fun l => a (wordUnion w t' l))
    · rfl
  · rw [dif_neg hN, dif_neg hN]

theorem surjEval_mapWordLinear (n N : ℕ) (a : Finset (Fin N) → ZMod 2)
    (σ : Equiv.Perm (Fin 4)) (c : SurjChain) :
    surjEval n N a (mapWordLinear σ c) = surjEval n N a c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [LinearMap.map_add, hx, hy]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [mapWordLinear_single, surjEval_single, surjEval_single]
    exact wordAction_map_perm w σ n N a

private lemma eraseIdx_eq_take_drop (w : List (Fin 4)) (k : ℕ) :
    w.eraseIdx k = w.take k ++ w.drop (k + 1) := by
  induction w generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' => simp [List.eraseIdx_cons_succ, ih]

private lemma sum_map_range_eq_fin {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ j : Fin m, f j.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem surjEval_surjDiff (n N : ℕ) (a : Finset (Fin (N + 1)) → ZMod 2)
    (ha : IsCocycleData n (N + 1) a) (c : SurjChain) :
    surjEval n (N + 1) a (surjDiff c) =
      ∑ v : Fin (N + 1), surjEval n N (restrictData v a) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [LinearMap.map_add, hx, hy, Finset.sum_add_distrib]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul]
    simp_rw [LinearMap.map_smul, ← Finset.smul_sum]
    congr 1
    rw [surjDiff, surjDiffRem_single, map_sum]
    have h1 : (∑ j : Fin w.length,
        surjEval n (N + 1) a (surjProjRem Finset.univ (Finsupp.single (w.eraseIdx j.1) 1))) =
        boundaryAction w n n (N + 1) a a := by
      unfold boundaryAction wordBoundary
      rw [List.map_map, sum_map_range_eq_fin]
      refine Finset.sum_congr rfl fun j _ => ?_
      change surjEval n (N + 1) a (surjProj (Finsupp.single (w.eraseIdx j.1) 1)) =
        wordAction (w.take j.1 ++ w.drop (j.1 + 1)) n n (N + 1) a a
      rw [surjEval_surjProj, surjEval_single, eraseIdx_eq_take_drop]
    rw [h1]
    simp_rw [surjEval_single]
    exact (HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.word_coboundary
      w n n N a a ha ha).symm

/-! ### Part 2: Parameterizing `surjSplits` by monotone functions -/

/-- Split a nonempty word `w` at monotone boundary indices `f : Fin m → Fin w.length`
into `m + 1` overlapping nonempty pieces. -/
def splitBy : ∀ {m : ℕ} (w : List (Fin 4)), (Fin m → Fin w.length) → List (List (Fin 4))
  | 0, w, _ => [w]
  | m + 1, w, f =>
    w.take ((f 0).1 + 1) ::
      splitBy (w.drop (f 0).1) (fun j : Fin m =>
        ⟨(f j.succ).1 - (f 0).1, by
          rw [List.length_drop]
          have h1 := (f j.succ).2; have h2 := (f 0).2; omega⟩)

lemma splitBy_length {m : ℕ} (w : List (Fin 4)) (f : Fin m → Fin w.length) :
    (splitBy w f).length = m + 1 := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => simp [splitBy, ih]

lemma splitBy_cons_zero {m : ℕ} (a : Fin 4) (rest : List (Fin 4))
    (f : Fin m → Fin (a :: rest).length) :
    splitBy (a :: rest) (Fin.cons ⟨0, Nat.succ_pos _⟩ f) =
      [a] :: splitBy (a :: rest) f := by
  simp only [splitBy, Fin.cons_zero, List.take_succ_cons, List.take_zero, List.drop_zero,
    Nat.sub_zero, Fin.cons_succ]
  rfl

lemma splitBy_cons_succ {m : ℕ} (a : Fin 4) (rest : List (Fin 4))
    (f : Fin (m + 1) → Fin rest.length) :
    splitBy (a :: rest) (fun j => (f j).succ) =
      match splitBy rest f with
      | [] => []
      | p :: ps => (a :: p) :: ps := by
  simp only [splitBy, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons,
    Nat.add_sub_add_right]

lemma sum_surjSplits {M : Type*} [AddCommMonoid M] (m : ℕ) (w : List (Fin 4)) (hw : w ≠ [])
    (g : List (List (Fin 4)) → M) :
    ((surjSplits m w).map g).sum =
      ∑ f : Fin m → Fin w.length, if Monotone f then g (splitBy w f) else 0 := by
  induction m generalizing w g with
  | zero =>
    cases w with
    | nil => exact absurd rfl hw
    | cons a rest =>
      simp only [surjSplits, List.map_singleton, List.sum_singleton]
      have huniq : (Finset.univ : Finset (Fin 0 → Fin (a :: rest).length)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      have hmono0 : Monotone (Fin.elim0 : Fin 0 → Fin (a :: rest).length) := fun i => i.elim0
      rw [huniq, Finset.sum_singleton, if_pos hmono0]
      rfl
  | succ m ih =>
    induction w generalizing g with
    | nil => exact absurd rfl hw
    | cons a rest ihw =>
      cases rest with
      | nil =>
        simp only [surjSplits, List.map_map, Function.comp_def]
        rw [ih [a] (List.cons_ne_nil _ _) (fun x => g ([a] :: x))]
        have huniq1 : (Finset.univ : Finset (Fin m → Fin 1)) = {fun _ => 0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i; exact Fin.eq_zero _
        have huniq2 : (Finset.univ : Finset (Fin (m + 1) → Fin 1)) = {fun _ => 0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i; exact Fin.eq_zero _
        change (∑ f : Fin m → Fin 1, if Monotone f then g ([a] :: splitBy [a] f) else 0) =
          ∑ f : Fin (m + 1) → Fin 1, if Monotone f then g (splitBy [a] f) else 0
        rw [huniq1, huniq2, Finset.sum_singleton, Finset.sum_singleton,
          if_pos monotone_const, if_pos monotone_const]
        have hsp : splitBy [a] (fun _ : Fin (m + 1) => (0 : Fin 1)) =
            [a] :: splitBy [a] (fun _ : Fin m => (0 : Fin 1)) := by
          simp [splitBy]
        rw [hsp]
      | cons b rest' =>
        simp only [surjSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
        have h1 := ih (a :: b :: rest') (List.cons_ne_nil _ _) (fun x => g ([a] :: x))
        rw [h1, ihw (List.cons_ne_nil _ _) _]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin (m + 1) → Fin (a :: b :: rest').length => (f 0).1 = 0)]
        congr 1
        · refine Finset.sum_nbij (fun f' : Fin m → Fin (a :: b :: rest').length =>
              Fin.cons ⟨0, Nat.succ_pos _⟩ f')
            (fun f' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            (fun f₁ _ f₂ _ h => by
              funext j
              have := congrFun h j.succ
              simpa using this)
            (fun f hf => by
              rw [Finset.mem_coe, Finset.mem_filter] at hf
              refine ⟨fun j => f j.succ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
              funext i
              refine Fin.cases ?_ (fun j => rfl) i
              exact Fin.ext hf.2.symm)
            (fun f' _ => ?_)
          have hm_iff : Monotone f' ↔ Monotone (Fin.cons (⟨0, Nat.succ_pos _⟩ : Fin (a :: b :: rest').length) f') := by
            constructor
            · intro hf i j hij
              cases i using Fin.cases with
              | zero => exact Fin.zero_le _
              | succ i' =>
                cases j using Fin.cases with
                | zero => exact absurd (le_antisymm hij (Fin.zero_le _)) (Fin.succ_ne_zero i')
                | succ j' => exact hf (Fin.succ_le_succ_iff.mp hij)
            · intro hf i j hij
              exact hf (Fin.succ_le_succ_iff.mpr hij)
          rw [splitBy_cons_zero]
          by_cases h : Monotone f'
          · rw [if_pos h, if_pos (hm_iff.mp h)]
          · rw [if_neg h, if_neg (mt hm_iff.mpr h)]
        · symm
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun f => Monotone f)]
          have hzero : (∑ f ∈ (Finset.univ.filter fun f : Fin (m + 1) → Fin (a :: b :: rest').length => ¬(f 0).1 = 0).filter (fun f => ¬Monotone f),
              if Monotone f then g (splitBy (a :: b :: rest') f) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro f hf
            rw [if_neg (Finset.mem_filter.mp hf).2]
          rw [hzero, add_zero]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => Monotone f)]
          conv_lhs => arg 2; rw [Finset.sum_eq_zero fun f hf => if_neg (Finset.mem_filter.mp hf).2]
          rw [add_zero]
          refine Finset.sum_nbij (fun f' : Fin (m + 1) → Fin (b :: rest').length =>
              fun j => (f' j).succ)
            (fun f' hf' => by
              rw [Finset.mem_filter, Finset.mem_filter]
              refine ⟨⟨Finset.mem_univ _, by simp⟩, fun i j hij => Fin.succ_le_succ_iff.mpr ((Finset.mem_filter.mp hf').2 hij)⟩)
            (fun f₁ _ f₂ _ h => by
              funext j
              exact Fin.succ_injective _ (congrFun h j))
            (fun f hf => by
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hf
              have hpos : ∀ j, 0 < (f j).1 := fun j => by
                have h0 : 0 < (f 0).1 := Nat.pos_of_ne_zero hf.1.2
                have hle : (f 0).1 ≤ (f j).1 := hf.2 (Fin.zero_le j)
                omega
              let f' : Fin (m + 1) → Fin (b :: rest').length := fun j =>
                ⟨(f j).1 - 1, by have := (f j).2; have := hpos j; simp at *; omega⟩
              refine ⟨f', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩), ?_⟩
              · have h1 := hf.2 hij; have h2 := hpos i; have h3 := hpos j
                show (f i).1 - 1 ≤ (f j).1 - 1; omega
              · funext j; apply Fin.ext; dsimp [f']; have := hpos j; omega)
            (fun f' hf' => ?_)
          have hm' : Monotone f' := (Finset.mem_filter.mp hf').2
          have hm : Monotone (fun j => (f' j).succ) := fun i j hij => Fin.succ_le_succ_iff.mpr (hm' hij)
          rw [if_pos hm', if_pos hm, splitBy_cons_succ]
          rfl

/-- Explicit slice formula for the `k`-th piece of `splitBy w f` when `Monotone f`. -/
def splitLo {m L : ℕ} (f : Fin m → Fin L) (k : Fin (m + 1)) : ℕ :=
  if hk : k.1 = 0 then 0 else (f ⟨k.1 - 1, by omega⟩).1

def splitHi {m L : ℕ} (f : Fin m → Fin L) (k : Fin (m + 1)) : ℕ :=
  if hk : k.1 = m then L - 1 else (f ⟨k.1, by omega⟩).1

lemma splitLo_le_splitHi {m L : ℕ} (hL : 0 < L) {f : Fin m → Fin L} (hf : Monotone f)
    (k : Fin (m + 1)) : splitLo f k ≤ splitHi f k := by
  unfold splitLo splitHi
  split_ifs with h0 hm
  · omega
  · exact Nat.zero_le _
  · have := (f ⟨k.1 - 1, by omega⟩).2; omega
  · exact hf (by show k.1 - 1 ≤ k.1; omega)

lemma splitHi_lt {m L : ℕ} (hL : 0 < L) (f : Fin m → Fin L) (k : Fin (m + 1)) :
    splitHi f k < L := by
  unfold splitHi
  split_ifs with hm
  · omega
  · exact (f ⟨k.1, by omega⟩).2

lemma splitBy_getElem {m : ℕ} (w : List (Fin 4)) (hw : w ≠ [])
    {f : Fin m → Fin w.length} (hf : Monotone f) (k : Fin (m + 1)) :
    (splitBy w f)[k.1]'(by rw [splitBy_length]; exact k.2) =
      (w.drop (splitLo f k)).take (splitHi f k - splitLo f k + 1) := by
  induction m generalizing w with
  | zero =>
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    have hpos := List.length_pos_of_ne_nil hw
    simp only [splitBy, splitLo, splitHi, Fin.val_zero, ↓reduceDIte, List.getElem_cons_zero,
      List.drop_zero, Nat.sub_zero]
    rw [show w.length - 1 + 1 = w.length by omega, List.take_length]
  | succ m ih =>
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp only [splitBy, splitLo, splitHi, Fin.val_zero, ↓reduceDIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, List.getElem_cons_zero,
        List.drop_zero, Nat.sub_zero]
      rfl
    · simp only [splitBy, Fin.val_succ, List.getElem_cons_succ]
      let f' : Fin m → Fin (w.drop (f 0).1).length := fun j =>
        ⟨(f j.succ).1 - (f 0).1, by
          rw [List.length_drop]; have := (f j.succ).2; have := (f 0).2; omega⟩
      have hf' : Monotone f' := fun i j hij => by
        show (f i.succ).1 - (f 0).1 ≤ (f j.succ).1 - (f 0).1
        have h1 : (f i.succ).1 ≤ (f j.succ).1 := hf (Fin.succ_le_succ_iff.mpr hij)
        omega
      have hw' : w.drop (f 0).1 ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_drop, List.length_nil] at this
        have := (f 0).2; omega
      rw [ih (w.drop (f 0).1) hw' hf' k']
      rw [List.drop_drop]
      have hlo : (f 0).1 + splitLo f' k' = splitLo f k'.succ := by
        unfold splitLo
        by_cases hk'0 : k'.1 = 0
        · simp only [hk'0, ↓reduceDIte, add_zero, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, Nat.add_sub_cancel]
          rfl
        · simp only [hk'0, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, Nat.add_sub_cancel]
          dsimp [f']
          have hge : (f 0).1 ≤ (f k').1 := hf (Fin.zero_le _)
          have heq : (⟨k'.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = k' := Fin.ext (by dsimp; omega)
          rw [heq]; omega
      have hhi : (f 0).1 + splitHi f' k' = splitHi f k'.succ := by
        unfold splitHi
        by_cases hk'm : k'.1 = m
        · simp only [hk'm, ↓reduceDIte, Fin.val_succ, List.length_drop]
          have := (f 0).2; omega
        · simp only [hk'm, ↓reduceDIte, Fin.val_succ, add_left_inj]
          dsimp [f']
          have hge : (f 0).1 ≤ (f ⟨k'.1 + 1, by omega⟩).1 := hf (Fin.zero_le _)
          omega
      rw [hlo, show splitHi f' k' - splitLo f' k' = splitHi f k'.succ - splitLo f k'.succ by omega]

lemma splitBy_piece_length {m : ℕ} (w : List (Fin 4)) (hw : w ≠ [])
    {f : Fin m → Fin w.length} (hf : Monotone f) (k : Fin (m + 1)) :
    ((splitBy w f)[k.1]'(by rw [splitBy_length]; exact k.2)).length =
      splitHi f k - splitLo f k + 1 := by
  rw [splitBy_getElem w hw hf k, List.length_take, List.length_drop]
  have hpos := List.length_pos_of_ne_nil hw
  have hhi := splitHi_lt hpos f k
  have hle := splitLo_le_splitHi hpos hf k
  omega

/-! ### Part 3: Block indexing for `interleave false spA spB` -/

/-- The `r + 2` blocks of `interleave false spA spB`, indexed by `b : Fin (r + 2)`. -/
def interleaveBlock (r : ℕ) (spA spB : List (List (Fin 4)))
    (hA : spA.length = (r + 1) / 2 + 1) (hB : spB.length = r / 2 + 1)
    (b : Fin (r + 2)) : List (Fin 4) :=
  if h : b.1 % 2 = 0 then
    spA[b.1 / 2]'(by have := b.2; omega)
  else
    spB[b.1 / 2]'(by have := b.2; omega)

lemma interleave_eq_flatten_blocks (r : ℕ) (spA spB : List (List (Fin 4)))
    (hA : spA.length = (r + 1) / 2 + 1) (hB : spB.length = r / 2 + 1) :
    interleave false spA spB =
      ((List.finRange (r + 2)).map (interleaveBlock r spA spB hA hB)).flatten := by
  suffices ∀ (b0 : Bool) (r : ℕ) (spA spB : List (List (Fin 4)))
      (hA : spA.length = (if b0 then r / 2 else (r + 1) / 2) + 1)
      (hB : spB.length = (if b0 then (r + 1) / 2 else r / 2) + 1),
      interleave b0 spA spB =
        ((List.finRange (r + 2)).map fun b : Fin (r + 2) =>
          if h : ((b.1 % 2 == 0) != b0) = true then spA[b.1 / 2]'(by have := b.2; cases b0 <;> simp at h hA ⊢ <;> omega)
          else spB[b.1 / 2]'(by have := b.2; cases b0 <;> simp at h hB ⊢ <;> omega)).flatten by
    simpa [interleaveBlock] using this false r spA spB hA hB
  intro b0 r
  induction r generalizing b0 with
  | zero =>
    intro spA spB hA hB
    cases b0
    · cases spA with
      | nil => simp at hA
      | cons p ps =>
        cases ps with
        | cons _ _ => simp at hA
        | nil =>
          cases spB with
          | nil => simp at hB
          | cons q qs =>
            cases qs with
            | cons _ _ => simp at hB
            | nil => simp [interleave, List.finRange]
    · cases spA with
      | nil => simp at hA
      | cons p ps =>
        cases ps with
        | cons _ _ => simp at hA
        | nil =>
          cases spB with
          | nil => simp at hB
          | cons q qs =>
            cases qs with
            | cons _ _ => simp at hB
            | nil => simp [interleave, List.finRange]
  | succ r ih =>
    intro spA spB hA hB
    cases b0
    · cases spA with
      | nil => simp at hA
      | cons p ps =>
        rw [interleave, List.finRange_succ, List.map_cons, List.flatten_cons]
        have hps : ps.length = r / 2 + 1 := by simp at hA; omega
        have hB' : spB.length = (r + 1) / 2 + 1 := by simp at hB; omega
        rw [ih true ps spB hps hB']
        congr 1
        · simp
        · congr 1
          rw [List.map_map]
          refine List.map_congr_left fun b _ => ?_
          dsimp [Function.comp]
          by_cases he : b.1 % 2 = 0
          · have h1 : (b.1 + 1) % 2 = 1 := by omega
            simp [he, h1, show (b.1 + 1) / 2 = b.1 / 2 by omega]
          · have h1 : (b.1 + 1) % 2 = 0 := by omega
            have h2 : (b.1 + 1) / 2 = b.1 / 2 + 1 := by omega
            simp [he, h1, h2]
    · cases spB with
      | nil => simp at hB
      | cons q qs =>
        rw [interleave, List.finRange_succ, List.map_cons, List.flatten_cons]
        have hqs : qs.length = r / 2 + 1 := by simp at hB; omega
        have hA' : spA.length = (r + 1) / 2 + 1 := by simp at hA; omega
        rw [ih false spA qs hA' hqs]
        congr 1
        · simp
        · congr 1
          rw [List.map_map]
          refine List.map_congr_left fun b _ => ?_
          dsimp [Function.comp]
          by_cases he : b.1 % 2 = 0
          · have h1 : (b.1 + 1) % 2 = 1 := by omega
            simp [he, h1, show (b.1 + 1) / 2 = b.1 / 2 by omega]
          · have h1 : (b.1 + 1) % 2 = 0 := by omega
            have h2 : (b.1 + 1) / 2 = b.1 / 2 + 1 := by omega
            simp [he, h1, h2]

/-- Block length for the `b`-th block of `interleave false (splitBy wA fA) (splitBy wB fB)`. -/
def blockLen (r s t : ℕ) (fA : Fin ((r + 1) / 2) → Fin (s + 2))
    (fB : Fin (r / 2) → Fin (t + 2)) (b : Fin (r + 2)) : ℕ :=
  if h : b.1 % 2 = 0 then
    splitHi fA ⟨b.1 / 2, by have := b.2; omega⟩ - splitLo fA ⟨b.1 / 2, by have := b.2; omega⟩ + 1
  else
    splitHi fB ⟨b.1 / 2, by have := b.2; omega⟩ - splitLo fB ⟨b.1 / 2, by have := b.2; omega⟩ + 1

/-- Starting index of block `k` (`0 ≤ k ≤ r + 2`) in the interleaved word. -/
def blockStart (r s t : ℕ) (fA : Fin ((r + 1) / 2) → Fin (s + 2))
    (fB : Fin (r / 2) → Fin (t + 2)) (k : ℕ) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin (r + 2) => b.1 < k), blockLen r s t fA fB b

lemma blockStart_zero (r s t : ℕ) (fA : Fin ((r + 1) / 2) → Fin (s + 2))
    (fB : Fin (r / 2) → Fin (t + 2)) :
    blockStart r s t fA fB 0 = 0 := by
  simp [blockStart]

lemma blockStart_succ (r s t : ℕ) (fA : Fin ((r + 1) / 2) → Fin (s + 2))
    (fB : Fin (r / 2) → Fin (t + 2)) (b : Fin (r + 2)) :
    blockStart r s t fA fB (b.1 + 1) =
      blockStart r s t fA fB b.1 + blockLen r s t fA fB b := by
  unfold blockStart
  have hset : Finset.univ.filter (fun x : Fin (r + 2) => x.1 < b.1 + 1) =
      insert b (Finset.univ.filter (fun x : Fin (r + 2) => x.1 < b.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

lemma sum_splitLen {m L : ℕ} (hL : 0 < L) {f : Fin m → Fin L} (hf : Monotone f) :
    (∑ k : Fin (m + 1), (splitHi f k - splitLo f k + 1)) = L + m := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [splitLo, splitHi, Fin.val_zero, ↓reduceDIte, Nat.sub_zero, add_zero]
    omega
  | succ m ih =>
    have hsplit : ∀ k : Fin (m + 1),
        splitHi (fun j : Fin m => f j.castSucc) k - splitLo (fun j : Fin m => f j.castSucc) k + 1 =
          if k.1 = m then (L - 1) - (if h0 : m = 0 then 0 else (f ⟨m - 1, by omega⟩).1) + 1
          else splitHi f k.castSucc - splitLo f k.castSucc + 1 := by
      intro k
      by_cases hm : k.1 = m
      · rw [if_pos hm]
        unfold splitHi splitLo
        simp only [hm, ↓reduceDIte]
        by_cases h0 : m = 0
        · simp [h0]
        · simp [h0]
      · rw [if_neg hm]
        unfold splitHi splitLo
        have hne : k.1 ≠ m + 1 := by omega
        simp only [hm, hne, Fin.coe_castSucc, ↓reduceDIte]
        by_cases h0 : k.1 = 0 <;> simp [h0]
    have hf' : Monotone (fun j : Fin m => f j.castSucc) := fun i j hij => hf hij
    have hih := ih hf'
    rw [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc] at hih
    have hprev : (∑ i : Fin m, (splitHi f i.castSucc.castSucc - splitLo f i.castSucc.castSucc + 1)) =
        ∑ i : Fin m, (splitHi (fun j : Fin m => f j.castSucc) i.castSucc -
          splitLo (fun j : Fin m => f j.castSucc) i.castSucc + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hsplit i.castSucc
      have hne : i.castSucc.1 ≠ m := Nat.ne_of_lt i.2
      rw [if_neg hne] at this
      exact this.symm
    have hlast_ih : splitHi (fun j : Fin m => f j.castSucc) (Fin.last m) -
        splitLo (fun j : Fin m => f j.castSucc) (Fin.last m) + 1 =
        (L - 1) - (if h0 : m = 0 then 0 else (f ⟨m - 1, by omega⟩).1) + 1 := by
      simpa using hsplit (Fin.last m)
    have h2last : splitHi f (Fin.last m).castSucc - splitLo f (Fin.last m).castSucc + 1 =
        (f ⟨m, Nat.lt_succ_self m⟩).1 - (if h0 : m = 0 then 0 else (f ⟨m - 1, by omega⟩).1) + 1 := by
      unfold splitHi splitLo
      simp only [Fin.coe_castSucc, Fin.val_last, Nat.ne_of_lt (Nat.lt_succ_self m), ↓reduceDIte]
    have hlast : splitHi f (Fin.last (m + 1)) - splitLo f (Fin.last (m + 1)) + 1 =
        (L - 1) - (f ⟨m, Nat.lt_succ_self m⟩).1 + 1 := by
      unfold splitHi splitLo
      simp only [Fin.val_last, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    have hle1 : (if h0 : m = 0 then 0 else (f ⟨m - 1, by omega⟩).1) ≤ (f ⟨m, Nat.lt_succ_self m⟩).1 := by
      split_ifs with h0
      · exact Nat.zero_le _
      · exact hf (by show m - 1 ≤ m; omega)
    have hle2 : (f ⟨m, Nat.lt_succ_self m⟩).1 ≤ L - 1 := by
      have := (f ⟨m, Nat.lt_succ_self m⟩).2; omega
    rw [Fin.sum_univ_castSucc, hprev]
    omega

lemma blockStart_total (r s t : ℕ)
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)} (hfA : Monotone fA)
    {fB : Fin (r / 2) → Fin (t + 2)} (hfB : Monotone fB) :
    blockStart r s t fA fB (r + 2) = r + s + t + 4 := by
  unfold blockStart
  have hfilt : Finset.univ.filter (fun b : Fin (r + 2) => b.1 < r + 2) = Finset.univ := by
    ext b; simp [b.2]
  rw [hfilt, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin (r + 2) => b.1 % 2 = 0)]
  have hA : (∑ b ∈ Finset.univ.filter (fun b : Fin (r + 2) => b.1 % 2 = 0), blockLen r s t fA fB b) =
      (s + 2) + (r + 1) / 2 := by
    rw [← sum_splitLen (Nat.succ_pos _) hfA]
    refine Finset.sum_nbij (fun b : Fin (r + 2) => (⟨b.1 / 2, by have := b.2; omega⟩ : Fin ((r + 1) / 2 + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have := congrArg Fin.val h; dsimp at this; apply Fin.ext; omega)
      (fun k _ => ⟨⟨2 * k.1, by have := k.2; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_mk]; omega⟩),
        Fin.ext (by simp only [Fin.val_mk]; omega)⟩)
      (fun b hb => by
        rw [Finset.mem_filter] at hb
        simp only [blockLen, hb.2, ↓reduceDIte])
  have hB : (∑ b ∈ Finset.univ.filter (fun b : Fin (r + 2) => ¬b.1 % 2 = 0), blockLen r s t fA fB b) =
      (t + 2) + r / 2 := by
    rw [← sum_splitLen (Nat.succ_pos _) hfB]
    refine Finset.sum_nbij (fun b : Fin (r + 2) => (⟨min (b.1 / 2) (r / 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (r / 2 + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have h1 : a.1 / 2 ≤ r / 2 := by have := a.2; have := ha.2; omega
        have h2 : b.1 / 2 ≤ r / 2 := by have := b.2; have := hb.2; omega
        have := congrArg Fin.val h; dsimp at this
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at this
        apply Fin.ext; omega)
      (fun k _ => ⟨⟨2 * k.1 + 1, by have := k.2; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_mk]; omega⟩),
        Fin.ext (by simp only [Fin.val_mk]; have := k.2; omega)⟩)
      (fun b hb => by
        rw [Finset.mem_filter] at hb
        have h1 : b.1 / 2 ≤ r / 2 := by have := b.2; have := hb.2; omega
        simp only [blockLen, hb.2, ↓reduceDIte]
        have hmin : (⟨min (b.1 / 2) (r / 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (r / 2 + 1)) =
            ⟨b.1 / 2, by have := b.2; omega⟩ := Fin.ext (by simp only; omega)
        rw [hmin])
  rw [hA, hB]; omega

/-- Length of `interleave false (splitBy (altWord 0 1 (s+2)) fA) (splitBy (altWord 2 3 (t+2)) fB)`. -/
lemma interleave_splitBy_length (r s t : ℕ)
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)} (hfA : Monotone fA)
    {fB : Fin (r / 2) → Fin (t + 2)} (hfB : Monotone fB) :
    (interleave false
      (splitBy (altWord 0 1 (s + 2)) (fun k => ⟨(fA k).1, by rw [altWord_length]; exact (fA k).2⟩))
      (splitBy (altWord 2 3 (t + 2)) (fun k => ⟨(fB k).1, by rw [altWord_length]; exact (fB k).2⟩))).length =
      r + s + t + 4 := by
  let fA' : Fin ((r + 1) / 2) → Fin (altWord 0 1 (s + 2)).length :=
    fun k => ⟨(fA k).1, by rw [altWord_length]; exact (fA k).2⟩
  let fB' : Fin (r / 2) → Fin (altWord 2 3 (t + 2)).length :=
    fun k => ⟨(fB k).1, by rw [altWord_length]; exact (fB k).2⟩
  have hA := splitBy_length (altWord 0 1 (s + 2)) fA'
  have hB := splitBy_length (altWord 2 3 (t + 2)) fB'
  rw [interleave_eq_flatten_blocks r _ _ hA hB, List.length_flatten, List.map_map]
  have hsum : ∀ (l : List (Fin (r + 2))) (g : Fin (r + 2) → ℕ),
      l.Nodup → (l.map g).sum = ∑ b ∈ l.toFinset, g b := by
    intro l g hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ih hnd.2]
  rw [hsum _ _ (List.nodup_finRange _)]
  have htoF : (List.finRange (r + 2)).toFinset = Finset.univ := by
    ext b; simp [List.mem_finRange]
  rw [htoF]
  rw [← blockStart_total r s t hfA hfB]
  unfold blockStart
  have hfilt : Finset.univ.filter (fun b : Fin (r + 2) => b.1 < r + 2) = Finset.univ := by
    ext b; simp [b.2]
  rw [hfilt]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp [Function.comp, interleaveBlock, blockLen]
  split_ifs with he
  · rw [splitBy_piece_length (altWord 0 1 (s + 2)) (altWord_ne_nil _ _ _)
        (show Monotone fA' from fun i j hij => hfA hij) ⟨b.1 / 2, by have := b.2; omega⟩]
    unfold splitHi splitLo
    simp only [altWord_length, fA']
  · rw [splitBy_piece_length (altWord 2 3 (t + 2)) (altWord_ne_nil _ _ _)
        (show Monotone fB' from fun i j hij => hfB hij) ⟨b.1 / 2, by have := b.2; omega⟩]
    unfold splitHi splitLo
    simp only [altWord_length, fB']

/-- Helper: indexing into `((List.finRange k).map F).flatten`. -/
lemma getElem_flatten_finRange {α : Type*} {k : ℕ} (F : Fin k → List α)
    (b : Fin k) (d : ℕ) (hd : d < (F b).length)
    (hidx : (∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < b.1), (F x).length) + d <
      (((List.finRange k).map F).flatten).length) :
    (((List.finRange k).map F).flatten)[
      (∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < b.1), (F x).length) + d]'hidx =
      (F b)[d]'hd := by
  induction k with
  | zero => exact b.elim0
  | succ k ih =>
    cases b using Fin.cases with
    | zero =>
      simp only [List.finRange_succ, List.map_cons, List.flatten_cons] at hidx ⊢
      have h0 : (∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x.1 < (0 : Fin (k + 1)).1), (F x).length) = 0 := by
        simp
      have hlt : (∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x.1 < (0 : Fin (k + 1)).1), (F x).length) + d < (F 0).length := by
        rw [h0, zero_add]; exact hd
      rw [List.getElem_append_left hlt]
      congr 1; omega
    | succ b' =>
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact b'.elim0)
      simp only [List.finRange_succ, List.map_cons, List.flatten_cons] at hidx ⊢
      have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x.1 < b'.succ.1), (F x).length) =
          (F 0).length + ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < b'.1), (F x.succ).length := by
        have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun x : Fin (k + 1) => x.1 < b'.succ.1) := by
          simp
        rw [← Finset.add_sum_erase _ _ h0mem]
        congr 1
        refine Finset.sum_nbij (fun x : Fin (k + 1) => (⟨x.1 - 1, by have := x.2; omega⟩ : Fin k))
          (fun x hx => by
            rw [Finset.mem_erase, Finset.mem_filter] at hx
            have hx0 : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx.1 (Fin.ext h))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := hx.2.2; simp at this; omega⟩)
          (fun x₁ hx₁ x₂ hx₂ h => by
            rw [Finset.mem_coe, Finset.mem_erase] at hx₁ hx₂
            have h1 : 0 < x₁.1 := Nat.pos_of_ne_zero (fun h => hx₁.1 (Fin.ext h))
            have h2 : 0 < x₂.1 := Nat.pos_of_ne_zero (fun h => hx₂.1 (Fin.ext h))
            have := congrArg Fin.val h; dsimp at this; apply Fin.ext; omega)
          (fun y hy => by
            rw [Finset.mem_coe, Finset.mem_filter] at hy
            refine ⟨y.succ, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero y,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy.2]⟩⟩), Fin.ext (by simp)⟩)
          (fun x hx => by
            rw [Finset.mem_erase] at hx
            have hx0 : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx.1 (Fin.ext h))
            congr 2; apply Fin.ext; simp; omega)
      have hge : (F 0).length ≤
          (∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x.1 < b'.succ.1), (F x).length) + d := by
        rw [hsum]; omega
      rw [List.getElem_append_right hge]
      have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x.1 < b'.succ.1), (F x).length) + d - (F 0).length =
          (∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < b'.1), (F x.succ).length) + d := by
        rw [hsum]; omega
      have hmap : List.map F (List.map Fin.succ (List.finRange k)) =
          List.map (fun x => F x.succ) (List.finRange k) := by rw [List.map_map]; rfl
      have hidx' : (∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < b'.1), (F x.succ).length) + d <
          (((List.finRange k).map (fun x => F x.succ)).flatten).length := by
        rw [List.length_append, hmap] at hidx
        omega
      have hrec := ih (fun x => F x.succ) b' hd hidx'
      convert hrec using 2
      exact congrArg List.flatten hmap

lemma altWord_getElem (a b : Fin 4) (k i : ℕ) (hi : i < (altWord a b k).length) :
    (altWord a b k)[i]'hi = if i % 2 = 0 then a else b := by
  induction k generalizing a b i with
  | zero => simp [altWord] at hi
  | succ k ih =>
    cases i with
    | zero => simp [altWord]
    | succ i' =>
      simp only [altWord, List.getElem_cons_succ]
      rw [ih b a i' (by simpa [altWord] using hi)]
      by_cases he : i' % 2 = 0
      · have h1 : (i' + 1) % 2 = 1 := by omega
        simp [he, h1]
      · have h1 : (i' + 1) % 2 = 0 := by omega
        simp [he, h1]

/-- The word `interleave false (splitBy (altWord 0 1 (s+2)) fA) (splitBy (altWord 2 3 (t+2)) fB)`. -/
def compWord (r s t : ℕ) (fA : Fin ((r + 1) / 2) → Fin (s + 2))
    (fB : Fin (r / 2) → Fin (t + 2)) : List (Fin 4) :=
  interleave false
    (splitBy (altWord 0 1 (s + 2)) (fun k => ⟨(fA k).1, by rw [altWord_length]; exact (fA k).2⟩))
    (splitBy (altWord 2 3 (t + 2)) (fun k => ⟨(fB k).1, by rw [altWord_length]; exact (fB k).2⟩))

lemma compWord_length (r s t : ℕ)
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)} (hfA : Monotone fA)
    {fB : Fin (r / 2) → Fin (t + 2)} (hfB : Monotone fB) :
    (compWord r s t fA fB).length = r + s + t + 4 :=
  interleave_splitBy_length r s t hfA hfB

/-- Letter at block `b` and local offset `d` in `compWord r s t fA fB`. -/
lemma compWord_getElem (r s t : ℕ)
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)} (hfA : Monotone fA)
    {fB : Fin (r / 2) → Fin (t + 2)} (hfB : Monotone fB)
    (b : Fin (r + 2)) (d : ℕ) (hd : d < blockLen r s t fA fB b)
    (hidx : blockStart r s t fA fB b.1 + d < (compWord r s t fA fB).length) :
    (compWord r s t fA fB)[blockStart r s t fA fB b.1 + d]'hidx =
      if h : b.1 % 2 = 0 then
        if (splitLo fA ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0 then f0 else f1
      else
        if (splitLo fB ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0 then f2 else f3 := by
  let fA' : Fin ((r + 1) / 2) → Fin (altWord 0 1 (s + 2)).length :=
    fun k => ⟨(fA k).1, by rw [altWord_length]; exact (fA k).2⟩
  let fB' : Fin (r / 2) → Fin (altWord 2 3 (t + 2)).length :=
    fun k => ⟨(fB k).1, by rw [altWord_length]; exact (fB k).2⟩
  have hA := splitBy_length (altWord 0 1 (s + 2)) fA'
  have hB := splitBy_length (altWord 2 3 (t + 2)) fB'
  let F := interleaveBlock r (splitBy (altWord 0 1 (s + 2)) fA') (splitBy (altWord 2 3 (t + 2)) fB') hA hB
  have hFlen : ∀ x : Fin (r + 2), (F x).length = blockLen r s t fA fB x := by
    intro x
    dsimp [F, interleaveBlock, blockLen]
    split_ifs with he
    · rw [splitBy_piece_length (altWord 0 1 (s + 2)) (altWord_ne_nil _ _ _)
          (show Monotone fA' from fun i j hij => hfA hij) ⟨x.1 / 2, by have := x.2; omega⟩]
      unfold splitHi splitLo; simp only [altWord_length, fA']
    · rw [splitBy_piece_length (altWord 2 3 (t + 2)) (altWord_ne_nil _ _ _)
          (show Monotone fB' from fun i j hij => hfB hij) ⟨x.1 / 2, by have := x.2; omega⟩]
      unfold splitHi splitLo; simp only [altWord_length, fB']
  have hstart : blockStart r s t fA fB b.1 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (r + 2) => x.1 < b.1), (F x).length := by
    unfold blockStart; exact Finset.sum_congr rfl fun x _ => (hFlen x).symm
  have hd' : d < (F b).length := by rw [hFlen b]; exact hd
  have hrew : compWord r s t fA fB = ((List.finRange (r + 2)).map F).flatten :=
    interleave_eq_flatten_blocks r _ _ hA hB
  have hget : (compWord r s t fA fB)[blockStart r s t fA fB b.1 + d]'hidx = (F b)[d]'hd' := by
    have h1 := getElem_flatten_finRange F b d hd' (by rw [← hstart, ← hrew]; exact hidx)
    convert h1 using 2
    rw [hstart]
  rw [hget]
  dsimp [F, interleaveBlock]
  split_ifs with he
  · let kA : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
    have hsp := splitBy_getElem (altWord 0 1 (s + 2)) (altWord_ne_nil _ _ _)
      (show Monotone fA' from fun i j hij => hfA hij) kA
    have hlo_eq : splitLo fA' kA = splitLo fA kA := by
      unfold splitLo; simp only [fA']
    have hhi_eq : splitHi fA' kA = splitHi fA kA := by
      unfold splitHi; simp only [altWord_length, fA']
    have hget2 : (splitBy (altWord 0 1 (s + 2)) fA')[b.1 / 2]'(by rw [hA]; have := b.2; omega) =
        ((altWord 0 1 (s + 2)).drop (splitLo fA kA)).take
          (splitHi fA kA - splitLo fA kA + 1) := by
      rw [hlo_eq, hhi_eq] at hsp; exact hsp
    have hbd : splitLo fA kA + d < (altWord 0 1 (s + 2)).length := by
      rw [altWord_length]
      have hhi := splitHi_lt (Nat.succ_pos _) fA kA
      have hle := splitLo_le_splitHi (Nat.succ_pos _) hfA kA
      have hd' : d < splitHi fA kA - splitLo fA kA + 1 := by
        dsimp [blockLen] at hd; rw [dif_pos he] at hd; exact hd
      omega
    have hget3 : ((splitBy (altWord 0 1 (s + 2)) fA')[b.1 / 2]'(by rw [hA]; have := b.2; omega))[d]'(by
        have := hFlen b; dsimp [F, interleaveBlock] at this; rw [dif_pos he] at this; rw [this]; exact hd) =
        (altWord 0 1 (s + 2))[splitLo fA kA + d]'hbd := by
      have hcongr : ∀ {l₁ l₂ : List (Fin 4)} (h : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length),
          l₁[i]'h1 = l₂[i]'(h ▸ h1) := by rintro _ _ rfl _ _; rfl
      refine (hcongr hget2 d _).trans ?_
      rw [List.getElem_take, List.getElem_drop]
    rw [hget3, altWord_getElem]
  · let kB : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
    have hsp := splitBy_getElem (altWord 2 3 (t + 2)) (altWord_ne_nil _ _ _)
      (show Monotone fB' from fun i j hij => hfB hij) kB
    have hlo_eq : splitLo fB' kB = splitLo fB kB := by
      unfold splitLo; simp only [fB']
    have hhi_eq : splitHi fB' kB = splitHi fB kB := by
      unfold splitHi; simp only [altWord_length, fB']
    have hget2 : (splitBy (altWord 2 3 (t + 2)) fB')[b.1 / 2]'(by rw [hB]; have := b.2; omega) =
        ((altWord 2 3 (t + 2)).drop (splitLo fB kB)).take
          (splitHi fB kB - splitLo fB kB + 1) := by
      rw [hlo_eq, hhi_eq] at hsp; exact hsp
    have hbd : splitLo fB kB + d < (altWord 2 3 (t + 2)).length := by
      rw [altWord_length]
      have hhi := splitHi_lt (Nat.succ_pos _) fB kB
      have hle := splitLo_le_splitHi (Nat.succ_pos _) hfB kB
      have hd' : d < splitHi fB kB - splitLo fB kB + 1 := by
        dsimp [blockLen] at hd; rw [dif_neg he] at hd; exact hd
      omega
    have hget3 : ((splitBy (altWord 2 3 (t + 2)) fB')[b.1 / 2]'(by rw [hB]; have := b.2; omega))[d]'(by
        have := hFlen b; dsimp [F, interleaveBlock] at this; rw [dif_neg he] at this; rw [this]; exact hd) =
        (altWord 2 3 (t + 2))[splitLo fB kB + d]'hbd := by
      have hcongr : ∀ {l₁ l₂ : List (Fin 4)} (h : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length),
          l₁[i]'h1 = l₂[i]'(h ▸ h1) := by rintro _ _ rfl _ _; rfl
      refine (hcongr hget2 d _).trans ?_
      rw [List.getElem_take, List.getElem_drop]
    rw [hget3, altWord_getElem]
    rfl

end HopfInvariantOne.Impl.SteenrodSquares.Adem
