import HopfInvariantOne.Impl.SteenrodSquares.Adem.Aux
import HopfInvariantOne.Impl.SteenrodSquares.Adem.BarComplex

/-!
# Berger–Fresse Table Reduction `TR : NormBarE 4 d →ₗ[ZMod 2] SurjChain`

Implements the Table Reduction chain morphism from the Barratt–Eccles operad
`N_*(EΣ₄)` to the surjection operad `S₄` (Berger–Fresse 2004, §1.6;
Brumfiel–Medina-Mardones–Morgan 2021, §4.4.2):

1. `SurjChain := List (Fin 4) →₀ ZMod 2`, `NoAdjEq`, `IsGoodWord`, `surjProjRem`, `surjDiffRem`.
2. `permRow`, `tableRedRaw`, `tableRed`: Σ₄-equivariant table reduction map.
3. `dropUnique_tableRedRaw`: the exact 1-to-1 single-element-drop identity.
4. `tableRed_diff`: `surjDiff (tableRed (d + 1) x) = tableRed d (normBarDiff 4 d x)`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators

/-! ### Part 1: Surjection chains, projection, and boundary -/

/-- Free `ℤ₂`-module on words in `Fin 4`. -/
abbrev SurjChain : Type := List (Fin 4) →₀ ZMod 2

/-- A word has no two adjacent equal letters. -/
def NoAdjEq (w : List (Fin 4)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), w[i]'(by omega) ≠ w[i + 1]'hi

instance (w : List (Fin 4)) : Decidable (NoAdjEq w) :=
  decidable_of_iff (∀ i : Fin (w.length - 1), w[i.1]'(by omega) ≠ w[i.1 + 1]'(by omega))
    ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i.1 (by omega)⟩

/-- A word is valid for the subset `rem`: contains every element of `rem` and has no adjacent equal letters. -/
def IsGoodFor (rem : Finset (Fin 4)) (w : List (Fin 4)) : Prop :=
  (∀ x ∈ rem, x ∈ w) ∧ NoAdjEq w

instance (rem : Finset (Fin 4)) (w : List (Fin 4)) : Decidable (IsGoodFor rem w) := by
  unfold IsGoodFor
  exact inferInstance

/-- A word is a non-degenerate surjection onto `Fin 4`. -/
def IsGoodWord (w : List (Fin 4)) : Prop := IsGoodFor Finset.univ w

instance (w : List (Fin 4)) : Decidable (IsGoodWord w) := by
  unfold IsGoodWord
  exact inferInstance

/-- Projection onto words valid for `rem`. -/
noncomputable def surjProjRem (rem : Finset (Fin 4)) : SurjChain →ₗ[ZMod 2] SurjChain :=
  Finsupp.linearCombination (ZMod 2) fun w : List (Fin 4) =>
    if IsGoodFor rem w then Finsupp.single w (1 : ZMod 2) else 0

/-- Projection onto non-degenerate surjections onto `Fin 4`. -/
noncomputable def surjProj : SurjChain →ₗ[ZMod 2] SurjChain :=
  surjProjRem Finset.univ

lemma surjProjRem_single (rem : Finset (Fin 4)) (w : List (Fin 4)) :
    surjProjRem rem (Finsupp.single w 1) =
      if IsGoodFor rem w then Finsupp.single w (1 : ZMod 2) else 0 := by
  simp [surjProjRem]

lemma surjProjRem_idem (rem : Finset (Fin 4)) (c : SurjChain) :
    surjProjRem rem (surjProjRem rem c) = surjProjRem rem c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [surjProjRem_single]
    split_ifs with h
    · rw [surjProjRem_single, if_pos h]
    · simp

/-- Prepending a fixed prefix `p` to every word in a `SurjChain`. -/
noncomputable def prependRaw (p : List (Fin 4)) : SurjChain →ₗ[ZMod 2] SurjChain :=
  Finsupp.linearCombination (ZMod 2) fun w : List (Fin 4) =>
    Finsupp.single (p ++ w) (1 : ZMod 2)

lemma prependRaw_single (p w : List (Fin 4)) :
    prependRaw p (Finsupp.single w 1) = Finsupp.single (p ++ w) 1 := by
  simp [prependRaw]

lemma prependRaw_nil (c : SurjChain) : prependRaw [] c = c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, prependRaw_single, List.nil_append]

/-- Left `Σ₄`-action on `SurjChain` by letterwise permutation. -/
noncomputable def mapWordLinear (σ : Equiv.Perm (Fin 4)) : SurjChain →ₗ[ZMod 2] SurjChain :=
  Finsupp.linearCombination (ZMod 2) fun w : List (Fin 4) =>
    Finsupp.single (w.map σ) (1 : ZMod 2)

lemma mapWordLinear_single (σ : Equiv.Perm (Fin 4)) (w : List (Fin 4)) :
    mapWordLinear σ (Finsupp.single w 1) = Finsupp.single (w.map σ) 1 := by
  simp [mapWordLinear]

lemma mapWordLinear_prependRaw (σ : Equiv.Perm (Fin 4)) (p : List (Fin 4)) (c : SurjChain) :
    mapWordLinear σ (prependRaw p c) = prependRaw (p.map σ) (mapWordLinear σ c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [prependRaw_single, mapWordLinear_single, mapWordLinear_single, prependRaw_single, List.map_append]

lemma noAdjEq_map (σ : Equiv.Perm (Fin 4)) (w : List (Fin 4)) :
    NoAdjEq (w.map σ) ↔ NoAdjEq w := by
  unfold NoAdjEq
  constructor
  · intro h i hi
    have hi' : i + 1 < (w.map σ).length := by simpa using hi
    have hne := h i hi'
    simp only [List.getElem_map] at hne
    exact fun heq => hne (congrArg σ heq)
  · intro h i hi
    have hi' : i + 1 < w.length := by simpa using hi
    simp only [List.getElem_map]
    exact fun heq => h i hi' (σ.injective heq)

lemma isGoodFor_map (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) (w : List (Fin 4)) :
    IsGoodFor (rem.image σ) (w.map σ) ↔ IsGoodFor rem w := by
  unfold IsGoodFor
  rw [noAdjEq_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, h2⟩
    have := h1 (σ x) (Finset.mem_image_of_mem σ hx)
    rw [List.mem_map] at this
    rcases this with ⟨y, hy, hyx⟩
    rwa [σ.injective hyx] at hy
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ?_, h2⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact List.mem_map_of_mem σ (h1 x hx)

lemma mapWordLinear_surjProjRem (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) (c : SurjChain) :
    mapWordLinear σ (surjProjRem rem c) = surjProjRem (rem.image σ) (mapWordLinear σ c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc]
    simp only [LinearMap.map_smul]
    apply congrArg (k • ·)
    by_cases h : IsGoodFor rem w
    · have h' : IsGoodFor (rem.image σ) (w.map σ) := (isGoodFor_map σ rem w).mpr h
      rw [surjProjRem_single, if_pos h, mapWordLinear_single, surjProjRem_single, if_pos h']
    · have h' : ¬ IsGoodFor (rem.image σ) (w.map σ) := fun hh => h ((isGoodFor_map σ rem w).mp hh)
      rw [surjProjRem_single, if_neg h, LinearMap.map_zero, mapWordLinear_single,
        surjProjRem_single, if_neg h']

/-- Raw surjection boundary on words, projected to words valid for `rem`. -/
noncomputable def surjDiffRem (rem : Finset (Fin 4)) : SurjChain →ₗ[ZMod 2] SurjChain :=
  Finsupp.linearCombination (ZMod 2) fun w : List (Fin 4) =>
    ∑ j : Fin w.length, surjProjRem rem (Finsupp.single (w.eraseIdx j.1) (1 : ZMod 2))

/-- Surjection boundary in `S₄`. -/
noncomputable def surjDiff : SurjChain →ₗ[ZMod 2] SurjChain :=
  surjDiffRem Finset.univ

lemma surjDiffRem_single (rem : Finset (Fin 4)) (w : List (Fin 4)) :
    surjDiffRem rem (Finsupp.single w 1) =
      ∑ j : Fin w.length, surjProjRem rem (Finsupp.single (w.eraseIdx j.1) (1 : ZMod 2)) := by
  simp [surjDiffRem]

/-- Deleting an adjacent duplicate letter produces the same word for `m` and `m + 1`. -/
private lemma getElem_eraseIdx_lt {α : Type*} {l : List α} {i j : ℕ}
    (h : i < j) (h1 : i < (l.eraseIdx j).length) :
    (l.eraseIdx j)[i]'h1 = l[i]'(by
      have := List.length_eraseIdx_le l j; omega) := by
  rw [List.getElem_eraseIdx]; exact dif_pos h

private lemma getElem_eraseIdx_ge {α : Type*} {l : List α} {i j : ℕ}
    (h : j ≤ i) (hj : j < l.length) (h1 : i < (l.eraseIdx j).length) :
    (l.eraseIdx j)[i]'h1 = l[i + 1]'(by
      rw [List.length_eraseIdx_of_lt hj] at h1; omega) := by
  rw [List.getElem_eraseIdx]; exact dif_neg (by omega)

private lemma sum_fin_add {M : Type*} [AddCommMonoid M] {m n k : ℕ} (h : k = m + n)
    (f : Fin k → M) :
    (∑ i : Fin k, f i) =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) + (∑ j : Fin n, f ⟨m + j.1, by omega⟩) := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

private lemma eraseIdx_eq_of_adj_eq (w : List (Fin 4)) (m : ℕ) (hm : m + 1 < w.length)
    (heq : w[m]'(by omega) = w[m + 1]'hm) :
    w.eraseIdx m = w.eraseIdx (m + 1) := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt hm]
  · intro i h1 h2
    by_cases h1' : i < m
    · rw [getElem_eraseIdx_lt h1', getElem_eraseIdx_lt (by omega)]
    · rw [getElem_eraseIdx_ge (by omega) (by omega)]
      by_cases h2' : i < m + 1
      · have him : i = m := by omega
        subst him
        rw [getElem_eraseIdx_lt (by omega)]
        exact heq.symm
      · rw [getElem_eraseIdx_ge (by omega) hm]

/-- If `w` has an adjacent duplicate at `(m, m+1)` and we erase `j ∉ {m, m+1}`,
the erased word still has an adjacent duplicate. -/
private lemma not_noAdjEq_eraseIdx_of_adj_eq (w : List (Fin 4)) (m : ℕ) (hm : m + 1 < w.length)
    (heq : w[m]'(by omega) = w[m + 1]'hm) (j : ℕ) (hj : j < w.length)
    (hjm : j ≠ m) (hjm1 : j ≠ m + 1) :
    ¬ NoAdjEq (w.eraseIdx j) := by
  intro hno
  by_cases hlt : j < m
  · have hlen : (m - 1) + 1 < (w.eraseIdx j).length := by
      rw [List.length_eraseIdx_of_lt hj]; omega
    have hne := hno (m - 1) hlen
    rw [getElem_eraseIdx_ge (by omega) hj, getElem_eraseIdx_ge (by omega) hj] at hne
    apply hne
    have he1 : w[m - 1 + 1]'(by omega) = w[m]'(by omega) := by congr 1; omega
    have he2 : w[(m - 1) + 1 + 1]'(by omega) = w[m + 1]'hm := by congr 1; omega
    rw [he1, he2]; exact heq
  · have hgt : m + 1 < j := by omega
    have hlen : m + 1 < (w.eraseIdx j).length := by
      rw [List.length_eraseIdx_of_lt hj]; omega
    have hne := hno m hlen
    rw [getElem_eraseIdx_lt (by omega), getElem_eraseIdx_lt (by omega)] at hne
    exact hne heq

/-- Crucial property: `surjDiffRem rem` vanishes on every non-good word,
so `surjDiffRem rem (surjProjRem rem c) = surjDiffRem rem c` unconditionally. -/
theorem surjDiffRem_surjProjRem (rem : Finset (Fin 4)) (c : SurjChain) :
    surjDiffRem rem (surjProjRem rem c) = surjDiffRem rem c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle w k =>
    have hsc : Finsupp.single w k = k • Finsupp.single w (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [surjProjRem_single]
    split_ifs with hgood
    · rfl
    · rw [LinearMap.map_zero, surjDiffRem_single]
      symm
      by_cases hsurj : ∀ x ∈ rem, x ∈ w
      · have hnotadj : ¬ NoAdjEq w := fun hadj => hgood ⟨hsurj, hadj⟩
        unfold NoAdjEq at hnotadj
        push_neg at hnotadj
        rcases hnotadj with ⟨m, hm, heq⟩
        let m0 : Fin w.length := ⟨m, by omega⟩
        let m1 : Fin w.length := ⟨m + 1, hm⟩
        have hm01 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
        have hzero : ∀ j : Fin w.length, j ≠ m0 → j ≠ m1 →
            surjProjRem rem (Finsupp.single (w.eraseIdx j.1) 1) = 0 := by
          intro j hj0 hj1
          rw [surjProjRem_single, if_neg]
          intro ⟨_, hadj⟩
          have hjm : j.1 ≠ m := fun h => hj0 (Fin.ext h)
          have hjm1 : j.1 ≠ m + 1 := fun h => hj1 (Fin.ext h)
          exact not_noAdjEq_eraseIdx_of_adj_eq w m hm heq j.1 j.2 hjm hjm1 hadj
        have hsum : ∑ j : Fin w.length, surjProjRem rem (Finsupp.single (w.eraseIdx j.1) 1) =
            surjProjRem rem (Finsupp.single (w.eraseIdx m0.1) 1) +
            surjProjRem rem (Finsupp.single (w.eraseIdx m1.1) 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm01.symm, Finset.mem_univ m1⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase m0).erase m1,
              surjProjRem rem (Finsupp.single (w.eraseIdx j.1) 1) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            exact hzero j hj.2.1 hj.1
          rw [hrest, add_zero]
        rw [hsum]
        have her : w.eraseIdx m0.1 = w.eraseIdx m1.1 := eraseIdx_eq_of_adj_eq w m hm heq
        rw [her, zmod2_add_self]
      · push_neg at hsurj
        rcases hsurj with ⟨x, hxrem, hxw⟩
        apply Finset.sum_eq_zero
        intro j _
        rw [surjProjRem_single, if_neg]
        intro ⟨h1, _⟩
        exact hxw (List.mem_of_mem_eraseIdx (h1 x hxrem))

/-- Delete the unique occurrence of `e` in a word `w` (or `0` if `e` does not appear uniquely). -/
noncomputable def dropUnique (e : Fin 4) : SurjChain →ₗ[ZMod 2] SurjChain :=
  Finsupp.linearCombination (ZMod 2) fun w : List (Fin 4) =>
    ∑ j : Fin w.length,
      if w[j.1]'j.2 = e ∧ e ∉ w.eraseIdx j.1 then
        Finsupp.single (w.eraseIdx j.1) (1 : ZMod 2)
      else 0

lemma dropUnique_single (e : Fin 4) (w : List (Fin 4)) :
    dropUnique e (Finsupp.single w 1) =
      ∑ j : Fin w.length,
        if w[j.1]'j.2 = e ∧ e ∉ w.eraseIdx j.1 then
          Finsupp.single (w.eraseIdx j.1) (1 : ZMod 2)
        else 0 := by
  simp [dropUnique]

/-! ### Part 2: `permRow`, `tableRedRaw`, `tableRed`, and `Σ₄`-equivariance -/

/-- The remaining elements of `rem` ordered according to `σ ∈ Σ₄`. -/
def permRow (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) : List (Fin 4) :=
  ([σ 0, σ 1, σ 2, σ 3] : List (Fin 4)).filter (fun x => decide (x ∈ rem))

lemma mem_permRow (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) (x : Fin 4) :
    x ∈ permRow σ rem ↔ x ∈ rem := by
  simp only [permRow, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  have hmem : σ.symm x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
    generalize σ.symm x = y
    fin_cases y <;> decide
  have : σ (σ.symm x) ∈ ([σ 0, σ 1, σ 2, σ 3] : List (Fin 4)) := by
    simpa [List.map] using List.mem_map_of_mem σ hmem
  simpa using this

lemma permRow_nodup (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) :
    (permRow σ rem).Nodup := by
  unfold permRow
  apply List.Nodup.filter
  have h0 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  have : (([0, 1, 2, 3] : List (Fin 4)).map σ).Nodup := h0.map σ.injective
  simp only [List.map_cons, List.map_nil] at this
  exact this

lemma permRow_length (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) :
    (permRow σ rem).length = rem.card := by
  have h1 : (permRow σ rem).toFinset = rem := by
    ext x; simp [mem_permRow]
  conv_rhs => rw [← h1]
  rw [List.toFinset_card_of_nodup (permRow_nodup σ rem)]

lemma permRow_map (τ σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) :
    permRow (τ * σ) (rem.image τ) = (permRow σ rem).map τ := by
  unfold permRow
  have hlist : ([ (τ * σ) 0, (τ * σ) 1, (τ * σ) 2, (τ * σ) 3 ] : List (Fin 4)) =
      ([σ 0, σ 1, σ 2, σ 3] : List (Fin 4)).map τ := by
    simp [Equiv.Perm.mul_apply]
  rw [hlist, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [Finset.mem_image, τ.injective.eq_iff]

lemma permRow_erase (σ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4)) (e : Fin 4) (he : e ∉ S) :
    ∃ (m : Fin (permRow σ (insert e S)).length),
      (permRow σ (insert e S))[m.1]'m.2 = e ∧
      (permRow σ (insert e S)).eraseIdx m.1 = permRow σ S := by
  have hmem : e ∈ permRow σ (insert e S) := (mem_permRow σ (insert e S) e).mpr (Finset.mem_insert_self e S)
  obtain ⟨m, hm_lt, hm⟩ := List.getElem_of_mem hmem
  refine ⟨⟨m, hm_lt⟩, hm, ?_⟩
  have hnd := permRow_nodup σ (insert e S)
  have hfilter : permRow σ S = (permRow σ (insert e S)).filter (fun x => decide (x ≠ e)) := by
    unfold permRow
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    simp only [Finset.mem_insert]
    by_cases hxe : x = e <;> simp [hxe, he]
  rw [hfilter]
  -- For a Nodup list l with l[m] = e, l.eraseIdx m = l.filter (· ≠ e)
  have hgen : ∀ (l : List (Fin 4)) (k : ℕ) (hk : k < l.length),
      l.Nodup → l[k]'hk = e → l.eraseIdx k = l.filter (fun x => decide (x ≠ e)) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a t ih =>
      intro k hk hnd' hget
      rw [List.nodup_cons] at hnd'
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hget
        subst hget
        simp only [List.eraseIdx_zero, List.tail_cons, List.filter_cons, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        symm
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro hxe; subst hxe; exact hnd'.1 hx
      | succ k' =>
        simp only [List.getElem_cons_succ] at hget
        have hae : a ≠ e := by
          intro h; subst h
          exact hnd'.1 (hget ▸ List.getElem_mem _)
        simp only [List.eraseIdx_cons_succ, List.filter_cons, decide_eq_true hae, ↓reduceIte]
        congr 1
        exact ih k' (by simpa using hk) hnd'.2 hget
  exact hgen _ m hm_lt hnd hm

private lemma take_succ_eq_append {α : Type*} (l : List α) {n : ℕ} (hn : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]'hn] := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_append, List.length_take, List.length_singleton]; omega
  · intro i h1 h2
    rw [List.getElem_take]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · have hin : i = n := by rw [List.length_take] at h1; omega
      subst hin
      rw [List.getElem_append_right (by rw [List.length_take]; omega)]
      have hsub : i - (l.take i).length = 0 := by rw [List.length_take]; omega
      simp [hsub]

private lemma nodup_getElem_inj {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (h : l[i]'hi = l[j]'hj) : i = j := by
  have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact congrArg Fin.val this

/-- Raw Berger–Fresse table reduction on a list of permutations in `Σ₄`. -/
noncomputable def tableRedRaw (rem : Finset (Fin 4)) : List (Equiv.Perm (Fin 4)) → SurjChain
  | [] => 0
  | [σ] => Finsupp.single (permRow σ rem) (1 : ZMod 2)
  | σ :: σ' :: rest =>
      let row := permRow σ rem
      ∑ c : Fin row.length,
        prependRaw (row.take (c.1 + 1))
          (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest))

/-- Convert a `NormBarTuple 4 d` to a list of permutations of length `d + 1`. -/
def barTupleToList {d : ℕ} (t : BarTuple 4 d) : List (Equiv.Perm (Fin 4)) :=
  List.ofFn t

lemma barTupleToList_length {d : ℕ} (t : BarTuple 4 d) :
    (barTupleToList t).length = d + 1 := by
  simp [barTupleToList]

/-- Table reduction `TR : NormBarE 4 d →ₗ[ZMod 2] SurjChain` (projected to valid surjections). -/
noncomputable def tableRed (d : ℕ) : NormBarE 4 d →ₗ[ZMod 2] SurjChain :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTuple 4 d =>
    surjProj (tableRedRaw Finset.univ (barTupleToList t.1))

lemma tableRed_single (d : ℕ) (t : NormBarTuple 4 d) :
    tableRed d (Finsupp.single t 1) = surjProj (tableRedRaw Finset.univ (barTupleToList t.1)) := by
  simp [tableRed]

lemma tableRedRaw_map (τ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4))
    (rows : List (Equiv.Perm (Fin 4))) :
    tableRedRaw (rem.image τ) (rows.map (τ * ·)) = mapWordLinear τ (tableRedRaw rem rows) := by
  induction rows generalizing rem with
  | nil => simp [tableRedRaw]
  | cons σ rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, tableRedRaw, mapWordLinear_single, permRow_map]
    | cons σ' rest' =>
      simp only [List.map_cons, tableRedRaw, map_sum]
      have hlen : (permRow (τ * σ) (rem.image τ)).length = (permRow σ rem).length := by
        rw [permRow_map, List.length_map]
      refine Finset.sum_nbij (fun c : Fin (permRow (τ * σ) (rem.image τ)).length =>
          (⟨c.1, by omega⟩ : Fin (permRow σ rem).length))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ h
        cases a; cases b; simp at h; simp [h]
      · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _
        dsimp only
        rw [mapWordLinear_prependRaw]
        have htake : (permRow (τ * σ) (rem.image τ)).take (c.1 + 1) =
            ((permRow σ rem).take (c.1 + 1)).map τ := by
          generalize c.1 = k
          rw [permRow_map, ← List.map_take]
        have hrem : rem.image τ \ ((permRow (τ * σ) (rem.image τ)).take c.1).toFinset =
            (rem \ ((permRow σ rem).take c.1).toFinset).image τ := by
          generalize c.1 = k
          rw [permRow_map, ← List.map_take]
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_image, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
            exact ⟨x, ⟨hx, fun hx' => hnot ⟨x, hx', rfl⟩⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
            exact ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => hnot (τ.injective hzx ▸ hz)⟩
        rw [htake, hrem, ← List.map_cons, ih]

/-- `tableRed` is `Σ₄`-equivariant. -/
theorem tableRed_equivariant (d : ℕ) (σ : Equiv.Perm (Fin 4)) (x : NormBarE 4 d) :
    tableRed d (normBarAction 4 d σ x) = mapWordLinear σ (tableRed d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle t k =>
    have hsc : Finsupp.single t k = k • Finsupp.single t (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [normBarAction_single, tableRed_single, tableRed_single]
    have hlist : barTupleToList (permActTuple σ t).1 = (barTupleToList t.1).map (σ * ·) := by
      simp [barTupleToList, permActTuple, List.map_ofFn]
      rfl
    have huniv : (Finset.univ : Finset (Fin 4)).image σ = Finset.univ := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm y, by simp⟩
    rw [hlist, ← huniv, tableRedRaw_map, huniv]
    have hm := (mapWordLinear_surjProjRem σ Finset.univ (tableRedRaw Finset.univ (barTupleToList t.1))).symm
    rw [huniv] at hm
    exact hm

/-! ### Part 3: Support invariants, single-element drop bijection, and `tableRed_diff` -/

private lemma prependRaw_support_mem (p : List (Fin 4)) (T : SurjChain) (w : List (Fin 4))
    (hw : w ∈ (prependRaw p T).support) :
    ∃ u ∈ T.support, w = p ++ u := by
  by_contra hnone
  push_neg at hnone
  have hzero : (prependRaw p T) w = 0 := by
    have hTsum : T = ∑ u ∈ T.support, Finsupp.single u (T u) := (Finsupp.sum_single T).symm
    rw [hTsum, map_sum, Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro u hu
    have hsc : Finsupp.single u (T u) = T u • Finsupp.single u (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, prependRaw_single, Finsupp.smul_apply,
      Finsupp.single_apply, if_neg (Ne.symm (hnone u hu)), smul_zero]
  exact Finsupp.mem_support_iff.mp hw hzero

private lemma surjProjRem_prependRaw_surjProjRem (rem rem_c : Finset (Fin 4)) (p : List (Fin 4))
    (T : SurjChain) (hTsup : ∀ u ∈ T.support, ∀ x : Fin 4, x ∈ u ↔ x ∈ rem_c) :
    surjProjRem rem (prependRaw p (surjProjRem rem_c T)) = surjProjRem rem (prependRaw p T) := by
  have hTsum : T = ∑ u ∈ T.support, Finsupp.single u (T u) := (Finsupp.sum_single T).symm
  rw [hTsum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hsc : Finsupp.single u (T u) = T u • Finsupp.single u (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc]; simp only [LinearMap.map_smul]; apply congrArg (T u • ·)
  rw [surjProjRem_single]
  by_cases hgu : IsGoodFor rem_c u
  · rw [if_pos hgu]
  · rw [if_neg hgu, LinearMap.map_zero, LinearMap.map_zero, prependRaw_single, surjProjRem_single, if_neg]
    intro hgf
    apply hgu
    refine ⟨fun x hx => (hTsup u hu x).mpr hx, fun j hj => ?_⟩
    have hj' : p.length + j + 1 < (p ++ u).length := by
      rw [List.length_append]; omega
    have hne := hgf.2 (p.length + j) hj'
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (by omega)] at hne
    have h1 : p.length + j - p.length = j := by omega
    have h2 : p.length + j + 1 - p.length = j + 1 := by omega
    simpa [h1, h2] using hne

private lemma mem_support_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → SurjChain)
    {w : List (Fin 4)} (hw : w ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, w ∈ (f i).support := by
  induction s using Finset.induction_on with
  | empty => simp at hw
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · rcases ih h2 with ⟨i, hi, hwi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hwi⟩

/-- Every word in the support of `tableRedRaw rem rows` uses only elements of `rem`
and contains every element of `rem`. -/
lemma tableRedRaw_support_mem (rem : Finset (Fin 4)) (rows : List (Equiv.Perm (Fin 4)))
    (hrows : rows ≠ []) (w : List (Fin 4)) (hw : w ∈ (tableRedRaw rem rows).support) :
    ∀ x : Fin 4, x ∈ w ↔ x ∈ rem := by
  induction rows generalizing rem w with
  | nil => exact absurd rfl hrows
  | cons σ rest ih =>
    cases rest with
    | nil =>
      simp only [tableRedRaw, Finsupp.support_single_ne_zero _ (by decide : (1 : ZMod 2) ≠ 0),
        Finset.mem_singleton] at hw
      subst hw
      exact mem_permRow σ rem
    | cons σ' rest' =>
      simp only [tableRedRaw] at hw
      rcases mem_support_finset_sum Finset.univ _ hw with ⟨c, _, hc⟩
      rcases prependRaw_support_mem _ _ _ hc with ⟨u, hu, rfl⟩
      have ihu := ih (rem \ ((permRow σ rem).take c.1).toFinset) (by simp) u hu
      intro x
      rw [List.mem_append, ihu, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · rintro (hx1 | ⟨hx2, _⟩)
        · exact (mem_permRow σ rem x).mp (List.mem_of_mem_take hx1)
        · exact hx2
      · intro hx
        by_cases ht : x ∈ (permRow σ rem).take c.1
        · left
          have hsub : (permRow σ rem).take c.1 <+: (permRow σ rem).take (c.1 + 1) := by
            rw [take_succ_eq_append _ c.2]
            exact List.prefix_append _ _
          exact hsub.subset ht
        · right; exact ⟨hx, ht⟩

/-- Linear map helper: `dropUnique e (prependRaw p T)` when `e ∉ p`. -/
private lemma dropUnique_prependRaw_of_not_mem (e : Fin 4) (p : List (Fin 4)) (hp : e ∉ p)
    (T : SurjChain) :
    dropUnique e (prependRaw p T) = prependRaw p (dropUnique e T) := by
  induction T using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle u k =>
    have hsc : Finsupp.single u k = k • Finsupp.single u (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [prependRaw_single, dropUnique_single, dropUnique_single, map_sum]
    have hlen : (p ++ u).length = p.length + u.length := List.length_append p u
    rw [sum_fin_add hlen (fun j : Fin (p ++ u).length =>
      if (p ++ u)[j.1]'j.2 = e ∧ e ∉ (p ++ u).eraseIdx j.1 then
        Finsupp.single ((p ++ u).eraseIdx j.1) (1 : ZMod 2) else 0)]
    have hfirst : (∑ j : Fin p.length,
        if (p ++ u)[j.1]'(by omega) = e ∧ e ∉ (p ++ u).eraseIdx j.1 then
          Finsupp.single ((p ++ u).eraseIdx j.1) (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨heq, _⟩
      rw [List.getElem_append_left j.2] at heq
      exact hp (heq ▸ List.getElem_mem j.2)
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (p ++ u)[p.length + j.1]'(by omega) = u[j.1]'j.2 := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1; omega
    have her : (p ++ u).eraseIdx (p.length + j.1) = p ++ u.eraseIdx j.1 := by
      rw [List.eraseIdx_append_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hget, her]
    by_cases hcond : u[j.1]'j.2 = e ∧ e ∉ u.eraseIdx j.1
    · have hcond' : u[j.1]'j.2 = e ∧ e ∉ p ++ u.eraseIdx j.1 :=
        ⟨hcond.1, by rw [List.mem_append]; push_neg; exact ⟨hp, hcond.2⟩⟩
      rw [if_pos hcond', if_pos hcond, prependRaw_single]
    · have hcond' : ¬ (u[j.1]'j.2 = e ∧ e ∉ p ++ u.eraseIdx j.1) := by
        intro ⟨h1, h2⟩
        apply hcond
        refine ⟨h1, fun hmem => h2 (List.mem_append_right p hmem)⟩
      rw [if_neg hcond', if_neg hcond, LinearMap.map_zero]

/-- Linear map helper: `dropUnique e (prependRaw p T) = 0` when `e ∈ p` and `e ∈ u` for all `u ∈ T.support`. -/
private lemma dropUnique_prependRaw_of_mem_both (e : Fin 4) (p : List (Fin 4)) (hp : e ∈ p)
    (T : SurjChain) (hT : ∀ u ∈ T.support, e ∈ u) :
    dropUnique e (prependRaw p T) = 0 := by
  have hTsum : T = ∑ u ∈ T.support, Finsupp.single u (T u) := (Finsupp.sum_single T).symm
  rw [hTsum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro u hu
  have hsc : Finsupp.single u (T u) = T u • Finsupp.single u (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc, LinearMap.map_smul, LinearMap.map_smul, prependRaw_single, dropUnique_single]
  have hzero : (∑ j : Fin (p ++ u).length,
      if (p ++ u)[j.1]'j.2 = e ∧ e ∉ (p ++ u).eraseIdx j.1 then
        Finsupp.single ((p ++ u).eraseIdx j.1) (1 : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨_, hnot⟩
    apply hnot
    by_cases hj : j.1 < p.length
    · rw [List.eraseIdx_append_of_lt_length hj, List.mem_append]
      exact Or.inr (hT u hu)
    · rw [List.eraseIdx_append_of_length_le (by omega), List.mem_append]
      exact Or.inl hp
  rw [hzero, smul_zero]

/-- Linear map helper: `dropUnique e (prependRaw p T) = prependRaw (p.eraseIdx m) T`
when `p` is Nodup, `p[m] = e`, and `e ∉ u` for all `u ∈ T.support`. -/
private lemma dropUnique_prependRaw_of_mem_left (e : Fin 4) (p : List (Fin 4)) (hnd : p.Nodup)
    (m : ℕ) (hm : m < p.length) (hpm : p[m]'hm = e)
    (T : SurjChain) (hT : ∀ u ∈ T.support, e ∉ u) :
    dropUnique e (prependRaw p T) = prependRaw (p.eraseIdx m) T := by
  have hTsum : T = ∑ u ∈ T.support, Finsupp.single u (T u) := (Finsupp.sum_single T).symm
  rw [hTsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hsc : Finsupp.single u (T u) = T u • Finsupp.single u (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
  rw [prependRaw_single, prependRaw_single, dropUnique_single]
  let m0 : Fin (p ++ u).length := ⟨m, by rw [List.length_append]; omega⟩
  rw [Finset.sum_eq_single m0]
  · have hget : (p ++ u)[m0.1]'m0.2 = e := by
      rw [List.getElem_append_left hm]; exact hpm
    have her : (p ++ u).eraseIdx m0.1 = p.eraseIdx m ++ u :=
      List.eraseIdx_append_of_lt_length hm u
    have hnot : e ∉ p.eraseIdx m ++ u := by
      rw [List.mem_append]; push_neg
      refine ⟨?_, hT u hu⟩
      intro hmem
      obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hmem
      by_cases hkm : k < m
      · rw [getElem_eraseIdx_lt hkm] at hk
        have := nodup_getElem_inj hnd (by omega) hm (hk.trans hpm.symm)
        omega
      · rw [getElem_eraseIdx_ge (by omega) hm] at hk
        have hk_lt' : k + 1 < p.length := by rw [List.length_eraseIdx_of_lt hm] at hk_lt; omega
        have := nodup_getElem_inj hnd hk_lt' hm (hk.trans hpm.symm)
        omega
    rw [her, if_pos ⟨hget, hnot⟩]
  · intro j _ hne
    rw [if_neg]
    rintro ⟨hget, _⟩
    by_cases hj : j.1 < p.length
    · rw [List.getElem_append_left hj] at hget
      have := nodup_getElem_inj hnd hj hm (hget.trans hpm.symm)
      exact hne (Fin.ext this)
    · rw [List.getElem_append_right (by omega)] at hget
      exact hT u hu (hget ▸ List.getElem_mem _)
  · intro h; exact absurd (Finset.mem_univ m0) h

/-- Exact 1-to-1 single-element-drop bijection for `tableRedRaw`:
deleting the unique occurrence of `e` from `tableRedRaw (insert e S) rows` yields `tableRedRaw S rows`. -/
theorem dropUnique_tableRedRaw (S : Finset (Fin 4)) (e : Fin 4) (he : e ∉ S) (hS : S.Nonempty)
    (rows : List (Equiv.Perm (Fin 4))) (hrows : rows ≠ []) :
    dropUnique e (tableRedRaw (insert e S) rows) = tableRedRaw S rows := by
  induction rows generalizing S with
  | nil => exact absurd rfl hrows
  | cons σ rest ih =>
    obtain ⟨m, hm_eq, hm_er⟩ := permRow_erase σ S e he
    have hlen_e : (permRow σ (insert e S)).length = S.card + 1 := by
      rw [permRow_length, Finset.card_insert_of_not_mem he]
    have hlen_S : (permRow σ S).length = S.card := permRow_length σ S
    cases rest with
    | nil =>
      simp only [tableRedRaw, dropUnique_single]
      rw [Finset.sum_eq_single m]
      · have hnot : e ∉ (permRow σ (insert e S)).eraseIdx m.1 := by
          rw [hm_er, mem_permRow]; exact he
        rw [if_pos ⟨hm_eq, hnot⟩, hm_er]
      · intro j _ hne
        rw [if_neg]
        rintro ⟨hget, _⟩
        have hnd := permRow_nodup σ (insert e S)
        have := nodup_getElem_inj hnd j.2 m.2 (hget.trans hm_eq.symm)
        exact hne (Fin.ext this)
      · intro h; exact absurd (Finset.mem_univ m) h
    | cons σ' rest' =>
      simp only [tableRedRaw, map_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      -- The term c = m vanishes because e is in both pref and T_m
      have hm_zero : dropUnique e (prependRaw ((permRow σ (insert e S)).take (m.1 + 1))
          (tableRedRaw (insert e S \ ((permRow σ (insert e S)).take m.1).toFinset) (σ' :: rest'))) = 0 := by
        apply dropUnique_prependRaw_of_mem_both
        · rw [take_succ_eq_append _ m.2, List.mem_append, List.mem_singleton]
          exact Or.inr hm_eq.symm
        · intro u hu
          rw [tableRedRaw_support_mem _ _ (by simp) u hu]
          rw [Finset.mem_sdiff, List.mem_toFinset]
          refine ⟨Finset.mem_insert_self e S, ?_⟩
          intro hmem
          obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hmem
          have hklt : k < m.1 := by
            rw [List.length_take] at hk_lt; omega
          have hget : (permRow σ (insert e S))[k]'(by omega) = e := by
            simpa [List.getElem_take] using hk
          have := nodup_getElem_inj (permRow_nodup σ (insert e S)) (by omega) m.2 (hget.trans hm_eq.symm)
          omega
      rw [hm_zero, zero_add]
      -- Bijection between (Finset.univ.erase m) and Fin (permRow σ S).length via succAbove
      let f_emb : Fin (permRow σ S).length → Fin (permRow σ (insert e S)).length :=
        fun j => (⟨m.1, by omega⟩ : Fin ((permRow σ S).length + 1)).succAbove j |>.cast (by omega)
      symm
      refine Finset.sum_nbij f_emb ?_ ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [f_emb] at hval
        exact Fin.succAbove_ne (⟨m.1, by omega⟩ : Fin ((permRow σ S).length + 1)) j (Fin.ext hval)
      · intro a _ b _ h
        have hval := congrArg Fin.val h
        dsimp [f_emb] at hval
        exact Fin.succAbove_right_injective (Fin.ext hval)
      · intro c hc
        rw [Finset.mem_coe, Finset.mem_erase] at hc
        have hne : (⟨c.1, by omega⟩ : Fin ((permRow σ S).length + 1)) ≠ ⟨m.1, by omega⟩ := by
          intro h; exact hc.1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        refine ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), Fin.ext ?_⟩
        dsimp [f_emb]
        exact congrArg Fin.val hj
      · intro j _
        by_cases hlt : j.1 < m.1
        · have hfval : (f_emb j).1 = j.1 := by
            dsimp [f_emb]
            rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < ⟨m.1, by omega⟩ from hlt)]
            rfl
          have htake1 : (permRow σ (insert e S)).take ((f_emb j).1 + 1) = (permRow σ S).take (j.1 + 1) := by
            rw [hfval]
            have hjlt : j.1 < m.1 := hlt
            generalize j.1 = jj at hjlt ⊢
            rw [← hm_er]
            apply List.ext_getElem
            · rw [List.length_take, List.length_take, List.length_eraseIdx_of_lt m.2]; omega
            · intro i h1 h2
              rw [List.length_take] at h1
              rw [List.getElem_take, List.getElem_take, getElem_eraseIdx_lt (by omega)]
          have htake0 : (permRow σ (insert e S)).take (f_emb j).1 = (permRow σ S).take j.1 := by
            rw [hfval]
            have hjlt : j.1 < m.1 := hlt
            generalize j.1 = jj at hjlt ⊢
            rw [← hm_er]
            apply List.ext_getElem
            · rw [List.length_take, List.length_take, List.length_eraseIdx_of_lt m.2]; omega
            · intro i h1 h2
              rw [List.length_take] at h1
              rw [List.getElem_take, List.getElem_take, getElem_eraseIdx_lt (by omega)]
          have he_not_p : e ∉ (permRow σ S).take (j.1 + 1) := by
            intro hmem; exact he ((mem_permRow σ S e).mp (List.mem_of_mem_take hmem))
          have hrem_eq : insert e S \ ((permRow σ (insert e S)).take (f_emb j).1).toFinset =
              insert e (S \ ((permRow σ S).take j.1).toFinset) := by
            rw [htake0]
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
            constructor
            · rintro ⟨rfl | hx, hnot⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hnot⟩
            · rintro (hxe | ⟨hx, hnot⟩)
              · rw [hxe]
                exact ⟨Or.inl rfl, fun hmem => he ((mem_permRow σ S e).mp (List.mem_of_mem_take hmem))⟩
              · exact ⟨Or.inr hx, hnot⟩
          have hSne : (S \ ((permRow σ S).take j.1).toFinset).Nonempty := by
            refine ⟨(permRow σ S)[j.1]'j.2, Finset.mem_sdiff.mpr ⟨(mem_permRow σ S _).mp (List.getElem_mem j.2), ?_⟩⟩
            rw [List.mem_toFinset]
            intro hmem
            obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hmem
            have hklt : k < j.1 := by rw [List.length_take] at hk_lt; omega
            have hget : (permRow σ S)[k]'(by omega) = (permRow σ S)[j.1]'j.2 := by
              simpa [List.getElem_take] using hk
            have := nodup_getElem_inj (permRow_nodup σ S) (by omega) j.2 hget
            omega
          have he_not_S' : e ∉ S \ ((permRow σ S).take j.1).toFinset :=
            fun h => he (Finset.mem_sdiff.mp h).1
          rw [htake1, hrem_eq, dropUnique_prependRaw_of_not_mem e _ he_not_p,
            ih _ he_not_S' hSne (by simp)]
        · have hfval : (f_emb j).1 = j.1 + 1 := by
            dsimp [f_emb]
            rw [Fin.succAbove_of_le_castSucc _ _ (show (⟨m.1, by omega⟩ : Fin _) ≤ j.castSucc from by
              show m.1 ≤ j.1; omega)]
            rfl
          have hmlt : m.1 < ((permRow σ (insert e S)).take ((f_emb j).1 + 1)).length := by
            rw [List.length_take]; omega
          have htake_er : ((permRow σ (insert e S)).take ((f_emb j).1 + 1)).eraseIdx m.1 =
              (permRow σ S).take (j.1 + 1) := by
            rw [hfval]
            have hge : m.1 ≤ j.1 := by omega
            have hj2 : j.1 < (permRow σ S).length := j.2
            generalize j.1 = jj at hge hj2 ⊢
            rw [← hm_er]
            apply List.ext_getElem
            · rw [List.length_eraseIdx_of_lt (by rw [List.length_take]; omega),
                List.length_take, List.length_take, List.length_eraseIdx_of_lt m.2]; omega
            · intro i h1 h2
              by_cases him : i < m.1
              · rw [getElem_eraseIdx_lt him, List.getElem_take, List.getElem_take, getElem_eraseIdx_lt him]
              · rw [getElem_eraseIdx_ge (by omega) (by rw [List.length_take]; omega),
                  List.getElem_take, List.getElem_take, getElem_eraseIdx_ge (by omega) m.2]
          have hrem_eq : insert e S \ ((permRow σ (insert e S)).take (f_emb j).1).toFinset =
              S \ ((permRow σ S).take j.1).toFinset := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
            have htake_mem : ∀ y, y ∈ (permRow σ (insert e S)).take (f_emb j).1 ↔
                y = e ∨ y ∈ (permRow σ S).take j.1 := by
              intro y
              have hlen1 : ((permRow σ (insert e S)).take (f_emb j).1).length = j.1 + 1 := by
                rw [List.length_take]; omega
              have hlen2 : ((permRow σ S).take j.1).length = j.1 := by
                rw [List.length_take]; omega
              have hj2 : j.1 < (permRow σ S).length := j.2
              have hge : m.1 ≤ j.1 := by omega
              rw [hfval] at hlen1 ⊢
              generalize j.1 = jj at hlen1 hlen2 hj2 hge ⊢
              rw [← hm_er]
              constructor
              · intro hy
                obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hy
                have hkle : k < jj + 1 := by omega
                have hget : (permRow σ (insert e S))[k]'(by omega) = y := by
                  simpa [List.getElem_take] using hk
                by_cases hkm : k = m.1
                · left; subst hkm; exact hget.symm.trans hm_eq
                · right
                  by_cases hkl : k < m.1
                  · have h1 : (((permRow σ (insert e S)).eraseIdx m.1).take jj)[k]'(by
                        rw [List.length_take, List.length_eraseIdx_of_lt m.2]; omega) = y := by
                      rw [List.getElem_take, getElem_eraseIdx_lt hkl]; exact hget
                    rw [← h1]; exact List.getElem_mem _
                  · have h1 : (((permRow σ (insert e S)).eraseIdx m.1).take jj)[k - 1]'(by
                        rw [List.length_take, List.length_eraseIdx_of_lt m.2]; omega) = y := by
                      rw [List.getElem_take, getElem_eraseIdx_ge (by omega) m.2]
                      have hk1 : k - 1 + 1 = k := by omega
                      simpa [hk1] using hget
                    rw [← h1]; exact List.getElem_mem _
              · rintro (hye | hy)
                · rw [hye]
                  have hget : ((permRow σ (insert e S)).take (jj + 1))[m.1]'(by omega) = e := by
                    rw [List.getElem_take]; exact hm_eq
                  have hmem_m := List.getElem_mem (l := (permRow σ (insert e S)).take (jj + 1)) (n := m.1) (by omega)
                  rwa [hget] at hmem_m
                · obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hy
                  have hklt : k < jj := by
                    rw [List.length_take, List.length_eraseIdx_of_lt m.2] at hk_lt; omega
                  have hget : ((permRow σ (insert e S)).eraseIdx m.1)[k]'(by rw [List.length_eraseIdx_of_lt m.2]; omega) = y := by
                    simpa [List.getElem_take] using hk
                  by_cases hkm : k < m.1
                  · rw [getElem_eraseIdx_lt hkm] at hget
                    have : ((permRow σ (insert e S)).take (jj + 1))[k]'(by omega) = y := by
                      rw [List.getElem_take]; exact hget
                    rw [← this]; exact List.getElem_mem _
                  · rw [getElem_eraseIdx_ge (by omega) m.2] at hget
                    have : ((permRow σ (insert e S)).take (jj + 1))[k + 1]'(by omega) = y := by
                      rw [List.getElem_take]; exact hget
                    rw [← this]; exact List.getElem_mem _
            rw [htake_mem]
            constructor
            · rintro ⟨rfl | hx, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hx, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hx, hnot⟩
              exact ⟨Or.inr hx, by rintro (rfl | h); exact he hx; exact hnot h⟩
          rw [hrem_eq]
          symm
          rw [dropUnique_prependRaw_of_mem_left e _ (permRow_nodup σ (insert e S)).take m.1 hmlt
            (by rw [List.getElem_take]; exact hm_eq)]
          · rw [htake_er]
          · intro u hu
            rw [tableRedRaw_support_mem _ _ (by simp) u hu]
            intro h; exact he (Finset.mem_sdiff.mp h).1

/-- Splitting `surjDiffRem rem (prependRaw pref (single u 1))` for `pref = row.take (c + 1)`. -/
private lemma surjDiffRem_prependRaw_take (rem : Finset (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (c : Fin (permRow σ rem).length) (T : SurjChain)
    (hT : ∀ u ∈ T.support, ∀ x, x ∈ u ↔ x ∈ rem \ ((permRow σ rem).take c.1).toFinset) :
    surjDiffRem rem (prependRaw ((permRow σ rem).take (c.1 + 1)) T) =
      surjProjRem rem (prependRaw ((permRow σ rem).take c.1) T) +
      surjProjRem rem (prependRaw ((permRow σ rem).take (c.1 + 1))
        (surjDiffRem (rem \ ((permRow σ rem).take c.1).toFinset) T)) +
      surjProjRem rem (prependRaw ((permRow σ rem).take (c.1 + 1))
        (dropUnique ((permRow σ rem)[c.1]'c.2) T)) := by
  let row := permRow σ rem
  have hrow_len : row.length = (permRow σ rem).length := rfl
  let pref := row.take (c.1 + 1)
  let pref0 := row.take c.1
  let rem_c := rem \ pref0.toFinset
  let e := row[c.1]'c.2
  have hTsum : T = ∑ u ∈ T.support, Finsupp.single u (T u) := (Finsupp.sum_single T).symm
  rw [hTsum]
  simp only [map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hsc : Finsupp.single u (T u) = T u • Finsupp.single u (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc]
  simp only [LinearMap.map_smul, ← smul_add]
  congr 1
  rw [prependRaw_single, prependRaw_single, surjDiffRem_single, surjDiffRem_single, dropUnique_single]
  simp only [map_sum]
  have hpref_len : pref.length = c.1 + 1 := by
    dsimp [pref]; rw [List.length_take]; omega
  have hlen : (pref ++ u).length = (c.1 + 1) + u.length := by
    rw [List.length_append, hpref_len]
  rw [sum_fin_add hlen (fun j : Fin (pref ++ u).length =>
    surjProjRem rem (Finsupp.single ((pref ++ u).eraseIdx j.1) 1))]
  dsimp only
  -- First sum: j < c.1 + 1
  have hfirst : (∑ j : Fin (c.1 + 1),
      surjProjRem rem (Finsupp.single ((pref ++ u).eraseIdx j.1) 1)) =
      surjProjRem rem (Finsupp.single (pref0 ++ u) 1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hlt_zero : (∑ j : Fin c.1,
        surjProjRem rem (Finsupp.single ((pref ++ u).eraseIdx j.1) 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [surjProjRem_single, if_neg]
      rintro ⟨hsurj, _⟩
      have hmem := hsurj (row[j.1]'(by omega)) ((mem_permRow σ rem _).mp (List.getElem_mem _))
      rw [List.eraseIdx_append_of_lt_length (by omega), List.mem_append] at hmem
      rcases hmem with h1 | h2
      · obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem h1
        have hnd : pref.Nodup := (permRow_nodup σ rem).take
        have hgetj : pref[j.1]'(by omega) = row[j.1]'(by omega) := List.getElem_take row
        by_cases hkj : k < j.1
        · rw [getElem_eraseIdx_lt hkj] at hk
          have := nodup_getElem_inj hnd (by omega) (by omega) (hk.trans hgetj.symm); omega
        · rw [getElem_eraseIdx_ge (by omega) (by omega)] at hk
          have hk_lt' : k + 1 < pref.length := by rw [List.length_eraseIdx_of_lt (by omega)] at hk_lt; omega
          have := nodup_getElem_inj hnd hk_lt' (by omega) (hk.trans hgetj.symm); omega
      · rw [hT u hu, Finset.mem_sdiff, List.mem_toFinset] at h2
        apply h2.2
        have hget0 : pref0[j.1]'(by dsimp [pref0]; rw [List.length_take]; omega) = row[j.1]'(by omega) :=
          List.getElem_take row
        exact hget0 ▸ List.getElem_mem _
    rw [hlt_zero, zero_add]
    have her : (pref ++ u).eraseIdx c.1 = pref0 ++ u := by
      rw [List.eraseIdx_append_of_lt_length (by omega)]
      congr 1
      dsimp [pref, pref0]
      rw [take_succ_eq_append _ c.2, List.eraseIdx_append_of_length_le (by rw [List.length_take]; omega)]
      have hsub : c.1 - (row.take c.1).length = 0 := by rw [List.length_take]; omega
      rw [hsub]; simp only [List.eraseIdx_zero, List.tail_cons, List.append_nil]; rfl
    exact congrArg (fun l => surjProjRem rem (Finsupp.single l 1)) her
  rw [hfirst]
  conv_rhs => rw [add_assoc]
  congr 1
  -- Second sum: j = (c.1 + 1) + k for k : Fin u.length
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have her : (pref ++ u).eraseIdx (c.1 + 1 + k.1) = pref ++ u.eraseIdx k.1 := by
    rw [List.eraseIdx_append_of_length_le (by omega), hpref_len, Nat.add_sub_cancel_left]
  rw [her]
  have hmem_rem_c : ∀ x ∈ rem, x ∈ pref ++ u.eraseIdx k.1 ↔
      x ∈ pref0 ∨ x = e ∨ x ∈ u.eraseIdx k.1 := by
    intro x _
    rw [List.mem_append]
    dsimp [pref]
    rw [take_succ_eq_append _ c.2, List.mem_append, List.mem_singleton]
    tauto
  by_cases heu : e ∈ u.eraseIdx k.1
  · -- Case (a): e ∈ u.eraseIdx k.1 -> dropUnique term is 0
    have hdrop0 : (if u[k.1]'k.2 = e ∧ e ∉ u.eraseIdx k.1 then
        Finsupp.single (u.eraseIdx k.1) (1 : ZMod 2) else 0) = 0 := by
      rw [if_neg]; tauto
    rw [hdrop0, LinearMap.map_zero, LinearMap.map_zero, add_zero]
    rw [surjProjRem_single, surjProjRem_single]
    by_cases hgood_u : IsGoodFor rem_c (u.eraseIdx k.1)
    · rw [if_pos hgood_u, prependRaw_single, surjProjRem_single]
    · rw [if_neg hgood_u, LinearMap.map_zero, LinearMap.map_zero, if_neg]
      intro hgood_full
      apply hgood_u
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_sdiff, List.mem_toFinset] at hx
        have := (hmem_rem_c x hx.1).mp (hgood_full.1 x hx.1)
        rcases this with h1 | rfl | h3
        · exact absurd h1 hx.2
        · exact heu
        · exact h3
      · intro i hi
        have hi' : pref.length + i + 1 < (pref ++ u.eraseIdx k.1).length := by
          rw [List.length_append]; omega
        have hne := hgood_full.2 (pref.length + i) hi'
        rw [List.getElem_append_right (Nat.le_add_right _ _),
          List.getElem_append_right (by omega)] at hne
        have h1 : pref.length + i - pref.length = i := by omega
        have h2 : pref.length + i + 1 - pref.length = i + 1 := by omega
        simpa [h1, h2] using hne
  · -- Case (b): e ∉ u.eraseIdx k.1 -> surjDiffRem rem_c term is 0, and u[k] MUST be e!
    have he_in_u : e ∈ u := by
      rw [hT u hu, Finset.mem_sdiff, List.mem_toFinset]
      refine ⟨(mem_permRow σ rem e).mp (List.getElem_mem c.2), ?_⟩
      intro hmem
      obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hmem
      have hjlt : j < c.1 := by rw [List.length_take] at hj_lt; omega
      have hget : row[j]'(by omega) = e := by simpa [List.getElem_take] using hj
      have := nodup_getElem_inj (permRow_nodup σ rem) (by omega) c.2 hget
      omega
    have huk : u[k.1]'k.2 = e := by
      by_contra hne
      apply heu
      obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem he_in_u
      have hjk : j ≠ k.1 := fun h => hne (h ▸ hj)
      by_cases hlt : j < k.1
      · have hget : (u.eraseIdx k.1)[j]'(by rw [List.length_eraseIdx_of_lt k.2]; omega) = e := by
          rw [getElem_eraseIdx_lt hlt]; exact hj
        exact hget ▸ List.getElem_mem _
      · have hget : (u.eraseIdx k.1)[j - 1]'(by rw [List.length_eraseIdx_of_lt k.2]; omega) = e := by
          rw [getElem_eraseIdx_ge (by omega) k.2]
          have hj1 : j - 1 + 1 = j := by omega
          simpa [hj1] using hj
        exact hget ▸ List.getElem_mem _
    have hgood_u_false : ¬ IsGoodFor rem_c (u.eraseIdx k.1) := by
      intro ⟨h1, _⟩
      exact heu (h1 e (Finset.mem_sdiff.mpr ⟨(mem_permRow σ rem e).mp (List.getElem_mem c.2), by
        rw [List.mem_toFinset]
        intro hmem
        obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hmem
        have hjlt : j < c.1 := by rw [List.length_take] at hj_lt; omega
        have hget : row[j]'(by omega) = e := by simpa [pref0, List.getElem_take] using hj
        have := nodup_getElem_inj (permRow_nodup σ rem) (by omega) c.2 hget
        omega⟩))
    conv_rhs => rw [surjProjRem_single]
    rw [if_neg hgood_u_false, LinearMap.map_zero, LinearMap.map_zero, zero_add]
    rw [if_pos ⟨huk, heu⟩, prependRaw_single]

/-- On a singleton `rem = {e}` with `rows.length ≥ 2`, `dropUnique e (tableRedRaw {e} rows) = 0`. -/
private lemma dropUnique_tableRedRaw_singleton_ge2 (e : Fin 4) (rows : List (Equiv.Perm (Fin 4)))
    (hrows : 2 ≤ rows.length) :
    dropUnique e (tableRedRaw {e} rows) = 0 := by
  match rows with
  | [] => simp at hrows
  | [_] => simp at hrows
  | σ :: σ' :: rest =>
    simp only [tableRedRaw]
    have hrow : permRow σ {e} = [e] := by
      have hlen : (permRow σ {e}).length = 1 := by rw [permRow_length, Finset.card_singleton]
      have hmem : e ∈ permRow σ {e} := (mem_permRow σ {e} e).mpr (Finset.mem_singleton_self e)
      cases h : permRow σ {e} with
      | nil => rw [h] at hlen; simp at hlen
      | cons a t =>
        rw [h] at hlen hmem
        cases t with
        | nil =>
          simp only [List.mem_singleton] at hmem
          rw [hmem]
        | cons _ _ => simp at hlen
    have hlen1 : (permRow σ {e}).length = 1 := by rw [hrow]; rfl
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (permRow σ {e}).length)]
    · have htake1 : (permRow σ {e}).take 1 = [e] := by rw [hrow]; rfl
      have htake0 : (permRow σ {e}).take 0 = [] := rfl
      rw [htake1, htake0]
      simp only [List.toFinset_nil, Finset.sdiff_empty]
      apply dropUnique_prependRaw_of_mem_both
      · simp
      · intro u hu
        rw [tableRedRaw_support_mem {e} (σ' :: rest) (by simp) u hu]
        exact Finset.mem_singleton_self e
    · intro c _ hne; exact absurd (Fin.ext (by omega)) hne
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Main Chain-Map Theorem for `tableRedRaw`** (Berger–Fresse 2004, Prop. 1.6.4):
`surjDiffRem rem (tableRedRaw rem rows) = ∑ i, surjProjRem rem (tableRedRaw rem (rows.eraseIdx i))`. -/
theorem surjDiffRem_tableRedRaw (rem : Finset (Fin 4)) (hrem : rem.Nonempty)
    (rows : List (Equiv.Perm (Fin 4))) (hrows : 2 ≤ rows.length) :
    surjDiffRem rem (tableRedRaw rem rows) =
      ∑ i : Fin rows.length, surjProjRem rem (tableRedRaw rem (rows.eraseIdx i.1)) := by
  induction rows generalizing rem with
  | nil => simp at hrows
  | cons σ rest ih =>
    cases rest with
    | nil => simp at hrows
    | cons σ' rest' =>
      let row := permRow σ rem
      have hrow_eq : row.length = (permRow σ rem).length := rfl
      have hrow_len : 0 < row.length := by
        dsimp [row]; rw [permRow_length]; exact Finset.Nonempty.card_pos hrem
      simp only [tableRedRaw, map_sum]
      -- Apply surjDiffRem_prependRaw_take to each c : Fin row.length
      have hsplit : ∀ c : Fin row.length,
          surjDiffRem rem (prependRaw (row.take (c.1 + 1))
            (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest'))) =
          surjProjRem rem (prependRaw (row.take c.1)
            (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest'))) +
          surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (surjDiffRem (rem \ (row.take c.1).toFinset)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest')))) +
          surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (dropUnique (row[c.1]'c.2)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest')))) := fun c =>
        surjDiffRem_prependRaw_take rem σ c _ (tableRedRaw_support_mem _ (σ' :: rest') (List.cons_ne_nil _ _))
      have hsum_split : (∑ c : Fin (permRow σ rem).length,
          surjDiffRem rem (prependRaw ((permRow σ rem).take (c.1 + 1))
            (tableRedRaw (rem \ ((permRow σ rem).take c.1).toFinset) (σ' :: rest')))) =
        ((∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take c.1)
            (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest')))) +
         (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (surjDiffRem (rem \ (row.take c.1).toFinset)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest')))))) +
        (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (dropUnique (row[c.1]'c.2)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest'))))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hsplit c
      rw [hsum_split]
      -- Simplify the telescoping pair: ∑ c, A(c) + ∑ c, C(c)
      -- where A(c) = surjProjRem rem (prependRaw (row.take c) T_c)
      -- and C(c) = surjProjRem rem (prependRaw (row.take (c+1)) (dropUnique (row[c]) T_c))
      have hrem_ne : ∀ c : Fin row.length, (rem \ (row.take c.1).toFinset).Nonempty := by
        intro c
        refine ⟨row[c.1]'c.2, Finset.mem_sdiff.mpr ⟨(mem_permRow σ rem _).mp (List.getElem_mem c.2), ?_⟩⟩
        rw [List.mem_toFinset]
        intro hmem
        obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hmem
        have hklt : k < c.1 := by rw [List.length_take] at hk_lt; omega
        have hget : row[k]'(by omega) = row[c.1]'c.2 := by simpa [List.getElem_take] using hk
        have := nodup_getElem_inj (permRow_nodup σ rem) (by omega) c.2 hget
        omega
      have hrem_step : ∀ c : Fin row.length,
          rem \ (row.take c.1).toFinset =
            insert (row[c.1]'c.2) (rem \ (row.take (c.1 + 1)).toFinset) := by
        intro c
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
        have htake : row.take (c.1 + 1) = row.take c.1 ++ [row[c.1]'c.2] :=
          take_succ_eq_append _ c.2
        rw [htake, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩
          by_cases hxe : x = row[c.1]'c.2
          · exact Or.inl hxe
          · exact Or.inr ⟨hx, by rintro (h | h); exact hnot h; exact hxe h⟩
        · rintro (rfl | ⟨hx, hnot⟩)
          · refine ⟨(mem_permRow σ rem _).mp (List.getElem_mem c.2), ?_⟩
            intro hmem
            obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hmem
            have hklt : k < c.1 := by rw [List.length_take] at hk_lt; omega
            have hget : row[k]'(by omega) = row[c.1]'c.2 := by simpa [List.getElem_take] using hk
            have := nodup_getElem_inj (permRow_nodup σ rem) (by omega) c.2 hget
            omega
          · exact ⟨hx, fun h => hnot (Or.inl h)⟩
      have he_not_next : ∀ c : Fin row.length,
          row[c.1]'c.2 ∉ rem \ (row.take (c.1 + 1)).toFinset := by
        intro c h
        rw [Finset.mem_sdiff, List.mem_toFinset] at h
        apply h.2
        rw [take_succ_eq_append _ c.2, List.mem_append, List.mem_singleton]
        exact Or.inr rfl
      -- Compute dropUnique for c < row.length - 1
      have hdrop_lt : ∀ (c : Fin row.length) (hc : c.1 + 1 < row.length),
          dropUnique (row[c.1]'c.2) (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: rest')) =
            tableRedRaw (rem \ (row.take (c.1 + 1)).toFinset) (σ' :: rest') := by
        intro c hc
        rw [hrem_step c]
        exact dropUnique_tableRedRaw _ _ (he_not_next c) (hrem_ne ⟨c.1 + 1, hc⟩) _ (List.cons_ne_nil _ _)
      -- Split into rest' = [] (length 2) vs rest' ≠ [] (length ≥ 3)
      cases rest' with
      | nil =>
        -- Length 2: rows = [σ, σ']
        -- Middle sum (surjDiffRem of single permRow σ') is 0
        have hmid_zero : (∑ c : Fin row.length,
            surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (surjDiffRem (rem \ (row.take c.1).toFinset)
                (tableRedRaw (rem \ (row.take c.1).toFinset) [σ'])))) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          have hd0 : surjDiffRem (rem \ (row.take c.1).toFinset)
              (tableRedRaw (rem \ (row.take c.1).toFinset) [σ']) = 0 := by
            simp only [tableRedRaw, surjDiffRem_single]
            apply Finset.sum_eq_zero
            intro j _
            rw [surjProjRem_single, if_neg]
            rintro ⟨h1, _⟩
            let r' := permRow σ' (rem \ (row.take c.1).toFinset)
            have hr'_eq : r'.length = (permRow σ' (rem \ (row.take c.1).toFinset)).length := rfl
            have hmem := h1 (r'[j.1]'j.2) ((mem_permRow σ' _ _).mp (List.getElem_mem j.2))
            obtain ⟨k, hk_lt, hk⟩ := List.getElem_of_mem hmem
            have hnd := permRow_nodup σ' (rem \ (row.take c.1).toFinset)
            by_cases hkj : k < j.1
            · rw [getElem_eraseIdx_lt hkj] at hk
              have := nodup_getElem_inj hnd (by omega) j.2 hk; omega
            · rw [getElem_eraseIdx_ge (by omega) j.2] at hk
              have hk_lt' : k + 1 < r'.length := by rw [List.length_eraseIdx_of_lt j.2] at hk_lt; omega
              have := nodup_getElem_inj hnd hk_lt' j.2 hk; omega
          rw [hd0, LinearMap.map_zero, LinearMap.map_zero]
        rw [hmid_zero, add_zero]
        -- Telescoping sum of A(c) + C(c) gives A(0) + C(last) = TR([σ']) + TR([σ])
        have hlast_drop : dropUnique (row[row.length - 1]'(by omega))
            (tableRedRaw (rem \ (row.take (row.length - 1)).toFinset) [σ']) =
            Finsupp.single [] 1 := by
          have hsing : rem \ (row.take (row.length - 1)).toFinset = {row[row.length - 1]'(by omega)} := by
            rw [hrem_step ⟨row.length - 1, by omega⟩]
            have htake_all : row.take (row.length - 1 + 1) = row := by
              rw [Nat.sub_add_cancel hrow_len]; exact List.take_length row
            rw [htake_all]
            have hempty : rem \ row.toFinset = ∅ := by
              ext x; simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.not_mem_empty, iff_false, not_and, not_not]
              intro hx; exact (mem_permRow σ rem x).mpr hx
            rw [hempty]; rfl
          rw [hsing]
          simp only [tableRedRaw]
          have hrow' : permRow σ' {row[row.length - 1]'(by omega)} = [row[row.length - 1]'(by omega)] := by
            have hlen : (permRow σ' {row[row.length - 1]'(by omega)}).length = 1 := by
              rw [permRow_length, Finset.card_singleton]
            have hmem : row[row.length - 1]'(by omega) ∈ permRow σ' {row[row.length - 1]'(by omega)} :=
              (mem_permRow σ' _ _).mpr (Finset.mem_singleton_self _)
            cases h : permRow σ' {row[row.length - 1]'(by omega)} with
            | nil => rw [h] at hlen; simp at hlen
            | cons a t =>
              rw [h] at hlen hmem
              cases t with
              | nil => simp only [List.mem_singleton] at hmem; rw [hmem]
              | cons _ _ => simp at hlen
          rw [hrow', dropUnique_single]
          simp only [List.length_singleton, Fin.sum_univ_one]
          simp
        -- Now telescope!
        have htele :
            (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take c.1)
              (tableRedRaw (rem \ (row.take c.1).toFinset) [σ']))) +
            (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (dropUnique (row[c.1]'c.2) (tableRedRaw (rem \ (row.take c.1).toFinset) [σ'])))) =
            surjProjRem rem (tableRedRaw rem [σ']) + surjProjRem rem (tableRedRaw rem [σ]) := by
          let k := row.length - 1
          have hk : k + 1 = row.length := Nat.sub_add_cancel hrow_len
          let A : Fin (k + 1) → SurjChain := fun c =>
            surjProjRem rem (prependRaw (row.take c.1)
              (tableRedRaw (rem \ (row.take c.1).toFinset) [σ']))
          let C : Fin (k + 1) → SurjChain := fun c =>
            surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (dropUnique (row[c.1]'(by omega)) (tableRedRaw (rem \ (row.take c.1).toFinset) [σ'])))
          have hsumA : (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take c.1)
              (tableRedRaw (rem \ (row.take c.1).toFinset) [σ']))) = ∑ c : Fin (k + 1), A c :=
            Finset.sum_nbij (fun c => ⟨c.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          have hsumC : (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (dropUnique (row[c.1]'c.2) (tableRedRaw (rem \ (row.take c.1).toFinset) [σ'])))) =
              ∑ c : Fin (k + 1), C c :=
            Finset.sum_nbij (fun c => ⟨c.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [hsumA, hsumC, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hmatch : ∀ j : Fin k, A j.succ = C j.castSucc := by
            intro j
            have hjlt : j.1 < k := j.2
            dsimp [A, C]
            rw [hdrop_lt ⟨j.1, by omega⟩ (show j.1 + 1 < row.length by omega)]
          have hcancel : (A 0 + ∑ j : Fin k, A j.succ) + ((∑ j : Fin k, C j.castSucc) + C (Fin.last k)) =
              A 0 + C (Fin.last k) := by
            have hS : (∑ j : Fin k, A j.succ) = ∑ j : Fin k, C j.castSucc :=
              Finset.sum_congr rfl fun j _ => hmatch j
            rw [hS]
            calc (A 0 + ∑ j : Fin k, C j.castSucc) + ((∑ j : Fin k, C j.castSucc) + C (Fin.last k))
                = (A 0 + C (Fin.last k)) + ((∑ j : Fin k, C j.castSucc) + ∑ j : Fin k, C j.castSucc) := by abel
              _ = A 0 + C (Fin.last k) := by rw [zmod2_add_self, add_zero]
          rw [hcancel]
          congr 1
          · dsimp [A]; simp [prependRaw_nil]
          · dsimp [C]
            rw [hlast_drop, prependRaw_single, List.append_nil]
            have htake_all : row.take (k + 1) = row := by rw [hk]; exact List.take_length row
            rw [htake_all]; rfl
        rw [htele]
        change (surjProjRem rem) (tableRedRaw rem [σ']) + (surjProjRem rem) (tableRedRaw rem [σ]) =
          ∑ i : Fin 2, (surjProjRem rem) (tableRedRaw rem ([σ, σ'].eraseIdx i.1))
        rw [Fin.sum_univ_two]
        rfl
      | cons σ'' rest'' =>
        -- Length ≥ 3: use IH on middle sum, and telescoping sum of A(c) + C(c) gives A(0) = TR(d_0 rows)!
        have hmid_eq : (∑ c : Fin row.length,
            surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (surjDiffRem (rem \ (row.take c.1).toFinset)
                (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest''))))) =
            ∑ i : Fin (rest''.length + 2),
              surjProjRem rem (tableRedRaw rem ((σ :: σ' :: σ'' :: rest'').eraseIdx (i.1 + 1))) := by
          have hih : ∀ c : Fin row.length,
              surjDiffRem (rem \ (row.take c.1).toFinset)
                (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest'')) =
              ∑ i : Fin (σ' :: σ'' :: rest'').length,
                surjProjRem (rem \ (row.take c.1).toFinset)
                  (tableRedRaw (rem \ (row.take c.1).toFinset) ((σ' :: σ'' :: rest'').eraseIdx i.1)) :=
            fun c => ih _ (hrem_ne c) (by simp only [List.length_cons]; omega)
          simp_rw [hih, map_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hTne : (σ' :: σ'' :: rest'').eraseIdx i.1 ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_eraseIdx_of_lt i.2] at this; simp at this
          have hproj_comm : ∀ c : Fin row.length,
              surjProjRem rem (prependRaw (row.take (c.1 + 1))
                (surjProjRem (rem \ (row.take c.1).toFinset)
                  (tableRedRaw (rem \ (row.take c.1).toFinset) ((σ' :: σ'' :: rest'').eraseIdx i.1)))) =
              surjProjRem rem (prependRaw (row.take (c.1 + 1))
                (tableRedRaw (rem \ (row.take c.1).toFinset) ((σ' :: σ'' :: rest'').eraseIdx i.1))) :=
            fun c => surjProjRem_prependRaw_surjProjRem rem (rem \ (row.take c.1).toFinset)
              (row.take (c.1 + 1))
              (tableRedRaw (rem \ (row.take c.1).toFinset) ((σ' :: σ'' :: rest'').eraseIdx i.1))
              (tableRedRaw_support_mem (rem \ (row.take c.1).toFinset)
                ((σ' :: σ'' :: rest'').eraseIdx i.1) hTne)
          have hsum_eq : (∑ c : Fin row.length,
              surjProjRem rem (prependRaw (row.take (c.1 + 1))
                (surjProjRem (rem \ (row.take c.1).toFinset)
                  (tableRedRaw (rem \ (row.take c.1).toFinset) ((σ' :: σ'' :: rest'').eraseIdx i.1))))) =
              surjProjRem rem (∑ c : Fin row.length,
                prependRaw (row.take (c.1 + 1))
                  (tableRedRaw (rem \ (row.take c.1).toFinset) ((σ' :: σ'' :: rest'').eraseIdx i.1))) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun c _ => hproj_comm c
          rw [hsum_eq]
          apply congrArg (surjProjRem rem)
          cases heq : (σ' :: σ'' :: rest'').eraseIdx i.1 with
          | nil => exact absurd heq hTne
          | cons τ restτ =>
            simp only [List.eraseIdx_cons_succ, heq, tableRedRaw]
            rfl
        -- Telescoping sum of A(c) + C(c) gives A(0) = TR(d_0 rows), since C(last) = 0!
        have hlast_zero : dropUnique (row[row.length - 1]'(by omega))
            (tableRedRaw (rem \ (row.take (row.length - 1)).toFinset) (σ' :: σ'' :: rest'')) = 0 := by
          have hsing : rem \ (row.take (row.length - 1)).toFinset = {row[row.length - 1]'(by omega)} := by
            rw [hrem_step ⟨row.length - 1, by omega⟩]
            have htake_all : row.take (row.length - 1 + 1) = row := by
              rw [Nat.sub_add_cancel hrow_len]; exact List.take_length row
            rw [htake_all]
            have hempty : rem \ row.toFinset = ∅ := by
              ext x; simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.not_mem_empty, iff_false, not_and, not_not]
              intro hx; exact (mem_permRow σ rem x).mpr hx
            rw [hempty]; rfl
          rw [hsing]
          exact dropUnique_tableRedRaw_singleton_ge2 _ _ (by simp only [List.length_cons]; omega)
        have htele :
            (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take c.1)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest'')))) +
            (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (dropUnique (row[c.1]'c.2) (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest''))))) =
            surjProjRem rem (tableRedRaw rem (σ' :: σ'' :: rest'')) := by
          let k := row.length - 1
          have hk : k + 1 = row.length := Nat.sub_add_cancel hrow_len
          let A : Fin (k + 1) → SurjChain := fun c =>
            surjProjRem rem (prependRaw (row.take c.1)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest'')))
          let C : Fin (k + 1) → SurjChain := fun c =>
            surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (dropUnique (row[c.1]'(by omega)) (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest''))))
          have hsumA : (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take c.1)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest'')))) = ∑ c : Fin (k + 1), A c :=
            Finset.sum_nbij (fun c => ⟨c.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          have hsumC : (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
              (dropUnique (row[c.1]'c.2) (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest''))))) =
              ∑ c : Fin (k + 1), C c :=
            Finset.sum_nbij (fun c => ⟨c.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [hsumA, hsumC, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hmatch : ∀ j : Fin k, A j.succ = C j.castSucc := fun j => by
            have hjlt : j.1 < k := j.2
            dsimp [A, C]; rw [hdrop_lt ⟨j.1, by omega⟩ (show j.1 + 1 < row.length by omega)]
          have hClast : C (Fin.last k) = 0 := by
            dsimp [C]; rw [hlast_zero, LinearMap.map_zero, LinearMap.map_zero]
          have hS : (∑ j : Fin k, A j.succ) = ∑ j : Fin k, C j.castSucc :=
            Finset.sum_congr rfl fun j _ => hmatch j
          rw [hS, hClast, add_zero]
          calc (A 0 + ∑ j : Fin k, C j.castSucc) + ∑ j : Fin k, C j.castSucc
              = A 0 + ((∑ j : Fin k, C j.castSucc) + ∑ j : Fin k, C j.castSucc) := by abel
            _ = A 0 := by rw [zmod2_add_self, add_zero]
            _ = surjProjRem rem (tableRedRaw rem (σ' :: σ'' :: rest'')) := by
              dsimp [A]; simp [prependRaw_nil]
        calc _ = ((∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take c.1)
                    (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest'')))) +
                  (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
                    (dropUnique (row[c.1]'c.2) (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest'')))))) +
                  (∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
                    (surjDiffRem (rem \ (row.take c.1).toFinset)
                      (tableRedRaw (rem \ (row.take c.1).toFinset) (σ' :: σ'' :: rest''))))) := by abel
          _ = surjProjRem rem (tableRedRaw rem (σ' :: σ'' :: rest'')) +
              ∑ i : Fin (rest''.length + 2),
                surjProjRem rem (tableRedRaw rem ((σ :: σ' :: σ'' :: rest'').eraseIdx (i.1 + 1))) := by
            rw [htele, hmid_eq]
          _ = ∑ i : Fin (σ :: σ' :: σ'' :: rest'').length,
                surjProjRem rem (tableRedRaw rem ((σ :: σ' :: σ'' :: rest'').eraseIdx i.1)) := by
            symm
            change ∑ i : Fin (rest''.length + 3),
                surjProjRem rem (tableRedRaw rem ((σ :: σ' :: σ'' :: rest'').eraseIdx i.1)) = _
            rw [Fin.sum_univ_succ]
            rfl

/-- Degenerate bar tuples (having two adjacent equal permutations) map to `0` under `surjProj ∘ tableRedRaw`. -/
lemma surjProjRem_tableRedRaw_of_adj_eq (rem : Finset (Fin 4)) (rows : List (Equiv.Perm (Fin 4)))
    (k : ℕ) (hk : k + 1 < rows.length) (heq : rows[k]'(by omega) = rows[k + 1]'hk) :
    surjProjRem rem (tableRedRaw rem rows) = 0 := by
  induction rows generalizing rem k with
  | nil => simp at hk
  | cons σ rest ih =>
    cases rest with
    | nil => simp at hk
    | cons σ' rest' =>
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        subst heq
        simp only [tableRedRaw, map_sum]
        apply Finset.sum_eq_zero
        intro c _
        -- Every word in tableRedRaw rem_c (σ :: rest') starts with row[c] = (permRow σ rem_c)[0]!
        let row := permRow σ rem
        let rem_c := rem \ (row.take c.1).toFinset
        have hrow_c : (permRow σ rem_c)[0]'(by
            rw [permRow_length]
            refine Finset.Nonempty.card_pos ⟨row[c.1]'c.2, Finset.mem_sdiff.mpr
              ⟨(mem_permRow σ rem _).mp (List.getElem_mem c.2), ?_⟩⟩
            rw [List.mem_toFinset]
            intro hmem
            obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hmem
            have hjlt : j < c.1 := by rw [List.length_take] at hj_lt; omega
            have hrow_eq : row.length = (permRow σ rem).length := rfl
            have hget : row[j]'(by omega) = row[c.1]'c.2 := by simpa [List.getElem_take] using hj
            have := nodup_getElem_inj (permRow_nodup σ rem) (by omega) c.2 hget
            omega) = row[c.1]'c.2 := by
          -- permRow σ rem_c = row.drop c.1!
          have hdrop : permRow σ rem_c = row.drop c.1 := by
            dsimp [row, rem_c]
            have hfilt : permRow σ (rem \ ((permRow σ rem).take c.1).toFinset) =
                (permRow σ rem).filter (fun x => decide (x ∉ (permRow σ rem).take c.1)) := by
              unfold permRow
              rw [List.filter_filter]
              apply List.filter_congr
              intro x _
              simp [Finset.mem_sdiff, List.mem_toFinset, Bool.and_comm]
            rw [hfilt]
            have hgen : ∀ (l : List (Fin 4)) (n : ℕ), l.Nodup →
                l.filter (fun x => decide (x ∉ l.take n)) = l.drop n := by
              intro l
              induction l with
              | nil => intro n _; simp
              | cons a t iht =>
                intro n hnd
                rw [List.nodup_cons] at hnd
                cases n with
                | zero => simp
                | succ n' =>
                  simp only [List.take_succ_cons, List.filter_cons, List.mem_cons, true_or,
                    not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons]
                  have heq_f : t.filter (fun x => decide (¬ (x = a ∨ x ∈ t.take n'))) =
                      t.filter (fun x => decide (x ∉ t.take n')) := by
                    apply List.filter_congr
                    intro x hx
                    have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
                    simp [hxa]
                  rw [heq_f, iht n' hnd.2]
            exact hgen _ c.1 (permRow_nodup σ rem)
          simp only [hdrop, List.getElem_drop, Nat.add_zero]
        have hstart : ∀ u ∈ (tableRedRaw rem_c (σ :: rest')).support,
            ∃ u', u = row[c.1]'c.2 :: u' := by
          intro u hu
          cases rest' with
          | nil =>
            simp only [tableRedRaw, Finsupp.support_single_ne_zero _ (by decide : (1 : ZMod 2) ≠ 0),
              Finset.mem_singleton] at hu
            subst hu
            cases h : permRow σ rem_c with
            | nil =>
              have hlen0 := congrArg List.length h
              rw [permRow_length, List.length_nil] at hlen0
              have hne : rem_c.Nonempty := by
                refine ⟨row[c.1]'c.2, Finset.mem_sdiff.mpr ⟨(mem_permRow σ rem _).mp (List.getElem_mem c.2), ?_⟩⟩
                rw [List.mem_toFinset]
                intro hmem; obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hmem
                have hjlt : j < c.1 := by rw [List.length_take] at hj_lt; omega
                have hrow_eq : row.length = (permRow σ rem).length := rfl
                have hget : row[j]'(by omega) = row[c.1]'c.2 := by simpa [List.getElem_take] using hj
                have := nodup_getElem_inj (permRow_nodup σ rem) (by omega) c.2 hget; omega
              have := Finset.Nonempty.card_pos hne; omega
            | cons a t =>
              have ha : a = row[c.1]'c.2 := by simpa [h] using hrow_c
              exact ⟨t, by rw [ha]⟩
          | cons σ'' rest'' =>
            simp only [tableRedRaw] at hu
            rcases mem_support_finset_sum Finset.univ _ hu with ⟨c', _, hc'⟩
            rcases prependRaw_support_mem _ _ _ hc' with ⟨v, _, rfl⟩
            have hpref_cons : ∃ p', (permRow σ rem_c).take (c'.1 + 1) = row[c.1]'c.2 :: p' := by
              have hc'len := c'.2
              generalize c'.1 = cc at hc'len ⊢
              cases h : permRow σ rem_c with
              | nil => rw [h] at hc'len; simp at hc'len
              | cons a t =>
                have ha : a = row[c.1]'c.2 := by simpa [h] using hrow_c
                exact ⟨t.take cc, by simp [ha]⟩
            rcases hpref_cons with ⟨p', hp'⟩
            exact ⟨p' ++ v, by rw [hp', List.cons_append]⟩
        -- Now every word in prependRaw (row.take (c+1)) T has row[c] followed by row[c] -> surjProjRem = 0!
        have hzero_gen : ∀ (T0 : SurjChain),
            (∀ u ∈ T0.support, ∃ u', u = row[c.1]'c.2 :: u') →
            surjProjRem rem (prependRaw (row.take (c.1 + 1)) T0) = 0 := by
          intro T0 hT0
          have hrow_eq : row.length = (permRow σ rem).length := rfl
          have hT0sum : T0 = ∑ u ∈ T0.support, Finsupp.single u (T0 u) := (Finsupp.sum_single T0).symm
          rw [hT0sum, map_sum, map_sum]
          apply Finset.sum_eq_zero
          intro u hu
          have hsc : Finsupp.single u (T0 u) = T0 u • Finsupp.single u (1 : ZMod 2) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hsc, LinearMap.map_smul, LinearMap.map_smul, prependRaw_single, surjProjRem_single, if_neg]
          · simp
          · rintro ⟨_, hadj⟩
            rcases hT0 u hu with ⟨u', rfl⟩
            have hlen : c.1 + 1 < (row.take (c.1 + 1) ++ row[c.1]'c.2 :: u').length := by
              rw [List.length_append, List.length_take]; simp; omega
            have hne := hadj c.1 hlen
            have h1 : (row.take (c.1 + 1) ++ row[c.1]'c.2 :: u')[c.1]'(by omega) = row[c.1]'c.2 := by
              rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
            have h2 : (row.take (c.1 + 1) ++ row[c.1]'c.2 :: u')[c.1 + 1]'hlen = row[c.1]'c.2 := by
              rw [List.getElem_append_right (by rw [List.length_take]; omega)]
              have hsub : c.1 + 1 - (row.take (c.1 + 1)).length = 0 := by rw [List.length_take]; omega
              simp only [hsub, List.getElem_cons_zero]
            exact hne (h1.trans h2.symm)
        exact hzero_gen _ hstart
      | succ k' =>
        simp only [List.getElem_cons_succ] at heq
        simp only [tableRedRaw, map_sum]
        apply Finset.sum_eq_zero
        intro c _
        have hih := ih (rem \ ((permRow σ rem).take c.1).toFinset) k' (by simpa using hk) heq
        have hstep := (surjProjRem_prependRaw_surjProjRem rem (rem \ ((permRow σ rem).take c.1).toFinset)
          ((permRow σ rem).take (c.1 + 1))
          (tableRedRaw (rem \ ((permRow σ rem).take c.1).toFinset) (σ' :: rest'))
          (tableRedRaw_support_mem (rem \ ((permRow σ rem).take c.1).toFinset) (σ' :: rest')
            (List.cons_ne_nil _ _))).symm
        exact hstep.trans (by rw [hih, LinearMap.map_zero, LinearMap.map_zero])

/-- **Chain map theorem**: `surjDiff (tableRed (d + 1) x) = tableRed d (normBarDiff 4 d x)`. -/
theorem tableRed_diff (d : ℕ) (x : NormBarE 4 (d + 1)) :
    surjDiff (tableRed (d + 1) x) = tableRed d (normBarDiff 4 d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle t k =>
    have hsc : Finsupp.single t k = k • Finsupp.single t (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rw [tableRed_single, surjDiff, surjProj, surjDiffRem_surjProjRem]
    rw [surjDiffRem_tableRedRaw Finset.univ Finset.univ_nonempty (barTupleToList t.1)
      (by rw [barTupleToList_length]; omega)]
    rw [normBarDiff_single, map_sum]
    have hi_lt : ∀ i : Fin (barTupleToList t.1).length, i.1 < d + 2 := fun i => by
      have := i.2; have hl := barTupleToList_length t.1; omega
    refine Finset.sum_nbij (fun i : Fin (barTupleToList t.1).length =>
        (⟨i.1, hi_lt i⟩ : Fin (d + 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
      (fun j _ => ⟨⟨j.1, by rw [barTupleToList_length]; exact j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => ?_)
    dsimp only
    let j : Fin (d + 2) := ⟨i.1, hi_lt i⟩
    have her : (barTupleToList t.1).eraseIdx i.1 = barTupleToList (t.1 ∘ j.succAbove) := by
      apply List.ext_getElem
      · rw [List.length_eraseIdx_of_lt i.2, barTupleToList_length, barTupleToList_length]; omega
      · intro m h1 h2
        by_cases hmi : m < i.1
        · rw [getElem_eraseIdx_lt hmi]
          simp only [barTupleToList, List.getElem_ofFn, Function.comp_apply]
          apply congrArg t.1; apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨m, by rw [barTupleToList_length] at h2; exact h2⟩ : Fin (d + 1)).castSucc < j from hmi)]
          rfl
        · rw [getElem_eraseIdx_ge (by omega) i.2]
          simp only [barTupleToList, List.getElem_ofFn, Function.comp_apply]
          apply congrArg t.1; apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ (⟨m, by rw [barTupleToList_length] at h2; exact h2⟩ : Fin (d + 1)).castSucc from by
            show i.1 ≤ m; omega)]
          rfl
    rw [her]
    by_cases hnd : IsNonDegen (t.1 ∘ j.succAbove)
    · rw [dif_pos hnd, tableRed_single]; rfl
    · rw [dif_neg hnd, LinearMap.map_zero]
      unfold IsNonDegen at hnd
      push_neg at hnd
      rcases hnd with ⟨m, hm⟩
      exact surjProjRem_tableRedRaw_of_adj_eq Finset.univ (barTupleToList (t.1 ∘ j.succAbove))
        m.1 (by rw [barTupleToList_length]; omega)
        (by simp only [barTupleToList, List.getElem_ofFn]; exact hm)

end HopfInvariantOne.Impl.SteenrodSquares.Adem
