import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZCycle

/-!
# Eilenberg–Zilber Leibniz Rule and Cohomological Cross-Product Pairing

Proves that `ezShuffle p q` sends singular cycles to singular cycles via the mod 2
Eilenberg–Zilber boundary partition, and deduces `evalCohom_crossProd_ezShuffle`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZPairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZBoundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZCycle

private lemma card_other_of_colorWord {n m k : ℕ} (c c' : Bool) (hne : c ≠ c')
    (h : m + k = n) (w : ColorWord n m c) :
    (Finset.univ.filter (fun i : Fin n => w.1 i = c')).card = k := by
  have hsum := shufCount_false_add_true w.1 (Fin.last n)
  have hf : shufCount w.1 false (Fin.last n) =
      (Finset.univ.filter (fun i : Fin n => w.1 i = false)).card := by
    unfold shufCount; congr 1; ext i; simp [i.2]
  have ht : shufCount w.1 true (Fin.last n) =
      (Finset.univ.filter (fun i : Fin n => w.1 i = true)).card := by
    unfold shufCount; congr 1; ext i; simp [i.2]
  rw [hf, ht, Fin.val_last] at hsum
  cases c <;> cases c'
  · exact absurd rfl hne
  · rw [w.2] at hsum; omega
  · rw [w.2] at hsum; omega
  · exact absurd rfl hne

def shufHomX_word {n p : ℕ} (w : ColorWord n p false) :
    SimplexCategory.mk n ⟶ SimplexCategory.mk p :=
  SimplexCategory.mkHom
    ⟨fun t => ⟨shufCount w.1 false t,
        Nat.lt_succ_of_le (le_trans (shufCount_le_card w.1 false t) (le_of_eq w.2))⟩,
     fun _ _ h => shufCount_mono w.1 false h⟩

def shufHomY_word {n p q : ℕ} (h : p + q = n) (w : ColorWord n p false) :
    SimplexCategory.mk n ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom
    ⟨fun t => ⟨shufCount w.1 true t,
        Nat.lt_succ_of_le (le_trans (shufCount_le_card w.1 true t)
          (le_of_eq (card_other_of_colorWord false true Bool.false_ne_true h w)))⟩,
     fun _ _ hle => shufCount_mono w.1 true hle⟩

noncomputable def shufSimplex_word {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : p + q = n) (w : ColorWord n p false)
    (σ : SingSimplex X p) (τ : SingSimplex Y q) : SingSimplex (X × Y) n :=
  (σ.comp (SimplexCategory.toTop.map (shufHomX_word w))).prodMk
    (τ.comp (SimplexCategory.toTop.map (shufHomY_word h w)))

noncomputable def ezColorWord {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n p q : ℕ) (h : p + q = n) :
    SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) n :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun r => r • Finsupp.lsum (ZMod 2) fun τ =>
        LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
          (∑ w : ColorWord n p false, Finsupp.single (shufSimplex_word h w σ τ) (1 : ZMod 2))
      map_add' := fun r₁ r₂ => by simp [add_smul]
      map_smul' := fun s r => by simp [mul_smul] }

private lemma ezColorWord_single_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n p q : ℕ) (h : p + q = n) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    ezColorWord n p q h (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ w : ColorWord n p false, Finsupp.single (shufSimplex_word h w σ τ) (1 : ZMod 2) := by
  simp [ezColorWord]

private lemma toTop_comp_apply {a b c : ℕ} (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (t : StdSimplex a) :
    (SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t) =
      (SimplexCategory.toTop.map (f ≫ g)) t := by
  rw [SimplexCategory.toTop.map_comp]; rfl

private lemma shufSimplex_word_comp_faceMap_swap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : p + q = n + 1) (w : ColorWord (n + 1) p false) (i : Fin (n + 2))
    (h0 : 0 < i.1) (hL : i.1 < n + 1) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    let w' : ColorWord (n + 1) p false :=
      ⟨swapWord w.1 i h0 hL, (swapWord_card_false w.1 i h0 hL).trans w.2⟩
    (shufSimplex_word h w' σ τ).comp (faceMap i) = (shufSimplex_word h w σ τ).comp (faceMap i) := by
  intro w'
  have hX : SimplexCategory.δ i ≫ shufHomX_word w' = SimplexCategory.δ i ≫ shufHomX_word w := by
    ext t; exact shufCount_swapWord_succAbove w.1 false i h0 hL t
  have hY : SimplexCategory.δ i ≫ shufHomY_word h w' = SimplexCategory.δ i ≫ shufHomY_word h w := by
    ext t; exact shufCount_swapWord_succAbove w.1 true i h0 hL t
  ext t
  · change σ ((SimplexCategory.toTop.map (shufHomX_word w')) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t)) =
      σ ((SimplexCategory.toTop.map (shufHomX_word w)) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t))
    rw [toTop_comp_apply, toTop_comp_apply, hX]
  · change τ ((SimplexCategory.toTop.map (shufHomY_word h w')) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t)) =
      τ ((SimplexCategory.toTop.map (shufHomY_word h w)) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t))
    rw [toTop_comp_apply, toTop_comp_apply, hY]

private lemma shufSimplex_word_comp_faceMap_pureFalse {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : (p + 1) + q = n + 1) (w : ColorWord (n + 1) (p + 1) false)
    (i : Fin (n + 2)) (hp : isPureColor (Nat.succ_pos n) false w.1 i)
    (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y q) :
    let y := pureColorFwd false w i hp
    (shufSimplex_word h w σ τ).comp (faceMap i) =
      shufSimplex_word (by omega) y.1 (σ.comp (faceMap y.2)) τ := by
  intro y
  have hX : SimplexCategory.δ i ≫ shufHomX_word w = shufHomX_word y.1 ≫ SimplexCategory.δ y.2 := by
    ext t
    have hsame := shufCount_delStep_same w.1 false i (pureDelIdx i)
      (pureDelIdx_color w.1 i hp) rfl hp t
    change shufCount w.1 false (i.succAbove t) =
      (y.2.succAbove ⟨shufCount (delStep w.1 (pureDelIdx i)) false t, _⟩).1
    rw [hsame]
    simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc, Fin.val_succ, y, pureColorFwd]
    split_ifs <;> rfl
  have hY : SimplexCategory.δ i ≫ shufHomY_word h w = shufHomY_word (by omega) y.1 := by
    ext t
    exact shufCount_delStep_other w.1 false true Bool.false_ne_true i (pureDelIdx i)
      (pureDelIdx_color w.1 i hp) rfl t
  ext t
  · change σ ((SimplexCategory.toTop.map (shufHomX_word w)) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t)) =
      σ ((SimplexCategory.toTop.map (SimplexCategory.δ y.2)) ((SimplexCategory.toTop.map (shufHomX_word y.1)) t))
    rw [toTop_comp_apply, toTop_comp_apply, hX]
  · change τ ((SimplexCategory.toTop.map (shufHomY_word h w)) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t)) =
      τ ((SimplexCategory.toTop.map (shufHomY_word (by omega) y.1)) t)
    rw [toTop_comp_apply, hY]

private lemma shufSimplex_word_comp_faceMap_pureTrue {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : p + (q + 1) = n + 1) (w : ColorWord (n + 1) p false)
    (i : Fin (n + 2)) (hp : isPureColor (Nat.succ_pos n) true w.1 i)
    (σ : SingSimplex X p) (τ : SingSimplex Y (q + 1)) :
    let wt : ColorWord (n + 1) (q + 1) true :=
      ⟨w.1, card_other_of_colorWord false true Bool.false_ne_true h w⟩
    let y := pureColorFwd true wt i hp
    let wf : ColorWord n p false :=
      ⟨y.1.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) y.1⟩
    (shufSimplex_word h w σ τ).comp (faceMap i) =
      shufSimplex_word (by omega) wf σ (τ.comp (faceMap y.2)) := by
  intro wt y wf
  have hX : SimplexCategory.δ i ≫ shufHomX_word w = shufHomX_word wf := by
    ext t
    exact shufCount_delStep_other w.1 true false Bool.false_ne_true.symm i (pureDelIdx i)
      (pureDelIdx_color w.1 i hp) rfl t
  have hY : SimplexCategory.δ i ≫ shufHomY_word h w =
      shufHomY_word (by omega) wf ≫ SimplexCategory.δ y.2 := by
    ext t
    have hsame := shufCount_delStep_same w.1 true i (pureDelIdx i)
      (pureDelIdx_color w.1 i hp) rfl hp t
    change shufCount w.1 true (i.succAbove t) =
      (y.2.succAbove ⟨shufCount (delStep w.1 (pureDelIdx i)) true t, _⟩).1
    rw [hsame]
    simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc, Fin.val_succ, y, pureColorFwd]
    split_ifs <;> rfl
  ext t
  · change σ ((SimplexCategory.toTop.map (shufHomX_word w)) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t)) =
      σ ((SimplexCategory.toTop.map (shufHomX_word wf)) t)
    rw [toTop_comp_apply, hX]
  · change τ ((SimplexCategory.toTop.map (shufHomY_word h w)) ((SimplexCategory.toTop.map (SimplexCategory.δ i)) t)) =
      τ ((SimplexCategory.toTop.map (SimplexCategory.δ y.2)) ((SimplexCategory.toTop.map (shufHomY_word (by omega) wf)) t))
    rw [toTop_comp_apply, toTop_comp_apply, hY]

private lemma sum_partition_faces {n p : ℕ} {M : Type} [AddCommMonoid M]
    (F : ColorWord (n + 1) p false × Fin (n + 2) → M) :
    ∑ x : ColorWord (n + 1) p false × Fin (n + 2), F x =
      (∑ x ∈ Finset.univ.filter (fun x => isCorner x.1.1 x.2), F x) +
      (∑ x ∈ Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) false x.1.1 x.2), F x) +
      (∑ x ∈ Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) true x.1.1 x.2), F x) := by
  have h12 : Disjoint
      (Finset.univ.filter (fun x : ColorWord (n + 1) p false × Fin (n + 2) => isCorner x.1.1 x.2))
      (Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) false x.1.1 x.2)) := by
    rw [Finset.disjoint_filter]
    rintro ⟨w, i⟩ _ ⟨h0, hL, hne⟩ (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, h1, h2⟩)
    · omega
    · omega
    · exact hne (h1.trans h2.symm)
  have h123 : Disjoint
      (Finset.univ.filter (fun x : ColorWord (n + 1) p false × Fin (n + 2) => isCorner x.1.1 x.2) ∪
       Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) false x.1.1 x.2))
      (Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) true x.1.1 x.2)) := by
    rw [Finset.disjoint_left]
    rintro ⟨w, i⟩ hmem ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ht
    rcases hmem with ⟨h0, hL, hne⟩ | hf
    · rcases ht with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, h1, h2⟩
      · omega
      · omega
      · exact hne (h1.trans h2.symm)
    · rcases hf with ⟨hi, hf0⟩ | ⟨hi, hfL⟩ | ⟨h0, hL, hf1, _⟩ <;>
        rcases ht with ⟨hi', ht0⟩ | ⟨hi', htL⟩ | ⟨h0', hL', ht1, _⟩ <;>
        first | exact Bool.false_ne_true (hf0.symm.trans ht0) | exact Bool.false_ne_true (hfL.symm.trans htL)
              | exact Bool.false_ne_true (hf1.symm.trans ht1) | omega
  have hunion :
      (Finset.univ.filter (fun x : ColorWord (n + 1) p false × Fin (n + 2) => isCorner x.1.1 x.2) ∪
       Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) false x.1.1 x.2)) ∪
       Finset.univ.filter (fun x => isPureColor (Nat.succ_pos n) true x.1.1 x.2) = Finset.univ := by
    ext ⟨w, i⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : i.1 = 0
    · cases hc : w.1 ⟨0, Nat.succ_pos n⟩
      · left; right; exact Or.inl ⟨h0, hc⟩
      · right; exact Or.inl ⟨h0, hc⟩
    · by_cases hL : i.1 = n + 1
      · cases hc : w.1 ⟨n, Nat.lt_succ_self n⟩
        · left; right; exact Or.inr (Or.inl ⟨hL, hc⟩)
        · right; exact Or.inr (Or.inl ⟨hL, hc⟩)
      · have hpos : 0 < i.1 := by omega
        have hlt : i.1 < n + 1 := by omega
        cases h1 : w.1 ⟨i.1 - 1, by omega⟩ <;> cases h2 : w.1 ⟨i.1, hlt⟩
        · left; right; exact Or.inr (Or.inr ⟨hpos, hlt, h1, h2⟩)
        · left; left; exact ⟨hpos, hlt, by rw [h1, h2]; exact Bool.false_ne_true⟩
        · left; left; exact ⟨hpos, hlt, by rw [h1, h2]; exact Bool.false_ne_true.symm⟩
        · right; exact Or.inr (Or.inr ⟨hpos, hlt, h1, h2⟩)
  rw [← Finset.sum_union h12, ← Finset.sum_union h123, hunion]

private lemma sum_corners_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : p + q = n + 1) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    ∑ x ∈ Finset.univ.filter (fun x : ColorWord (n + 1) p false × Fin (n + 2) =>
        isCorner x.1.1 x.2),
      Finsupp.single ((shufSimplex_word h x.1 σ τ).comp (faceMap x.2)) (1 : ZMod 2) = 0 := by
  refine Finset.sum_involution
    (fun x hx =>
      let hc := (Finset.mem_filter.mp hx).2
      (⟨swapWord x.1.1 x.2 hc.1 hc.2.1, (swapWord_card_false x.1.1 x.2 hc.1 hc.2.1).trans x.1.2⟩,
       x.2))
    ?_ ?_ ?_ ?_
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    rw [shufSimplex_word_comp_faceMap_swap h x.1 x.2 hc.1 hc.2.1 σ τ]
    exact singChain_add_self _
  · intro x hx _ heq
    have hc := (Finset.mem_filter.mp hx).2
    have hat := congrFun (congrArg (fun z => z.1.1) heq) ⟨x.2.1 - 1, by omega⟩
    simp only [swapWord, swapIdx, ↓reduceIte] at hat
    exact hc.2.2 hat.symm
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hc.1, hc.2.1, ?_⟩
    have hne : ¬ (x.2.1 = x.2.1 - 1) := by have := hc.1; omega
    simp only [swapWord, swapIdx, ↓reduceIte, hne]
    exact hc.2.2.symm
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    exact Prod.ext (Subtype.ext (swapWord_invol x.1.1 x.2 hc.1 hc.2.1)) rfl

private lemma sum_pureFalse_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : (p + 1) + q = n + 1) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y q) :
    ∑ x ∈ Finset.univ.filter (fun x : ColorWord (n + 1) (p + 1) false × Fin (n + 2) =>
        isPureColor (Nat.succ_pos n) false x.1.1 x.2),
      Finsupp.single ((shufSimplex_word h x.1 σ τ).comp (faceMap x.2)) (1 : ZMod 2) =
    ezColorWord n p q (by omega) (singBoundary X p (Finsupp.single σ 1)) (Finsupp.single τ 1) := by
  simp only [singBoundary_single, map_sum, LinearMap.sum_apply, ezColorWord_single_single]
  rw [pureColor_sum_bij false
    (fun w i => Finsupp.single ((shufSimplex_word h w σ τ).comp (faceMap i)) (1 : ZMod 2))
    (fun w' k => Finsupp.single (shufSimplex_word (by omega) w' (σ.comp (faceMap k)) τ) (1 : ZMod 2))
    (fun w i hp => by dsimp only; rw [shufSimplex_word_comp_faceMap_pureFalse])]
  rw [Fintype.sum_prod_type_right]

private lemma sum_pureTrue_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : p + (q + 1) = n + 1) (σ : SingSimplex X p) (τ : SingSimplex Y (q + 1)) :
    ∑ x ∈ Finset.univ.filter (fun x : ColorWord (n + 1) p false × Fin (n + 2) =>
        isPureColor (Nat.succ_pos n) true x.1.1 x.2),
      Finsupp.single ((shufSimplex_word h x.1 σ τ).comp (faceMap x.2)) (1 : ZMod 2) =
    ezColorWord n p q (by omega) (Finsupp.single σ 1) (singBoundary Y q (Finsupp.single τ 1)) := by
  simp only [singBoundary_single, map_sum, ezColorWord_single_single]
  trans (∑ x ∈ Finset.univ.filter (fun x : ColorWord (n + 1) (q + 1) true × Fin (n + 2) =>
      isPureColor (Nat.succ_pos n) true x.1.1 x.2),
      Finsupp.single ((shufSimplex_word h
        ⟨x.1.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) x.1⟩ σ τ).comp
        (faceMap x.2)) (1 : ZMod 2))
  · refine Finset.sum_bij
      (fun x _ => (⟨x.1.1, card_other_of_colorWord false true Bool.false_ne_true h x.1⟩, x.2))
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
      (fun x₁ _ x₂ _ heq => Prod.ext
        (Subtype.ext (by simpa using congrArg (fun z => z.1.1) heq))
        (by simpa using congrArg Prod.snd heq))
      (fun y hy => ⟨(⟨y.1.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) y.1⟩, y.2),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy, rfl⟩)
      (fun _ _ => rfl)
  · rw [pureColor_sum_bij true
      (fun w i => Finsupp.single ((shufSimplex_word h
        ⟨w.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) w⟩ σ τ).comp
        (faceMap i)) (1 : ZMod 2))
      (fun w' k => Finsupp.single (shufSimplex_word (by omega)
        ⟨w'.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) w'⟩
        σ (τ.comp (faceMap k))) (1 : ZMod 2))
      (fun w i hp => by
        dsimp only
        rw [shufSimplex_word_comp_faceMap_pureTrue h
          ⟨w.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) w⟩ i hp σ τ])]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_bij
      (fun w' _ => ⟨w'.1, card_other_of_colorWord true false Bool.false_ne_true.symm (by omega) w'⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Subtype.ext (by simpa using congrArg Subtype.val heq))
      (fun w _ => ⟨⟨w.1, card_other_of_colorWord false true Bool.false_ne_true (by omega) w⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

private lemma sum_pureColor_empty_of_zero {n p : ℕ} (c : Bool)
    (h0 : ∀ w : ColorWord (n + 1) p false, ∀ j : Fin (n + 1), w.1 j ≠ c) :
    Finset.univ.filter (fun x : ColorWord (n + 1) p false × Fin (n + 2) =>
      isPureColor (Nat.succ_pos n) c x.1.1 x.2) = ∅ := by
  ext ⟨w, i⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
  rintro (⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc, _⟩) <;> exact h0 w _ hc

private lemma singBoundary_ezColorWord_zero_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n q : ℕ} (h : 0 + (q + 1) = n + 1) (c₁ : SingChain X 0) (c₂ : SingChain Y (q + 1)) :
    singBoundary (X × Y) n (ezColorWord (n + 1) 0 (q + 1) h c₁ c₂) =
      ezColorWord n 0 q (by omega) c₁ (singBoundary Y q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by
        ext s; by_cases hs : σ = s <;> simp [hs]
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by
        ext s; by_cases hs : τ = s <;> simp [hs]
      rw [h1, h2]; simp only [map_smul, LinearMap.smul_apply]; congr 1; congr 1
      rw [ezColorWord_single_single, map_sum]
      simp only [singBoundary_single, ← Fintype.sum_prod_type']
      rw [sum_partition_faces, sum_corners_eq_zero, zero_add]
      rw [sum_pureColor_empty_of_zero false (fun w j hj => by
          have hcard : 0 < (Finset.univ.filter (fun i : Fin (n + 1) => w.1 i = false)).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          have := w.2; omega),
        Finset.sum_empty, zero_add, sum_pureTrue_eq h σ τ, singBoundary_single]

private lemma singBoundary_ezColorWord_succ_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p : ℕ} (h : (p + 1) + 0 = n + 1) (c₁ : SingChain X (p + 1)) (c₂ : SingChain Y 0) :
    singBoundary (X × Y) n (ezColorWord (n + 1) (p + 1) 0 h c₁ c₂) =
      ezColorWord n p 0 (by omega) (singBoundary X p c₁) c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by
        ext s; by_cases hs : σ = s <;> simp [hs]
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by
        ext s; by_cases hs : τ = s <;> simp [hs]
      rw [h1, h2]; simp only [map_smul, LinearMap.smul_apply]; congr 1; congr 1
      rw [ezColorWord_single_single, map_sum]
      simp only [singBoundary_single, ← Fintype.sum_prod_type']
      rw [sum_partition_faces, sum_corners_eq_zero, zero_add]
      rw [sum_pureColor_empty_of_zero true (fun w j hj => by
          have hcard : 0 < (Finset.univ.filter (fun i : Fin (n + 1) => w.1 i = true)).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          have := card_other_of_colorWord false true Bool.false_ne_true h w; omega),
        Finset.sum_empty, add_zero, sum_pureFalse_eq h σ τ, singBoundary_single]

private lemma singBoundary_ezColorWord_succ_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (h : (p + 1) + (q + 1) = n + 1)
    (c₁ : SingChain X (p + 1)) (c₂ : SingChain Y (q + 1)) :
    singBoundary (X × Y) n (ezColorWord (n + 1) (p + 1) (q + 1) h c₁ c₂) =
      ezColorWord n p (q + 1) (by omega) (singBoundary X p c₁) c₂ +
      ezColorWord n (p + 1) q (by omega) c₁ (singBoundary Y q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | hsingle σ r₁ =>
    induction c₂ using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
    | hsingle τ r₂ =>
      have h1 : Finsupp.single σ r₁ = r₁ • Finsupp.single σ (1 : ZMod 2) := by
        ext s; by_cases hs : σ = s <;> simp [hs]
      have h2 : Finsupp.single τ r₂ = r₂ • Finsupp.single τ (1 : ZMod 2) := by
        ext s; by_cases hs : τ = s <;> simp [hs]
      rw [h1, h2]; simp only [map_smul, LinearMap.smul_apply, ← smul_add]; congr 1; congr 1
      rw [ezColorWord_single_single, map_sum]
      simp only [singBoundary_single, ← Fintype.sum_prod_type']
      rw [sum_partition_faces, sum_corners_eq_zero, zero_add,
        sum_pureFalse_eq h σ τ, sum_pureTrue_eq h σ τ, singBoundary_single, singBoundary_single]

/-- `ezShuffle` sends singular cycles to singular cycles. -/
theorem isSingCycle_ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (c₁ : SingChain X p) (c₂ : SingChain Y q)
    (hc₁ : IsSingCycle p c₁) (hc₂ : IsSingCycle q c₂) :
    IsSingCycle (p + q) (ezShuffle p q c₁ c₂) := by
  have heq : ezShuffle p q c₁ c₂ = ezColorWord (p + q) p q rfl c₁ c₂ := rfl
  rw [heq]
  cases p with
  | zero =>
    cases q with
    | zero => trivial
    | succ q' =>
      change singBoundary (X × Y) (0 + q') (ezColorWord ((0 + q') + 1) 0 (q' + 1) rfl c₁ c₂) = 0
      rw [singBoundary_ezColorWord_zero_succ (n := 0 + q') (q := q') rfl c₁ c₂, hc₂, map_zero]
  | succ p' =>
    cases q with
    | zero =>
      change singBoundary (X × Y) p' (ezColorWord ((p' + 1) + 0) (p' + 1) 0 rfl c₁ c₂) = 0
      rw [singBoundary_ezColorWord_succ_zero rfl c₁ c₂, hc₁, map_zero, LinearMap.zero_apply]
    | succ q' =>
      change singBoundary (X × Y) (p' + 1 + q')
        (ezColorWord ((p' + 1 + q') + 1) (p' + 1) (q' + 1) rfl c₁ c₂) = 0
      rw [singBoundary_ezColorWord_succ_succ (n := p' + 1 + q') (p := p') (q := q') rfl c₁ c₂, hc₁, hc₂,
        map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- Degree cast on mod 2 singular cohomology. -/
def cohomCast {X : Type} [TopologicalSpace X] {n m : ℕ} (h : n = m) :
    SingCohomology X n →ₗ[ZMod 2] SingCohomology X m :=
  h ▸ LinearMap.id

private lemma cohomCast_toCohomologyClass {Z : Type} [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (φ : LinearMap.ker (coboundary Z a)) :
    cohomCast h (toCohomologyClass a φ) =
      toCohomologyClass b ⟨cochainCast h φ.1, by subst h; exact φ.2⟩ := by
  subst h; rfl

/-- Exact pairing of the cohomological cross product against the Eilenberg–Zilber shuffle cycle. -/
theorem evalCohom_crossProd_ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p' q' : ℕ} (hpq : p' + q' = p + q)
    (α : SingCohomology X p') (β : SingCohomology Y q')
    (c₁ : SingChain X p) (c₂ : SingChain Y q)
    (hc₁ : IsSingCycle p c₁) (hc₂ : IsSingCycle q c₂) :
    evalCohom (p + q) (ezShuffle p q c₁ c₂) (isSingCycle_ezShuffle c₁ c₂ hc₁ hc₂)
      (cohomCast hpq (crossProd p' q' α β)) =
    if h : p' = p then
      evalCohom p c₁ hc₁ (cohomCast h α) *
      evalCohom q c₂ hc₂ (cohomCast (by omega : q' = q) β)
    else 0 := by
  obtain ⟨φ, rfl, hφ⟩ := exists_norm_cocycle p' α
  obtain ⟨ψ, rfl, hψ⟩ := exists_norm_cocycle q' β
  have hpb : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      (f : C(A, B)) (m : ℕ) (γ : SingCochain B m),
      coboundary A m (cochainPullback f m γ) = cochainPullback f (m + 1) (coboundary B m γ) := by
    intro A B _ _ f m γ; ext σ; rfl
  have hcoc : coboundary (X × Y) (p' + q')
      (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ.1)
        (cochainPullback ContinuousMap.snd q' ψ.1)) = 0 := by
    rw [coboundary_cupCochain, hpb, hpb]
    have hφ0 : coboundary X p' φ.1 = 0 := φ.2
    have hψ0 : coboundary Y q' ψ.1 = 0 := ψ.2
    rw [hφ0, hψ0]; simp [cochainCast]
  have hcross : crossProd p' q' (toCohomologyClass p' φ) (toCohomologyClass q' ψ) =
      toCohomologyClass (p' + q')
        ⟨cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ.1)
          (cochainPullback ContinuousMap.snd q' ψ.1), hcoc⟩ := by
    cases p' <;> cases q' <;> rfl
  rw [hcross, cohomCast_toCohomologyClass hpq, evalCohom_toCohomologyClass,
    evalCochain_crossProd_ezShuffle hpq φ.1 hφ ψ.1 hψ c₁ c₂]
  split_ifs with hp
  · rcases hp with rfl
    have hq : q' = q := by omega
    rcases hq with rfl
    simp [cohomCast, cochainCast]
  · rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz
