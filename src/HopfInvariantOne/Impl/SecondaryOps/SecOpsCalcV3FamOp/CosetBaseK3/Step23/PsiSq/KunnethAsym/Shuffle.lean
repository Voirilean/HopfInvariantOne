import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleBij

/-!
# Boundary Formula for the Eilenberg–Zilber Shuffle Product

Proves `boundary_ezShuffle_eq_zero_of_cycles`: for positive degrees `p + 1` and `q + 1`, the
Eilenberg–Zilber shuffle product of two mod 2 singular cycles is a singular cycle.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleBij

private lemma val_succAbove {n : ℕ} (a : Fin (n + 1)) (k : Fin n) :
    (a.succAbove k : ℕ) = if k.1 < a.1 then k.1 else k.1 + 1 := by
  by_cases hlt : k.1 < a.1
  · rw [Fin.succAbove_of_castSucc_lt a k hlt, if_pos hlt]; rfl
  · rw [Fin.succAbove_of_le_castSucc a k (Nat.le_of_not_lt hlt), if_neg hlt]; rfl

private lemma eqToHom_toOrderHom_val {m n : ℕ} (h : m = n) (x : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom x : ℕ) = x.1 := by
  subst h; rfl

private lemma pred_lt {M : ℕ} (i : Fin (M + 2)) : i.1 - 1 < M + 1 := by omega

private lemma pred_lt_of_lt {M : ℕ} {i : Fin (M + 2)} (h0 : 0 < i.1) (hl : i.1 < M + 1) :
    i.1 - 1 + 1 < M + 1 := by omega

private lemma add_succ_eq (p q : ℕ) : p + (q + 1) = (p + 1) + q := by omega

private lemma card_filter_cast {m n : ℕ} (h : m = n) (f : Fin n → Bool) (c : Bool) :
    (Finset.univ.filter (fun j : Fin m => f ⟨j.1, h ▸ j.2⟩ = c)).card =
    (Finset.univ.filter (fun j : Fin n => f j = c)).card := by
  subst h; rfl

private lemma shuffle2Idx_cast {m n : ℕ} (h : m = n) (f : Fin n → Bool) (c : Bool) (i : Fin (m + 1)) :
    shuffle2Idx (fun j : Fin m => f ⟨j.1, h ▸ j.2⟩) c i =
    shuffle2Idx f c ⟨i.1, by omega⟩ := by
  subst h; rfl

private lemma map_comp_apply_2 {A B C : SimplexCategory} (f : A ⟶ B) (g : B ⟶ C)
    (t : SimplexCategory.toTop.obj A) :
    SimplexCategory.toTop.map g (SimplexCategory.toTop.map f t) =
    SimplexCategory.toTop.map (f ≫ g) t := by
  rw [SimplexCategory.toTop.map_comp]; rfl

private lemma map_comp_apply_3 {A B C D : SimplexCategory} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (t : SimplexCategory.toTop.obj A) :
    SimplexCategory.toTop.map h (SimplexCategory.toTop.map g (SimplexCategory.toTop.map f t)) =
    SimplexCategory.toTop.map (f ≫ g ≫ h) t := by
  rw [SimplexCategory.toTop.map_comp, SimplexCategory.toTop.map_comp]; rfl

/-- Adjacent-swap faces cancel pairwise mod 2. -/
private lemma sum_swap_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    let M := (p + 1) + q
    (∑ x ∈ Finset.univ.filter
      (fun x : { π : Fin (M + 1) → Bool // IsShuffle2 (p + 1) (q + 1) π } × Fin (M + 2) =>
        IsSwapPair x.1.1 x.2),
      Finsupp.single ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)) = 0 := by
  intro M
  let T := { π : Fin (M + 1) → Bool // IsShuffle2 (p + 1) (q + 1) π } × Fin (M + 2)
  let f : T → SingChain (X × Y) M := fun x =>
    Finsupp.single ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)
  let S_swap : Finset T := Finset.univ.filter (fun x => IsSwapPair x.1.1 x.2)
  let S_FT := S_swap.filter (fun x => x.1.1 ⟨x.2.1 - 1, pred_lt x.2⟩ = false)
  let S_TF := S_swap.filter (fun x => ¬ x.1.1 ⟨x.2.1 - 1, pred_lt x.2⟩ = false)
  change (∑ x ∈ S_swap, f x) = 0
  rw [← Finset.sum_filter_add_sum_filter_not S_swap (fun x => x.1.1 ⟨x.2.1 - 1, pred_lt x.2⟩ = false)]
  have heq : (∑ x ∈ S_FT, f x) = ∑ x ∈ S_TF, f x := by
    refine Finset.sum_bij
      (fun x hx =>
        have hsw : IsSwapPair x.1.1 x.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        (⟨swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt hsw.1 hsw.2.1),
          swapAdj_isShuffle2 x.1.2 (x.2.1 - 1) (pred_lt_of_lt hsw.1 hsw.2.1)⟩, x.2))
      ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxsw, hxF⟩
      rcases (Finset.mem_filter.mp hxsw).2 with ⟨h0, hl, hne⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h0, hl, ?_⟩⟩, ?_⟩
      · dsimp only
        have h1 : (⟨x.2.1 - 1 + 1, pred_lt_of_lt h0 hl⟩ : Fin (M + 1)) = ⟨x.2.1, hl⟩ :=
          Fin.ext (by show x.2.1 - 1 + 1 = x.2.1; omega)
        have hL : swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl) ⟨x.2.1 - 1, pred_lt x.2⟩ = x.1.1 ⟨x.2.1, hl⟩ := by
          unfold swapAdj; rw [if_pos rfl, h1]
        have hR : swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl) ⟨x.2.1, hl⟩ = x.1.1 ⟨x.2.1 - 1, pred_lt x.2⟩ := by
          unfold swapAdj
          rw [if_neg (by show x.2.1 ≠ x.2.1 - 1; omega), if_pos (by show x.2.1 = x.2.1 - 1 + 1; omega)]
        rw [hL, hR]; exact hne.symm
      · dsimp only
        have h1 : (⟨x.2.1 - 1 + 1, pred_lt_of_lt h0 hl⟩ : Fin (M + 1)) = ⟨x.2.1, hl⟩ :=
          Fin.ext (by show x.2.1 - 1 + 1 = x.2.1; omega)
        have hL : swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl) ⟨x.2.1 - 1, pred_lt x.2⟩ = x.1.1 ⟨x.2.1, hl⟩ := by
          unfold swapAdj; rw [if_pos rfl, h1]
        rw [hL]; rw [hxF] at hne; exact hne.symm
    · intro x₁ hx₁ x₂ hx₂ heq'
      dsimp only at heq'
      rcases Finset.mem_filter.mp hx₁ with ⟨hxsw₁, _⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨hxsw₂, _⟩
      rcases (Finset.mem_filter.mp hxsw₁).2 with ⟨h0₁, hl₁, _⟩
      rcases (Finset.mem_filter.mp hxsw₂).2 with ⟨h0₂, hl₂, _⟩
      rcases Prod.mk.inj heq' with ⟨hπ', hi'⟩
      have hfun := congrArg (fun g => swapAdj g (x₁.2.1 - 1) (pred_lt_of_lt h0₁ hl₁)) (congrArg Subtype.val hπ')
      dsimp only at hfun
      rw [swapAdj_invol] at hfun
      have hfun2 : x₁.1.1 = x₂.1.1 := by
        rw [hfun]
        have hk : x₂.2.1 - 1 = x₁.2.1 - 1 := congrArg (· - 1) (congrArg Fin.val hi').symm
        have hswap_eq : swapAdj x₂.1.1 (x₂.2.1 - 1) (pred_lt_of_lt h0₂ hl₂) =
            swapAdj x₂.1.1 (x₁.2.1 - 1) (pred_lt_of_lt h0₁ hl₁) := by
          funext j; unfold swapAdj; simp only [hk]
        rw [hswap_eq, swapAdj_invol]
      exact Prod.ext (Subtype.ext hfun2) hi'
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hysw, hyT⟩
      rcases (Finset.mem_filter.mp hysw).2 with ⟨h0, hl, hne⟩
      let π' := swapAdj y.1.1 (y.2.1 - 1) (pred_lt_of_lt h0 hl)
      refine ⟨(⟨π', swapAdj_isShuffle2 y.1.2 (y.2.1 - 1) (pred_lt_of_lt h0 hl)⟩, y.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h0, hl, ?_⟩⟩, ?_⟩
        · dsimp only
          have h1 : (⟨y.2.1 - 1 + 1, pred_lt_of_lt h0 hl⟩ : Fin (M + 1)) = ⟨y.2.1, hl⟩ :=
            Fin.ext (by show y.2.1 - 1 + 1 = y.2.1; omega)
          have hL : π' ⟨y.2.1 - 1, pred_lt y.2⟩ = y.1.1 ⟨y.2.1, hl⟩ := by
            dsimp only [π']; unfold swapAdj; rw [if_pos rfl, h1]
          have hR : π' ⟨y.2.1, hl⟩ = y.1.1 ⟨y.2.1 - 1, pred_lt y.2⟩ := by
            dsimp only [π']; unfold swapAdj
            rw [if_neg (by show y.2.1 ≠ y.2.1 - 1; omega), if_pos (by show y.2.1 = y.2.1 - 1 + 1; omega)]
          rw [hL, hR]; exact hne.symm
        · dsimp only
          have h1 : (⟨y.2.1 - 1 + 1, pred_lt_of_lt h0 hl⟩ : Fin (M + 1)) = ⟨y.2.1, hl⟩ :=
            Fin.ext (by show y.2.1 - 1 + 1 = y.2.1; omega)
          have hL : π' ⟨y.2.1 - 1, pred_lt y.2⟩ = y.1.1 ⟨y.2.1, hl⟩ := by
            dsimp only [π']; unfold swapAdj; rw [if_pos rfl, h1]
          rw [hL]
          cases hc1 : y.1.1 ⟨y.2.1 - 1, pred_lt y.2⟩
          · exact absurd hc1 hyT
          · cases hc2 : y.1.1 ⟨y.2.1, hl⟩
            · rfl
            · rw [hc1, hc2] at hne; exact absurd rfl hne
      · exact Prod.ext (Subtype.ext (swapAdj_invol y.1.1 (y.2.1 - 1) (pred_lt_of_lt h0 hl))) rfl
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxsw, _⟩
      rcases (Finset.mem_filter.mp hxsw).2 with ⟨h0, hl, _⟩
      dsimp only [f]
      congr 1
      apply ContinuousMap.ext; intro t
      apply Prod.ext
      · trans σ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ shuffleProj1 (p + 1) (q + 1) x.1.1 x.1.2)) t)
        · change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
          rw [SimplexCategory.toTop.map_comp]; rfl
        · symm
          trans σ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫
              shuffleProj1 (p + 1) (q + 1) (swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl))
                (swapAdj_isShuffle2 x.1.2 (x.2.1 - 1) (pred_lt_of_lt h0 hl)))) t)
          · change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
            rw [SimplexCategory.toTop.map_comp]; rfl
          · apply congrArg σ
            exact congrFun (congrArg DFunLike.coe (congrArg SimplexCategory.toTop.map (by
              ext m
              change shuffle2Idx (swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl)) false (x.2.succAbove m) =
                shuffle2Idx x.1.1 false (x.2.succAbove m)
              exact shuffle2Idx_swapAdj_ne _ _ _ _ _ (by
                intro heq; exact Fin.succAbove_ne x.2 m (Fin.ext (by omega)))))) t
      · trans τ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ shuffleProj2 (p + 1) (q + 1) x.1.1 x.1.2)) t)
        · change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
          rw [SimplexCategory.toTop.map_comp]; rfl
        · symm
          trans τ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫
              shuffleProj2 (p + 1) (q + 1) (swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl))
                (swapAdj_isShuffle2 x.1.2 (x.2.1 - 1) (pred_lt_of_lt h0 hl)))) t)
          · change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
            rw [SimplexCategory.toTop.map_comp]; rfl
          · apply congrArg τ
            exact congrFun (congrArg DFunLike.coe (congrArg SimplexCategory.toTop.map (by
              ext m
              change shuffle2Idx (swapAdj x.1.1 (x.2.1 - 1) (pred_lt_of_lt h0 hl)) true (x.2.succAbove m) =
                shuffle2Idx x.1.1 true (x.2.succAbove m)
              exact shuffle2Idx_swapAdj_ne _ _ _ _ _ (by
                intro heq; exact Fin.succAbove_ne x.2 m (Fin.ext (by omega)))))) t
  rw [heq]
  ext ξ; simp only [Finsupp.add_apply, Finsupp.zero_apply]; exact CharTwo.add_self_eq_zero _

/-- `false`-colored faces match the boundary of the first factor. -/
private lemma sum_face_false {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    let M := (p + 1) + q
    let ePQ : C(StdSimplex M, StdSimplex (p + (q + 1))) :=
      SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (add_succ_eq p q).symm))
    (∑ x ∈ Finset.univ.filter
      (fun x : { π : Fin (M + 1) → Bool // IsShuffle2 (p + 1) (q + 1) π } × Fin (M + 2) =>
        IsFacePair false x.1.1 x.2),
      Finsupp.single ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)) =
    ∑ a : Fin (p + 2), ∑ π' : { π' : Fin (p + (q + 1)) → Bool // IsShuffle2 p (q + 1) π' },
      Finsupp.single ((shuffleSimplex p (q + 1) (σ.comp (faceMap a)) τ π'.1 π'.2).comp ePQ) (1 : ZMod 2) := by
  intro M ePQ
  have hPQ : p + (q + 1) = M := add_succ_eq p q
  rw [← Fintype.sum_prod_type (f := fun z : Fin (p + 2) × { π' : Fin (p + (q + 1)) → Bool // IsShuffle2 p (q + 1) π' } =>
    Finsupp.single ((shuffleSimplex p (q + 1) (σ.comp (faceMap z.1)) τ z.2.1 z.2.2).comp ePQ) (1 : ZMod 2))]
  refine Finset.sum_bij
    (fun x hx =>
      have hface : IsFacePair false x.1.1 x.2 := (Finset.mem_filter.mp hx).2
      have hxF : (Finset.univ.filter (fun k : Fin (M + 1) => x.1.1 k = false)).card = p + 1 := x.1.2.1
      have hxT : (Finset.univ.filter (fun k : Fin (M + 1) => x.1.1 k = true)).card = q + 1 := x.1.2.2
      let a : Fin (p + 2) := ⟨shuffle2Idx x.1.1 false x.2, by
        have hle := shuffle2Idx_le x.1.1 false x.2; rw [hxF] at hle; omega⟩
      let π' : Fin (p + (q + 1)) → Bool := fun j => delStep x.1.1 (faceDelPos x.2) ⟨j.1, hPQ ▸ j.2⟩
      have hπ' : IsShuffle2 p (q + 1) π' := by
        have hF := card_filter_delStep x.1.1 (faceDelPos x.2) false
        have hT := card_filter_delStep x.1.1 (faceDelPos x.2) true
        rw [hxF, facePair_pos_eq hface, if_pos rfl] at hF
        rw [hxT, facePair_pos_eq hface, if_neg (by decide)] at hT
        have hreF := card_filter_cast hPQ (delStep x.1.1 (faceDelPos x.2)) false
        have hreT := card_filter_cast hPQ (delStep x.1.1 (faceDelPos x.2)) true
        exact ⟨by dsimp only [π']; rw [hreF]; omega, by dsimp only [π']; rw [hreT]; omega⟩
      (a, ⟨π', hπ'⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq'
    dsimp only at heq'
    have hface₁ := (Finset.mem_filter.mp hx₁).2
    have hface₂ := (Finset.mem_filter.mp hx₂).2
    have hx₁F : (Finset.univ.filter (fun k : Fin (M + 1) => x₁.1.1 k = false)).card = p + 1 := x₁.1.2.1
    rcases Prod.mk.inj heq' with ⟨ha, hπ'⟩
    have hdel_eq : delStep x₁.1.1 (faceDelPos x₁.2) = delStep x₂.1.1 (faceDelPos x₂.2) := by
      funext j
      have h := congrFun (congrArg Subtype.val hπ') ⟨j.1, hPQ.symm ▸ j.2⟩
      exact h
    have hcard : (Finset.univ.filter (fun k : Fin M => delStep x₁.1.1 (faceDelPos x₁.2) k = false)).card = p := by
      have hF := card_filter_delStep x₁.1.1 (faceDelPos x₁.2) false
      rw [hx₁F, facePair_pos_eq hface₁, if_pos rfl] at hF; omega
    obtain ⟨_, _, huniq⟩ := exists_unique_facePair_preimage (delStep x₁.1.1 (faceDelPos x₁.2)) hcard
      ⟨shuffle2Idx x₁.1.1 false x₁.2, by have hle := shuffle2Idx_le x₁.1.1 false x₁.2; rw [hx₁F] at hle; omega⟩
    have h1 := huniq (x₁.1.1, x₁.2) ⟨hface₁, rfl, rfl⟩
    have h2 := huniq (x₂.1.1, x₂.2) ⟨hface₂, hdel_eq.symm, (congrArg Fin.val ha).symm⟩
    rcases Prod.mk.inj (h1.trans h2.symm) with ⟨hπeq, hieq⟩
    exact Prod.ext (Subtype.ext hπeq) hieq
  · rintro ⟨a, ⟨π', hπ'⟩⟩ _
    let π'_M : Fin M → Bool := fun j => π' ⟨j.1, hPQ.symm ▸ j.2⟩
    have hreF : (Finset.univ.filter (fun k : Fin M => π'_M k = false)).card = p :=
      (card_filter_cast hPQ.symm π' false).trans hπ'.1
    have hreT : (Finset.univ.filter (fun k : Fin M => π'_M k = true)).card = q + 1 :=
      (card_filter_cast hPQ.symm π' true).trans hπ'.2
    obtain ⟨⟨π, i⟩, ⟨hface, hdel, hidx⟩, _⟩ := exists_unique_facePair_preimage π'_M hreF a
    dsimp only at hface hdel hidx
    have hπ : IsShuffle2 (p + 1) (q + 1) π := by
      have hF := card_filter_delStep π (faceDelPos i) false
      have hT := card_filter_delStep π (faceDelPos i) true
      rw [hdel, hreF, facePair_pos_eq hface, if_pos rfl] at hF
      rw [hdel, hreT, facePair_pos_eq hface, if_neg (by decide)] at hT
      have hF' : (Finset.univ.filter (fun k : Fin ((p + 1) + (q + 1)) => π k = false)).card = p + 1 := by
        change (Finset.univ.filter (fun j : Fin (M + 1) => π j = false)).card = p + 1; omega
      have hT' : (Finset.univ.filter (fun k : Fin ((p + 1) + (q + 1)) => π k = true)).card = q + 1 := by
        change (Finset.univ.filter (fun j : Fin (M + 1) => π j = true)).card = q + 1; omega
      exact ⟨hF', hT'⟩
    refine ⟨(⟨π, hπ⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface⟩, ?_⟩
    exact Prod.ext (Fin.ext hidx) (Subtype.ext (funext fun j => congrFun hdel ⟨j.1, hPQ ▸ j.2⟩))
  · intro x hx
    have hface : IsFacePair false x.1.1 x.2 := (Finset.mem_filter.mp hx).2
    congr 1
    apply ContinuousMap.ext; intro t
    apply Prod.ext
    · have h1 : ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2) t).1 =
          σ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ shuffleProj1 (p + 1) (q + 1) x.1.1 x.1.2)) t) := by
        change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
        rw [SimplexCategory.toTop.map_comp]; rfl
      rw [h1]
      change σ _ = σ ((SimplexCategory.toTop.map (SimplexCategory.δ _))
        ((SimplexCategory.toTop.map (shuffleProj1 p (q + 1) _ _))
          ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hPQ.symm))) t)))
      rw [map_comp_apply_3]
      apply congrArg σ
      exact congrFun (congrArg DFunLike.coe (congrArg SimplexCategory.toTop.map (by
        ext m
        have hm' : (eqToHom (congrArg SimplexCategory.mk hPQ.symm)).toOrderHom m =
            ⟨m.1, hPQ.symm ▸ m.2⟩ :=
          Fin.ext (eqToHom_toOrderHom_val hPQ.symm m)
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          shuffleProj1, SimplexCategory.mkHom, OrderHom.coe_mk, hm']
        change shuffle2Idx x.1.1 false (x.2.succAbove m) =
          ((⟨shuffle2Idx x.1.1 false x.2, _⟩ : Fin (p + 2)).succAbove ⟨shuffle2Idx _ false _, _⟩ : ℕ)
        rw [val_succAbove]
        dsimp only
        rw [shuffle2Idx_cast hPQ]
        exact (shuffle2Idx_delStep_same hface m).symm))) t
    · have h1 : ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2) t).2 =
          τ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ shuffleProj2 (p + 1) (q + 1) x.1.1 x.1.2)) t) := by
        change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
        rw [SimplexCategory.toTop.map_comp]; rfl
      have h2 : ∀ (π' : Fin (p + (q + 1)) → Bool) (hπ' : IsShuffle2 p (q + 1) π') (a : Fin (p + 2)),
          ((shuffleSimplex p (q + 1) (σ.comp (faceMap a)) τ π' hπ').comp ePQ t).2 =
          τ ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hPQ.symm) ≫
            shuffleProj2 p (q + 1) π' hπ')) t) := by
        intro π' hπ' a
        change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
        rw [SimplexCategory.toTop.map_comp]; rfl
      rw [h1]
      refine Eq.trans ?_ (h2 _ _ _).symm
      apply congrArg τ
      exact congrFun (congrArg DFunLike.coe (congrArg SimplexCategory.toTop.map (by
        ext m
        have hm' : (eqToHom (congrArg SimplexCategory.mk hPQ.symm)).toOrderHom m =
            ⟨m.1, hPQ.symm ▸ m.2⟩ :=
          Fin.ext (eqToHom_toOrderHom_val hPQ.symm m)
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          shuffleProj2, SimplexCategory.mkHom, OrderHom.coe_mk, hm']
        change shuffle2Idx x.1.1 true (x.2.succAbove m) =
          shuffle2Idx (fun j : Fin (p + (q + 1)) => delStep x.1.1 (faceDelPos x.2) ⟨j.1, hPQ ▸ j.2⟩)
            true ⟨m.1, hPQ.symm ▸ m.2⟩
        rw [shuffle2Idx_cast hPQ]
        exact (shuffle2Idx_delStep_other (by decide) hface m).symm))) t

/-- `true`-colored faces match the boundary of the second factor. -/
private lemma sum_face_true {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    let M := (p + 1) + q
    (∑ x ∈ Finset.univ.filter
      (fun x : { π : Fin (M + 1) → Bool // IsShuffle2 (p + 1) (q + 1) π } × Fin (M + 2) =>
        IsFacePair true x.1.1 x.2),
      Finsupp.single ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)) =
    ∑ b : Fin (q + 2), ∑ π' : { π' : Fin M → Bool // IsShuffle2 (p + 1) q π' },
      Finsupp.single (shuffleSimplex (p + 1) q σ (τ.comp (faceMap b)) π'.1 π'.2) (1 : ZMod 2) := by
  intro M
  rw [← Fintype.sum_prod_type (f := fun z : Fin (q + 2) × { π' : Fin M → Bool // IsShuffle2 (p + 1) q π' } =>
    Finsupp.single (shuffleSimplex (p + 1) q σ (τ.comp (faceMap z.1)) z.2.1 z.2.2) (1 : ZMod 2))]
  refine Finset.sum_bij
    (fun x hx =>
      have hface : IsFacePair true x.1.1 x.2 := (Finset.mem_filter.mp hx).2
      have hxF : (Finset.univ.filter (fun k : Fin (M + 1) => x.1.1 k = false)).card = p + 1 := x.1.2.1
      have hxT : (Finset.univ.filter (fun k : Fin (M + 1) => x.1.1 k = true)).card = q + 1 := x.1.2.2
      let b : Fin (q + 2) := ⟨shuffle2Idx x.1.1 true x.2, by
        have hle := shuffle2Idx_le x.1.1 true x.2; rw [hxT] at hle; omega⟩
      let π' : Fin M → Bool := delStep x.1.1 (faceDelPos x.2)
      have hπ' : IsShuffle2 (p + 1) q π' := by
        have hF := card_filter_delStep x.1.1 (faceDelPos x.2) false
        have hT := card_filter_delStep x.1.1 (faceDelPos x.2) true
        rw [hxF, facePair_pos_eq hface, if_neg (by decide)] at hF
        rw [hxT, facePair_pos_eq hface, if_pos rfl] at hT
        exact ⟨by change (Finset.univ.filter (fun j : Fin M => delStep x.1.1 (faceDelPos x.2) j = false)).card = p + 1; omega,
               by change (Finset.univ.filter (fun j : Fin M => delStep x.1.1 (faceDelPos x.2) j = true)).card = q; omega⟩
      (b, ⟨π', hπ'⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq'
    dsimp only at heq'
    have hface₁ := (Finset.mem_filter.mp hx₁).2
    have hface₂ := (Finset.mem_filter.mp hx₂).2
    have hx₁T : (Finset.univ.filter (fun k : Fin (M + 1) => x₁.1.1 k = true)).card = q + 1 := x₁.1.2.2
    rcases Prod.mk.inj heq' with ⟨hb, hπ'⟩
    have hdel_eq : delStep x₁.1.1 (faceDelPos x₁.2) = delStep x₂.1.1 (faceDelPos x₂.2) :=
      congrArg Subtype.val hπ'
    have hcard : (Finset.univ.filter (fun k : Fin M => delStep x₁.1.1 (faceDelPos x₁.2) k = true)).card = q := by
      have hT := card_filter_delStep x₁.1.1 (faceDelPos x₁.2) true
      rw [hx₁T, facePair_pos_eq hface₁, if_pos rfl] at hT; omega
    obtain ⟨_, _, huniq⟩ := exists_unique_facePair_preimage (delStep x₁.1.1 (faceDelPos x₁.2)) hcard
      ⟨shuffle2Idx x₁.1.1 true x₁.2, by have hle := shuffle2Idx_le x₁.1.1 true x₁.2; rw [hx₁T] at hle; omega⟩
    have h1 := huniq (x₁.1.1, x₁.2) ⟨hface₁, rfl, rfl⟩
    have h2 := huniq (x₂.1.1, x₂.2) ⟨hface₂, hdel_eq.symm, (congrArg Fin.val hb).symm⟩
    rcases Prod.mk.inj (h1.trans h2.symm) with ⟨hπeq, hieq⟩
    exact Prod.ext (Subtype.ext hπeq) hieq
  · rintro ⟨b, ⟨π', hπ'⟩⟩ _
    obtain ⟨⟨π, i⟩, ⟨hface, hdel, hidx⟩, _⟩ := exists_unique_facePair_preimage π' hπ'.2 b
    dsimp only at hface hdel hidx
    have hπ : IsShuffle2 (p + 1) (q + 1) π := by
      have hF := card_filter_delStep π (faceDelPos i) false
      have hT := card_filter_delStep π (faceDelPos i) true
      rw [hdel, hπ'.1, facePair_pos_eq hface, if_neg (by decide)] at hF
      rw [hdel, hπ'.2, facePair_pos_eq hface, if_pos rfl] at hT
      have hF' : (Finset.univ.filter (fun k : Fin ((p + 1) + (q + 1)) => π k = false)).card = p + 1 := by
        change (Finset.univ.filter (fun j : Fin (M + 1) => π j = false)).card = p + 1; omega
      have hT' : (Finset.univ.filter (fun k : Fin ((p + 1) + (q + 1)) => π k = true)).card = q + 1 := by
        change (Finset.univ.filter (fun j : Fin (M + 1) => π j = true)).card = q + 1; omega
      exact ⟨hF', hT'⟩
    refine ⟨(⟨π, hπ⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface⟩, ?_⟩
    exact Prod.ext (Fin.ext hidx) (Subtype.ext hdel)
  · intro x hx
    have hface : IsFacePair true x.1.1 x.2 := (Finset.mem_filter.mp hx).2
    congr 1
    apply ContinuousMap.ext; intro t
    apply Prod.ext
    · have h1 : ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2) t).1 =
          σ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ shuffleProj1 (p + 1) (q + 1) x.1.1 x.1.2)) t) := by
        change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
        rw [SimplexCategory.toTop.map_comp]; rfl
      rw [h1]
      apply congrArg σ
      exact congrFun (congrArg DFunLike.coe (congrArg SimplexCategory.toTop.map (by
        ext m; exact (shuffle2Idx_delStep_other (by decide) hface m).symm))) t
    · have h1 : ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2) t).2 =
          τ ((SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ shuffleProj2 (p + 1) (q + 1) x.1.1 x.1.2)) t) := by
        change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
        rw [SimplexCategory.toTop.map_comp]; rfl
      rw [h1]
      change τ _ = τ ((SimplexCategory.toTop.map (SimplexCategory.δ _))
        ((SimplexCategory.toTop.map (shuffleProj2 (p + 1) q _ _)) t))
      rw [map_comp_apply_2]
      apply congrArg τ
      exact congrFun (congrArg DFunLike.coe (congrArg SimplexCategory.toTop.map (by
        ext m
        change shuffle2Idx x.1.1 true (x.2.succAbove m) =
          ((⟨shuffle2Idx x.1.1 true x.2, _⟩ : Fin (q + 2)).succAbove ⟨shuffle2Idx _ true m, _⟩ : ℕ)
        rw [val_succAbove]
        exact (shuffle2Idx_delStep_same hface m).symm))) t

/-- Single-simplex boundary formula for `ezShuffle (p + 1) (q + 1)`. -/
private lemma boundary_ezShuffle_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    let M := (p + 1) + q
    let ePQ : C(StdSimplex M, StdSimplex (p + (q + 1))) :=
      SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (add_succ_eq p q).symm))
    boundary (X × Y) M (ezShuffle (p + 1) (q + 1) (Finsupp.single σ 1) (Finsupp.single τ 1)) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun s => s.comp ePQ)
        (ezShuffle p (q + 1) (boundary X p (Finsupp.single σ 1)) (Finsupp.single τ 1)) +
      ezShuffle (p + 1) q (Finsupp.single σ 1) (boundary Y q (Finsupp.single τ 1)) := by
  intro M ePQ
  simp only [ezShuffle_single, boundary_single, map_sum, LinearMap.coeFn_sum, Finset.sum_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let T : Type := { π : Fin (M + 1) → Bool // IsShuffle2 (p + 1) (q + 1) π } × Fin (M + 2)
  let f : T → SingChain (X × Y) M := fun x =>
    Finsupp.single ((shuffleSimplex (p + 1) (q + 1) σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)
  trans (∑ x : T, f x)
  · exact (Fintype.sum_prod_type (f := f)).symm
  let S_swap : Finset T := Finset.univ.filter (fun x => IsSwapPair x.1.1 x.2)
  let S_F : Finset T := Finset.univ.filter (fun x => IsFacePair false x.1.1 x.2)
  let S_T : Finset T := Finset.univ.filter (fun x => IsFacePair true x.1.1 x.2)
  have hdisj1 : Disjoint S_swap S_F := by
    rw [Finset.disjoint_filter]
    rintro ⟨⟨π, _⟩, i⟩ _ ⟨h0, hl, hne⟩ (⟨hi0, _⟩ | ⟨hil, _⟩ | ⟨_, _, h1, h2⟩)
    · omega
    · omega
    · rw [h1, h2] at hne; exact hne rfl
  have hdisj2 : Disjoint (S_swap ∪ S_F) S_T := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_filter]
      rintro ⟨⟨π, _⟩, i⟩ _ ⟨h0, hl, hne⟩ (⟨hi0, _⟩ | ⟨hil, _⟩ | ⟨_, _, h1, h2⟩)
      · omega
      · omega
      · rw [h1, h2] at hne; exact hne rfl
    · rw [Finset.disjoint_filter]
      rintro ⟨⟨π, _⟩, i⟩ _ (⟨h0, h1⟩ | ⟨hl, h1⟩ | ⟨h0, hl, _, h1⟩)
        (⟨h0', h2⟩ | ⟨hl', h2⟩ | ⟨h0', hl', _, h2⟩) <;>
        first | omega | (rw [h1] at h2; cases h2)
  have hunion : S_swap ∪ S_F ∪ S_T = Finset.univ := by
    ext ⟨⟨π, _⟩, i⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_swap, S_F, S_T]
    by_cases h0 : i.1 = 0
    · cases h : π ⟨0, by omega⟩
      · exact Or.inl (Or.inr (Or.inl ⟨h0, h⟩))
      · exact Or.inr (Or.inl ⟨h0, h⟩)
    · by_cases hl : i.1 = M + 1
      · cases h : π (Fin.last M)
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hl, h⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hl, h⟩))
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero h0
        have hlt : i.1 < M + 1 := by omega
        cases h1 : π ⟨i.1 - 1, by omega⟩ <;> cases h2 : π ⟨i.1, hlt⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hpos, hlt, h1, h2⟩)))
        · exact Or.inl (Or.inl ⟨hpos, hlt, by rw [h1, h2]; decide⟩)
        · exact Or.inl (Or.inl ⟨hpos, hlt, by rw [h1, h2]; decide⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hpos, hlt, h1, h2⟩))
  change (∑ x : T, f x) = _
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    sum_swap_eq_zero p q σ τ, zero_add, sum_face_false p q σ τ, sum_face_true p q σ τ]

/-- Bilinear extension of the single-simplex boundary identity. -/
private lemma boundary_ezShuffle_bilinear {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (L : SingChain (X × Y) (p + (q + 1)) →ₗ[ZMod 2] SingChain (X × Y) ((p + 1) + q))
    (hsingle : ∀ σ τ,
      boundary (X × Y) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) (Finsupp.single σ 1) (Finsupp.single τ 1)) =
        L (ezShuffle p (q + 1) (boundary X p (Finsupp.single σ 1)) (Finsupp.single τ 1)) +
        ezShuffle (p + 1) q (Finsupp.single σ 1) (boundary Y q (Finsupp.single τ 1)))
    (c₁ : SingChain X (p + 1)) (c₂ : SingChain Y (q + 1)) :
    boundary (X × Y) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) c₁ c₂) =
      L (ezShuffle p (q + 1) (boundary X p c₁) c₂) +
      ezShuffle (p + 1) q c₁ (boundary Y q c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ => simp [h₁, h₂]; abel
  | hsingle σ r =>
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    rcases hr with rfl | rfl
    · simp
    · induction c₂ using Finsupp.induction_linear with
      | h0 => simp
      | hadd b₁ b₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
      | hsingle τ s =>
        have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
        rcases hs with rfl | rfl
        · simp
        · exact hsingle σ τ

/-- Boundary of `ezShuffle (p + 1) (q + 1)` vanishes on pairs of cycles. -/
theorem boundary_ezShuffle_eq_zero_of_cycles {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (α : SingChain X (p + 1)) (β : SingChain Y (q + 1))
    (hα : boundary X p α = 0) (hβ : boundary Y q β = 0) :
    boundary (X × Y) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) α β) = 0 := by
  let ePQ : C(StdSimplex ((p + 1) + q), StdSimplex (p + (q + 1))) :=
    SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (add_succ_eq p q).symm))
  let L : SingChain (X × Y) (p + (q + 1)) →ₗ[ZMod 2] SingChain (X × Y) ((p + 1) + q) :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun s => s.comp ePQ)
  rw [boundary_ezShuffle_bilinear p q L (boundary_ezShuffle_single p q) α β,
    hα, hβ, map_zero, LinearMap.zero_apply, map_zero, map_zero, add_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle
