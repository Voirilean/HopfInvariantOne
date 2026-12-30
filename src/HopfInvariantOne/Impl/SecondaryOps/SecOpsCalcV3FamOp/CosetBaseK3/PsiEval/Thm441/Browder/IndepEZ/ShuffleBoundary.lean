import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundaryHelpers

/-!
# Boundary formula for the mod 2 Eilenberg–Zilber shuffle product

Proves the Leibniz formula `∂(ezShuffle c d) = ezShuffle (∂c) d + ezShuffle c (∂d)` over `ZMod 2`
and packages `ezShuffleCycle` on cycles.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFace
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFaceBij
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundaryHelpers

export HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundaryHelpers
  (chainCast evalCochain_chainCast chainCast_single)

private lemma isSwap_cast {a b : ℕ} (h : a = b) (π : Fin b → Bool) (i : Fin (a + 1)) :
    isSwap (fun k : Fin a => π (k.cast h)) i = isSwap π (i.cast (congrArg (· + 1) h)) := by
  subst h; rfl

private lemma swap_sum_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q' : ℕ) (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y (q' + 1))
    (hN : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1) :
    ∑ x ∈ Finset.univ.filter (fun x : {π : Fin ((p' + 1) + (q' + 1)) → Bool // IsShuffle2 (p' + 1) (q' + 1) π} × Fin ((p' + q' + 1) + 2) =>
        isSwap x.1.1 (x.2.cast (by omega)) = true),
      Finsupp.single
        ((shuffleSimplex (p' + 1) (q' + 1) σ τ x.1.1 x.1.2).comp
          (SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))))
        (1 : ZMod 2) = 0 := by
  refine sum_eq_zero_of_invol _ _
    (fun ⟨π, i⟩ => ⟨⟨swapAt π.1 (i.cast (by omega)), swapAt_isShuffle2 π.1 π.2 (i.cast (by omega))⟩, i⟩)
    (fun ⟨π, i⟩ hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (isSwap_swapAt π.1 (i.cast (by omega))).trans hx)
    (fun ⟨π, i⟩ => Prod.ext (Subtype.ext (swapAt_invol π.1 (i.cast (by omega)))) rfl)
    (fun ⟨π, i⟩ hx heq =>
      swapAt_ne π.1 (i.cast (by omega)) (Finset.mem_filter.mp hx).2
        (congrArg (Subtype.val ∘ Prod.fst) heq))
    (fun ⟨π, i⟩ _ => congrArg (fun s => Finsupp.single s (1 : ZMod 2))
      (swap_simplex_eq hN σ τ π.1 π.2 i))

private lemma left_faces_sum_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q' : ℕ) (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y (q' + 1))
    (hN : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
    (hL : p' + (q' + 1) = p' + q' + 1) :
    ∑ x ∈ Finset.univ.filter (fun x : {π : Fin ((p' + 1) + (q' + 1)) → Bool // IsShuffle2 (p' + 1) (q' + 1) π} × Fin ((p' + q' + 1) + 2) =>
        isSwap x.1.1 (x.2.cast (by omega)) = false ∧
        faceColor (fun k => x.1.1 (k.cast hN.symm)) x.2 = false),
      Finsupp.single
        ((shuffleSimplex (p' + 1) (q' + 1) σ τ x.1.1 x.1.2).comp
          (SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))))
        (1 : ZMod 2) =
    chainCast hL
      (ezShuffle p' (q' + 1) (boundary X p' (Finsupp.single σ 1)) (Finsupp.single τ 1)) := by
  rw [boundary_single, map_sum, LinearMap.sum_apply, map_sum]
  have hRHS : ∑ j : Fin (p' + 2),
      chainCast hL (ezShuffle p' (q' + 1) (Finsupp.single (σ.comp (faceMap j)) 1) (Finsupp.single τ 1)) =
      ∑ y : {π' : Fin (p' + (q' + 1)) → Bool // IsShuffle2 p' (q' + 1) π'} × Fin (p' + 2),
        Finsupp.single
          ((shuffleSimplex p' (q' + 1) (σ.comp (faceMap y.2)) τ y.1.1 y.1.2).comp
            (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hL.symm)))) 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ezShuffle_single, map_sum]
    exact Finset.sum_congr rfl fun π' _ => chainCast_single hL _ 1
  rw [hRHS]
  refine Finset.sum_bij
    (fun x hx =>
      let πM : Fin ((p' + q' + 1) + 1) → Bool := fun k => x.1.1 (k.cast hN.symm)
      let π' : Fin (p' + (q' + 1)) → Bool := fun k => deleteAt πM x.2 (k.cast hL)
      have hfc : faceColor πM x.2 = false := (Finset.mem_filter.mp hx).2.2
      have hF : (Finset.univ.filter fun k : Fin ((p' + q' + 1) + 1) => πM k = false).card = p' + 1 :=
        (card_filter_cast hN.symm x.1.1 false).trans x.1.2.1
      have hT : (Finset.univ.filter fun k : Fin ((p' + q' + 1) + 1) => πM k = true).card = q' + 1 :=
        (card_filter_cast hN.symm x.1.1 true).trans x.1.2.2
      have hπ' : IsShuffle2 p' (q' + 1) π' := by
        have hcf := deleteAt_card πM x.2 false
        have hct := deleteAt_card πM x.2 true
        rw [hfc, if_pos rfl] at hcf; rw [hfc, if_neg (by decide)] at hct
        exact ⟨by rw [card_filter_cast hL]; omega, by rw [card_filter_cast hL]; omega⟩
      (⟨π', hπ'⟩, ⟨shuffle2Idx πM false x.2, by
        have hle := shuffle2Idx_le πM false x.2; omega⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
    let πa : Fin ((p' + q' + 1) + 1) → Bool := fun k => a.1.1 (k.cast hN.symm)
    let πb : Fin ((p' + q' + 1) + 1) → Bool := fun k => b.1.1 (k.cast hN.symm)
    have hdel : deleteAt πa a.2 = deleteAt πb b.2 := by
      funext k; have := congrFun (congrArg Subtype.val h1) (k.cast hL.symm); simpa using this
    have hidx : shuffle2Idx πa false a.2 = shuffle2Idx πb false b.2 := congrArg Fin.val h2
    have ha_ns : isSwap πa a.2 = false :=
      (isSwap_cast hN.symm a.1.1 a.2).trans (Finset.mem_filter.mp ha).2.1
    have hb_ns : isSwap πb b.2 = false :=
      (isSwap_cast hN.symm b.1.1 b.2).trans (Finset.mem_filter.mp hb).2.1
    have ha_fc : faceColor πa a.2 = false := (Finset.mem_filter.mp ha).2.2
    have hb_fc : faceColor πb b.2 = false := (Finset.mem_filter.mp hb).2.2
    have hj_a : shuffle2Idx πa false a.2 < p' + 2 := by
      have hle := shuffle2Idx_le πa false a.2
      have hF : (Finset.univ.filter fun k => πa k = false).card = p' + 1 :=
        (card_filter_cast hN.symm a.1.1 false).trans a.1.2.1
      omega
    have hj_b : shuffle2Idx πb false b.2 < p' + 2 := hidx ▸ hj_a
    have hi_eq : a.2 = b.2 := by
      rw [← insertPos_eq_of_face false πa a.2 ha_ns ha_fc hj_a,
          ← insertPos_eq_of_face false πb b.2 hb_ns hb_fc hj_b]
      simp only [hdel, hidx]
    have hπ_eq : πa = πb := by
      rw [← insertAt_deleteAt false πa a.2 ha_fc, ← insertAt_deleteAt false πb b.2 hb_fc, hdel, hi_eq]
    exact Prod.ext (Subtype.ext (funext fun k => by
      have := congrFun hπ_eq (k.cast hN); simpa [πa, πb] using this)) hi_eq
  · intro ⟨π', j⟩ _
    let π'M : Fin (p' + q' + 1) → Bool := fun k => π'.1 (k.cast hL.symm)
    have hr : (Finset.univ.filter fun k : Fin (p' + q' + 1) => π'M k = false).card = p' :=
      (card_filter_cast hL.symm π'.1 false).trans π'.2.1
    have hT : (Finset.univ.filter fun k : Fin (p' + q' + 1) => π'M k = true).card = q' + 1 :=
      (card_filter_cast hL.symm π'.1 true).trans π'.2.2
    let i := insertPos false π'M j
    let πM := insertAt false π'M i
    obtain ⟨hns, hfc, hidx⟩ := insertAt_props false π'M hr j
    let π : Fin ((p' + 1) + (q' + 1)) → Bool := fun k => πM (k.cast hN)
    have hπ : IsShuffle2 (p' + 1) (q' + 1) π := by
      have hcf := deleteAt_card πM i false
      have hct := deleteAt_card πM i true
      dsimp only [πM] at hcf hct
      rw [deleteAt_insertAt, hr, hfc, if_pos rfl] at hcf
      rw [deleteAt_insertAt, hT, hfc, if_neg (by decide), add_zero] at hct
      exact ⟨(card_filter_cast hN πM false).trans
               (by change (Finset.univ.filter fun k => insertAt false π'M i k = false).card = p' + 1; omega),
             (card_filter_cast hN πM true).trans
               (by change (Finset.univ.filter fun k => insertAt false π'M i k = true).card = q' + 1; omega)⟩
    have hcm : (fun u => π (u.cast hN.symm)) = πM := funext fun u => by simp [π]
    refine ⟨(⟨π, hπ⟩, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← isSwap_cast hN.symm π i, hcm]; exact hns,
             by rw [hcm]; exact hfc⟩
    · exact Prod.ext
        (Subtype.ext (funext fun k => by simp [hcm, πM, deleteAt_insertAt, π'M]))
        (Fin.ext (by dsimp only; rw [hcm]; exact hidx))
  · intro x hx
    exact congrArg (fun s => Finsupp.single s (1 : ZMod 2))
      (left_face_simplex_eq hN hL σ τ x.1.1 x.1.2 x.2
        ((isSwap_cast hN.symm x.1.1 x.2).trans (Finset.mem_filter.mp hx).2.1)
        (Finset.mem_filter.mp hx).2.2 _ _)

private lemma right_faces_sum_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q' : ℕ) (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y (q' + 1))
    (hN : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
    (hR : (p' + 1) + q' = p' + q' + 1) :
    ∑ x ∈ Finset.univ.filter (fun x : {π : Fin ((p' + 1) + (q' + 1)) → Bool // IsShuffle2 (p' + 1) (q' + 1) π} × Fin ((p' + q' + 1) + 2) =>
        isSwap x.1.1 (x.2.cast (by omega)) = false ∧
        faceColor (fun k => x.1.1 (k.cast hN.symm)) x.2 = true),
      Finsupp.single
        ((shuffleSimplex (p' + 1) (q' + 1) σ τ x.1.1 x.1.2).comp
          (SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))))
        (1 : ZMod 2) =
    chainCast hR
      (ezShuffle (p' + 1) q' (Finsupp.single σ 1) (boundary Y q' (Finsupp.single τ 1))) := by
  rw [boundary_single, map_sum, map_sum]
  have hRHS : ∑ j : Fin (q' + 2),
      chainCast hR (ezShuffle (p' + 1) q' (Finsupp.single σ 1) (Finsupp.single (τ.comp (faceMap j)) 1)) =
      ∑ y : {π' : Fin ((p' + 1) + q') → Bool // IsShuffle2 (p' + 1) q' π'} × Fin (q' + 2),
        Finsupp.single
          ((shuffleSimplex (p' + 1) q' σ (τ.comp (faceMap y.2)) y.1.1 y.1.2).comp
            (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hR.symm)))) 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ezShuffle_single, map_sum]
    exact Finset.sum_congr rfl fun π' _ => chainCast_single hR _ 1
  rw [hRHS]
  refine Finset.sum_bij
    (fun x hx =>
      let πM : Fin ((p' + q' + 1) + 1) → Bool := fun k => x.1.1 (k.cast hN.symm)
      let π' : Fin ((p' + 1) + q') → Bool := fun k => deleteAt πM x.2 (k.cast hR)
      have hfc : faceColor πM x.2 = true := (Finset.mem_filter.mp hx).2.2
      have hF : (Finset.univ.filter fun k : Fin ((p' + q' + 1) + 1) => πM k = false).card = p' + 1 :=
        (card_filter_cast hN.symm x.1.1 false).trans x.1.2.1
      have hT : (Finset.univ.filter fun k : Fin ((p' + q' + 1) + 1) => πM k = true).card = q' + 1 :=
        (card_filter_cast hN.symm x.1.1 true).trans x.1.2.2
      have hπ' : IsShuffle2 (p' + 1) q' π' := by
        have hcf := deleteAt_card πM x.2 false
        have hct := deleteAt_card πM x.2 true
        rw [hfc, if_neg (by decide)] at hcf; rw [hfc, if_pos rfl] at hct
        exact ⟨by rw [card_filter_cast hR]; omega, by rw [card_filter_cast hR]; omega⟩
      (⟨π', hπ'⟩, ⟨shuffle2Idx πM true x.2, by
        have hle := shuffle2Idx_le πM true x.2; omega⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
    let πa : Fin ((p' + q' + 1) + 1) → Bool := fun k => a.1.1 (k.cast hN.symm)
    let πb : Fin ((p' + q' + 1) + 1) → Bool := fun k => b.1.1 (k.cast hN.symm)
    have hdel : deleteAt πa a.2 = deleteAt πb b.2 := by
      funext k; have := congrFun (congrArg Subtype.val h1) (k.cast hR.symm); simpa using this
    have hidx : shuffle2Idx πa true a.2 = shuffle2Idx πb true b.2 := congrArg Fin.val h2
    have ha_ns : isSwap πa a.2 = false :=
      (isSwap_cast hN.symm a.1.1 a.2).trans (Finset.mem_filter.mp ha).2.1
    have hb_ns : isSwap πb b.2 = false :=
      (isSwap_cast hN.symm b.1.1 b.2).trans (Finset.mem_filter.mp hb).2.1
    have ha_fc : faceColor πa a.2 = true := (Finset.mem_filter.mp ha).2.2
    have hb_fc : faceColor πb b.2 = true := (Finset.mem_filter.mp hb).2.2
    have hj_a : shuffle2Idx πa true a.2 < q' + 2 := by
      have hle := shuffle2Idx_le πa true a.2
      have hT : (Finset.univ.filter fun k => πa k = true).card = q' + 1 :=
        (card_filter_cast hN.symm a.1.1 true).trans a.1.2.2
      omega
    have hj_b : shuffle2Idx πb true b.2 < q' + 2 := hidx ▸ hj_a
    have hi_eq : a.2 = b.2 := by
      rw [← insertPos_eq_of_face true πa a.2 ha_ns ha_fc hj_a,
          ← insertPos_eq_of_face true πb b.2 hb_ns hb_fc hj_b]
      simp only [hdel, hidx]
    have hπ_eq : πa = πb := by
      rw [← insertAt_deleteAt true πa a.2 ha_fc, ← insertAt_deleteAt true πb b.2 hb_fc, hdel, hi_eq]
    exact Prod.ext (Subtype.ext (funext fun k => by
      have := congrFun hπ_eq (k.cast hN); simpa [πa, πb] using this)) hi_eq
  · intro ⟨π', j⟩ _
    let π'M : Fin (p' + q' + 1) → Bool := fun k => π'.1 (k.cast hR.symm)
    have hF : (Finset.univ.filter fun k : Fin (p' + q' + 1) => π'M k = false).card = p' + 1 :=
      (card_filter_cast hR.symm π'.1 false).trans π'.2.1
    have hr : (Finset.univ.filter fun k : Fin (p' + q' + 1) => π'M k = true).card = q' :=
      (card_filter_cast hR.symm π'.1 true).trans π'.2.2
    let i := insertPos true π'M j
    let πM := insertAt true π'M i
    obtain ⟨hns, hfc, hidx⟩ := insertAt_props true π'M hr j
    let π : Fin ((p' + 1) + (q' + 1)) → Bool := fun k => πM (k.cast hN)
    have hπ : IsShuffle2 (p' + 1) (q' + 1) π := by
      have hcf := deleteAt_card πM i false
      have hct := deleteAt_card πM i true
      dsimp only [πM] at hcf hct
      rw [deleteAt_insertAt, hF, hfc, if_neg (by decide), add_zero] at hcf
      rw [deleteAt_insertAt, hr, hfc, if_pos rfl] at hct
      exact ⟨(card_filter_cast hN πM false).trans
               (by change (Finset.univ.filter fun k => insertAt true π'M i k = false).card = p' + 1; omega),
             (card_filter_cast hN πM true).trans
               (by change (Finset.univ.filter fun k => insertAt true π'M i k = true).card = q' + 1; omega)⟩
    have hcm : (fun u => π (u.cast hN.symm)) = πM := funext fun u => by simp [π]
    refine ⟨(⟨π, hπ⟩, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← isSwap_cast hN.symm π i, hcm]; exact hns,
             by rw [hcm]; exact hfc⟩
    · exact Prod.ext
        (Subtype.ext (funext fun k => by simp [hcm, πM, deleteAt_insertAt, π'M]))
        (Fin.ext (by dsimp only; rw [hcm]; exact hidx))
  · intro x hx
    exact congrArg (fun s => Finsupp.single s (1 : ZMod 2))
      (right_face_simplex_eq hN hR σ τ x.1.1 x.1.2 x.2
        ((isSwap_cast hN.symm x.1.1 x.2).trans (Finset.mem_filter.mp hx).2.1)
        (Finset.mem_filter.mp hx).2.2 _ _)

/-- Mod 2 Leibniz boundary formula on generators `(σ, τ)` of degrees `p' + 1` and `q' + 1`. -/
theorem boundary_ezShuffle_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q' : ℕ) (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y (q' + 1)) :
    boundary (X × Y) (p' + q' + 1)
      (chainCast (by omega : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
        (ezShuffle (p' + 1) (q' + 1) (Finsupp.single σ 1) (Finsupp.single τ 1))) =
    chainCast (by omega : p' + (q' + 1) = p' + q' + 1)
      (ezShuffle p' (q' + 1) (boundary X p' (Finsupp.single σ 1)) (Finsupp.single τ 1)) +
    chainCast (by omega : (p' + 1) + q' = p' + q' + 1)
      (ezShuffle (p' + 1) q' (Finsupp.single σ 1) (boundary Y q' (Finsupp.single τ 1))) := by
  have hN : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1 := by omega
  have hL : p' + (q' + 1) = p' + q' + 1 := by omega
  have hR : (p' + 1) + q' = p' + q' + 1 := by omega
  have hLHS : boundary (X × Y) (p' + q' + 1)
      (chainCast hN (ezShuffle (p' + 1) (q' + 1) (Finsupp.single σ 1) (Finsupp.single τ 1))) =
      ∑ x : {π : Fin ((p' + 1) + (q' + 1)) → Bool // IsShuffle2 (p' + 1) (q' + 1) π} × Fin ((p' + q' + 1) + 2),
        Finsupp.single
          ((shuffleSimplex (p' + 1) (q' + 1) σ τ x.1.1 x.1.2).comp
            (SimplexCategory.toTop.map (SimplexCategory.δ x.2 ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))))
          (1 : ZMod 2) := by
    rw [ezShuffle_single, map_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [chainCast_single, boundary_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; exact toTop_comp_apply _ _ _
  rw [hLHS,
      sum_partition_three Finset.univ
        (fun x => isSwap x.1.1 (x.2.cast (by omega)))
        (fun x => faceColor (fun k => x.1.1 (k.cast hN.symm)) x.2),
      swap_sum_eq_zero p' q' σ τ hN, zero_add,
      left_faces_sum_eq p' q' σ τ hN hL,
      right_faces_sum_eq p' q' σ τ hN hR]

/-- The Eilenberg–Zilber shuffle product of two cycles is a cycle. -/
theorem boundary_ezShuffle_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q' : ℕ)
    (c : LinearMap.ker (boundary X p')) (d : LinearMap.ker (boundary Y q')) :
    boundary (X × Y) (p' + q' + 1)
      (chainCast (by omega : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
        (ezShuffle (p' + 1) (q' + 1) c.1 d.1)) = 0 := by
  have hleib : ∀ (c' : SingChain X (p' + 1)) (d' : SingChain Y (q' + 1)),
      boundary (X × Y) (p' + q' + 1)
        (chainCast (by omega : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
          (ezShuffle (p' + 1) (q' + 1) c' d')) =
      chainCast (by omega : p' + (q' + 1) = p' + q' + 1)
        (ezShuffle p' (q' + 1) (boundary X p' c') d') +
      chainCast (by omega : (p' + 1) + q' = p' + q' + 1)
        (ezShuffle (p' + 1) q' c' (boundary Y q' d')) := by
    intro c' d'
    induction c' using Finsupp.induction_linear with
    | h0 => simp
    | hadd c₁ c₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
    | hsingle σ r =>
      have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [hr]; simp only [map_smul, LinearMap.smul_apply, ← smul_add]; congr 1
      induction d' using Finsupp.induction_linear with
      | h0 => simp
      | hadd d₁ d₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      | hsingle τ s =>
        have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by
          simp [Finsupp.smul_single]
        rw [hs]; simp only [map_smul, ← smul_add]; congr 1
        exact boundary_ezShuffle_single p' q' σ τ
  rw [hleib c.1 d.1, c.2, d.2]; simp

/-- Packaged Eilenberg–Zilber shuffle cycle in `ker (boundary (X × Y) (p' + q' + 1))`. -/
noncomputable def ezShuffleCycle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q' : ℕ)
    (c : LinearMap.ker (boundary X p')) (d : LinearMap.ker (boundary Y q')) :
    LinearMap.ker (boundary (X × Y) (p' + q' + 1)) :=
  ⟨chainCast (by omega : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
    (ezShuffle (p' + 1) (q' + 1) c.1 d.1),
   boundary_ezShuffle_eq_zero p' q' c d⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary
