import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFaceBij

/-!
# Helper lemmas for the Eilenberg–Zilber shuffle boundary formula

Provides `chainCast`, finite-sum partition/involution cancellation over `ZMod 2`-modules,
and the simplex-level face identifications for swap, left-face, and right-face terms.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundaryHelpers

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

/-- Reindex a singular chain along a degree equality. -/
noncomputable def chainCast {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n) :
    SingChain Z m →ₗ[ZMod 2] SingChain Z n :=
  h ▸ LinearMap.id

lemma evalCochain_chainCast {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n)
    (φ : SingCochain Z n) (c : SingChain Z m) :
    evalCochain Z n φ (chainCast h c) = evalCochain Z m (cochainCast h.symm φ) c := by
  subst h; rfl

lemma chainCast_single {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n)
    (s : SingSimplex Z m) (r : ZMod 2) :
    chainCast h (Finsupp.single s r) =
      Finsupp.single
        (s.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h.symm)))) r := by
  subst h
  change Finsupp.single s r = Finsupp.single (s.comp (SimplexCategory.toTop.map (𝟙 _))) r
  congr 1; ext t; change s t = s ((SimplexCategory.toTop.map (𝟙 _)) t)
  rw [SimplexCategory.toTop.map_id]; rfl

lemma toTop_comp_apply {Z : Type} [TopologicalSpace Z] {a b c : ℕ}
    (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (σ : SingSimplex Z c) :
    (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
      σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
  ext t
  change σ ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t)) =
    σ ((SimplexCategory.toTop.map (f ≫ g)) t)
  rw [SimplexCategory.toTop.map_comp]; rfl

private lemma eqToHom_toOrderHom {m n : ℕ} (h : m = n) (u : Fin (m + 1)) :
    (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom u = u.cast (congrArg (· + 1) h) := by
  subst h; rfl

private lemma delta_toOrderHom {n : ℕ} (i : Fin (n + 2)) (u : Fin (n + 1)) :
    (SimplexCategory.δ i).toOrderHom u = Fin.succAbove i u := rfl

lemma card_filter_cast {a b : ℕ} (h : a = b) (f : Fin b → Bool) (c : Bool) :
    (Finset.univ.filter fun k : Fin a => f (k.cast h) = c).card =
      (Finset.univ.filter fun k : Fin b => f k = c).card :=
  Finset.card_bij (fun k _ => k.cast h) (fun _ hk => by simpa using hk)
    (fun _ _ _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
    (fun k hk => ⟨k.cast h.symm, by simpa using hk, Fin.ext rfl⟩)

lemma shuffle2Idx_cast {a b : ℕ} (h : a = b) (f : Fin b → Bool) (c : Bool)
    (u : Fin (a + 1)) :
    shuffle2Idx (fun k : Fin a => f (k.cast h)) c u =
      shuffle2Idx f c (u.cast (congrArg (· + 1) h)) :=
  Finset.card_bij (fun k _ => k.cast h) (fun _ hk => by simpa using hk)
    (fun _ _ _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
    (fun k hk => ⟨k.cast h.symm, by simpa using hk, Fin.ext rfl⟩)

lemma sum_partition_three {α β : Type*} [AddCommMonoid β] (S : Finset α)
    (p q : α → Bool) (f : α → β) :
    ∑ x ∈ S, f x =
      (∑ x ∈ S.filter (fun x => p x = true), f x) +
      (∑ x ∈ S.filter (fun x => p x = false ∧ q x = false), f x) +
      (∑ x ∈ S.filter (fun x => p x = false ∧ q x = true), f x) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not S (fun x => p x = true) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (S.filter fun x => ¬ p x = true) (fun x => q x = false) f).symm
  rw [h1, h2, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [Bool.not_eq_true, and_assoc]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [Bool.not_eq_true, Bool.not_eq_false, and_assoc]

lemma sum_eq_zero_of_invol {α β : Type*} [DecidableEq α] [Fintype α]
    [AddCommGroup β] [Module (ZMod 2) β] (S : Finset α) (f : α → β) (inv : α → α)
    (hmem : ∀ x ∈ S, inv x ∈ S) (hinvol : ∀ x, inv (inv x) = x)
    (hne : ∀ x ∈ S, inv x ≠ x) (hval : ∀ x ∈ S, f (inv x) = f x) :
    ∑ x ∈ S, f x = 0 := by
  haveI : LinearOrder α :=
    LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let S1 := S.filter fun x => x < inv x
  let S2 := S.filter fun x => inv x < x
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hunion : S1 ∪ S2 = S := by
    ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x (inv x) with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd heq.symm (hne x hx)
      · exact Or.inr ⟨hx, hgt⟩
  have hS2 : ∑ x ∈ S2, f x = ∑ x ∈ S1, f x := by
    refine Finset.sum_bij (fun x _ => inv x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [S1, S2, Finset.mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hinvol]; exact hx.2⟩
    · intro a _ b _ hab
      have hab' : inv a = inv b := hab
      rw [← hinvol a, ← hinvol b, hab']
    · intro b hb; simp only [S1, S2, Finset.mem_filter] at hb
      exact ⟨inv b, by simp [S2, hmem b hb.1, hinvol, hb.2], hinvol b⟩
    · intro x hx; exact (hval x (Finset.mem_filter.mp hx).1).symm
  rw [← hunion, Finset.sum_union hdisj, hS2, ← two_smul (ZMod 2)]
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [htwo, zero_smul]

lemma swap_simplex_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P Q M : ℕ} (hN : P + Q = M + 1)
    (σ : SingSimplex X P) (τ : SingSimplex Y Q)
    (π : Fin (P + Q) → Bool) (hπ : IsShuffle2 P Q π) (i : Fin (M + 2)) :
    (shuffleSimplex P Q σ τ (swapAt π (i.cast (by omega))) (swapAt_isShuffle2 π hπ (i.cast (by omega)))).comp
        (SimplexCategory.toTop.map (SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))) =
      (shuffleSimplex P Q σ τ π hπ).comp
        (SimplexCategory.toTop.map (SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))) := by
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · change σ (SimplexCategory.toTop.map (shuffleProjL P Q (swapAt π (i.cast (by omega))) _) _) =
           σ (SimplexCategory.toTop.map (shuffleProjL P Q π hπ) _)
    congr 1
    have hc : SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjL P Q (swapAt π (i.cast (by omega))) (swapAt_isShuffle2 π hπ (i.cast (by omega))) =
        SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjL P Q π hπ := by
      ext u
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        delta_toOrderHom]
      rw [eqToHom_toOrderHom hN.symm]
      exact swapAt_shuffle2Idx_ne π (i.cast (by omega)) false _
        (fun hh => Fin.succAbove_ne i u (Fin.ext (by simpa using congrArg Fin.val hh)))
    simpa only [SimplexCategory.toTop.map_comp, CategoryTheory.types_comp_apply] using
      congrArg (fun f => (SimplexCategory.toTop.map f) t) hc
  · change τ (SimplexCategory.toTop.map (shuffleProjR P Q (swapAt π (i.cast (by omega))) _) _) =
           τ (SimplexCategory.toTop.map (shuffleProjR P Q π hπ) _)
    congr 1
    have hc : SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjR P Q (swapAt π (i.cast (by omega))) (swapAt_isShuffle2 π hπ (i.cast (by omega))) =
        SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjR P Q π hπ := by
      ext u
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        delta_toOrderHom]
      rw [eqToHom_toOrderHom hN.symm]
      exact swapAt_shuffle2Idx_ne π (i.cast (by omega)) true _
        (fun hh => Fin.succAbove_ne i u (Fin.ext (by simpa using congrArg Fin.val hh)))
    simpa only [SimplexCategory.toTop.map_comp, CategoryTheory.types_comp_apply] using
      congrArg (fun f => (SimplexCategory.toTop.map f) t) hc

lemma left_face_simplex_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p' q' : ℕ} (hN : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
    (hL : p' + (q' + 1) = p' + q' + 1)
    (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y (q' + 1))
    (π : Fin ((p' + 1) + (q' + 1)) → Bool) (hπ : IsShuffle2 (p' + 1) (q' + 1) π)
    (i : Fin ((p' + q' + 1) + 2))
    (hns : isSwap (fun k => π (k.cast hN.symm)) i = false)
    (hfc : faceColor (fun k => π (k.cast hN.symm)) i = false)
    (hπ' : IsShuffle2 p' (q' + 1) (fun k => deleteAt (fun k => π (k.cast hN.symm)) i (k.cast hL)))
    (hj : shuffle2Idx (fun k => π (k.cast hN.symm)) false i < p' + 2) :
    (shuffleSimplex (p' + 1) (q' + 1) σ τ π hπ).comp
        (SimplexCategory.toTop.map (SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))) =
      (shuffleSimplex p' (q' + 1)
          (σ.comp (faceMap ⟨shuffle2Idx (fun k => π (k.cast hN.symm)) false i, hj⟩)) τ
          (fun k => deleteAt (fun k => π (k.cast hN.symm)) i (k.cast hL)) hπ').comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hL.symm))) := by
  let πM : Fin ((p' + q' + 1) + 1) → Bool := fun k => π (k.cast hN.symm)
  have hF : (Finset.univ.filter fun k : Fin ((p' + q' + 1) + 1) => πM k = false).card = p' + 1 :=
    (card_filter_cast hN.symm π false).trans hπ.1
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · change σ (SimplexCategory.toTop.map (shuffleProjL (p' + 1) (q' + 1) π hπ) _) =
           σ (faceMap _ (SimplexCategory.toTop.map (shuffleProjL p' (q' + 1) _ hπ') _))
    rw [faceMap]; congr 1
    have hc : SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjL (p' + 1) (q' + 1) π hπ =
        eqToHom (congrArg SimplexCategory.mk hL.symm) ≫
          shuffleProjL p' (q' + 1) (fun k => deleteAt πM i (k.cast hL)) hπ' ≫
          SimplexCategory.δ ⟨shuffle2Idx πM false i, hj⟩ := by
      ext u
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        delta_toOrderHom]
      rw [eqToHom_toOrderHom hN.symm, eqToHom_toOrderHom hL.symm]
      have hdel_le : shuffle2Idx (deleteAt πM i) false u < p' + 1 := by
        have h1 := shuffle2Idx_le (deleteAt πM i) false u
        have h2 := deleteAt_card πM i false
        rw [hF, hfc, if_pos rfl] at h2; omega
      change shuffle2Idx π false ((Fin.succAbove i u).cast (congrArg (· + 1) hN.symm)) =
        (Fin.succAbove ⟨shuffle2Idx πM false i, hj⟩
          ⟨shuffle2Idx (fun k => deleteAt πM i (k.cast hL)) false (u.cast (congrArg (· + 1) hL.symm)), _⟩).1
      rw [← shuffle2Idx_cast hN.symm π false (Fin.succAbove i u),
          (shuffle_face_coords false πM i hns hfc hj u hdel_le).1]
      apply congrArg Fin.val; apply congrArg (Fin.succAbove _)
      exact Fin.ext (by simp [shuffle2Idx_cast hL (deleteAt πM i) false (u.cast (congrArg (· + 1) hL.symm))])
    simpa only [SimplexCategory.toTop.map_comp, CategoryTheory.types_comp_apply] using
      congrArg (fun f => (SimplexCategory.toTop.map f) t) hc
  · change τ (SimplexCategory.toTop.map (shuffleProjR (p' + 1) (q' + 1) π hπ) _) =
           τ (SimplexCategory.toTop.map (shuffleProjR p' (q' + 1) _ hπ') _)
    congr 1
    have hc : SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjR (p' + 1) (q' + 1) π hπ =
        eqToHom (congrArg SimplexCategory.mk hL.symm) ≫
          shuffleProjR p' (q' + 1) (fun k => deleteAt πM i (k.cast hL)) hπ' := by
      ext u
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        delta_toOrderHom]
      rw [eqToHom_toOrderHom hN.symm, eqToHom_toOrderHom hL.symm]
      have hdel_le : shuffle2Idx (deleteAt πM i) false u < p' + 1 := by
        have h1 := shuffle2Idx_le (deleteAt πM i) false u
        have h2 := deleteAt_card πM i false
        rw [hF, hfc, if_pos rfl] at h2; omega
      have h2 := (shuffle_face_coords false πM i hns hfc hj u hdel_le).2
      simp only [Bool.not_false] at h2
      change shuffle2Idx π true ((Fin.succAbove i u).cast (congrArg (· + 1) hN.symm)) =
        shuffle2Idx (fun k => deleteAt πM i (k.cast hL)) true (u.cast (congrArg (· + 1) hL.symm))
      rw [← shuffle2Idx_cast hN.symm π true (Fin.succAbove i u), h2,
          shuffle2Idx_cast hL (deleteAt πM i) true (u.cast (congrArg (· + 1) hL.symm))]
      rfl
    simpa only [SimplexCategory.toTop.map_comp, CategoryTheory.types_comp_apply] using
      congrArg (fun f => (SimplexCategory.toTop.map f) t) hc

lemma right_face_simplex_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p' q' : ℕ} (hN : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
    (hR : (p' + 1) + q' = p' + q' + 1)
    (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y (q' + 1))
    (π : Fin ((p' + 1) + (q' + 1)) → Bool) (hπ : IsShuffle2 (p' + 1) (q' + 1) π)
    (i : Fin ((p' + q' + 1) + 2))
    (hns : isSwap (fun k => π (k.cast hN.symm)) i = false)
    (hfc : faceColor (fun k => π (k.cast hN.symm)) i = true)
    (hπ' : IsShuffle2 (p' + 1) q' (fun k => deleteAt (fun k => π (k.cast hN.symm)) i (k.cast hR)))
    (hj : shuffle2Idx (fun k => π (k.cast hN.symm)) true i < q' + 2) :
    (shuffleSimplex (p' + 1) (q' + 1) σ τ π hπ).comp
        (SimplexCategory.toTop.map (SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm))) =
      (shuffleSimplex (p' + 1) q' σ
          (τ.comp (faceMap ⟨shuffle2Idx (fun k => π (k.cast hN.symm)) true i, hj⟩))
          (fun k => deleteAt (fun k => π (k.cast hN.symm)) i (k.cast hR)) hπ').comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hR.symm))) := by
  let πM : Fin ((p' + q' + 1) + 1) → Bool := fun k => π (k.cast hN.symm)
  have hT : (Finset.univ.filter fun k : Fin ((p' + q' + 1) + 1) => πM k = true).card = q' + 1 :=
    (card_filter_cast hN.symm π true).trans hπ.2
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · change σ (SimplexCategory.toTop.map (shuffleProjL (p' + 1) (q' + 1) π hπ) _) =
           σ (SimplexCategory.toTop.map (shuffleProjL (p' + 1) q' _ hπ') _)
    congr 1
    have hc : SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjL (p' + 1) (q' + 1) π hπ =
        eqToHom (congrArg SimplexCategory.mk hR.symm) ≫
          shuffleProjL (p' + 1) q' (fun k => deleteAt πM i (k.cast hR)) hπ' := by
      ext u
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        delta_toOrderHom]
      rw [eqToHom_toOrderHom hN.symm, eqToHom_toOrderHom hR.symm]
      have hdel_le : shuffle2Idx (deleteAt πM i) true u < q' + 1 := by
        have h1 := shuffle2Idx_le (deleteAt πM i) true u
        have h2 := deleteAt_card πM i true
        rw [hT, hfc, if_pos rfl] at h2; omega
      have h2 := (shuffle_face_coords true πM i hns hfc hj u hdel_le).2
      simp only [Bool.not_true] at h2
      change shuffle2Idx π false ((Fin.succAbove i u).cast (congrArg (· + 1) hN.symm)) =
        shuffle2Idx (fun k => deleteAt πM i (k.cast hR)) false (u.cast (congrArg (· + 1) hR.symm))
      rw [← shuffle2Idx_cast hN.symm π false (Fin.succAbove i u), h2,
          shuffle2Idx_cast hR (deleteAt πM i) false (u.cast (congrArg (· + 1) hR.symm))]
      rfl
    simpa only [SimplexCategory.toTop.map_comp, CategoryTheory.types_comp_apply] using
      congrArg (fun f => (SimplexCategory.toTop.map f) t) hc
  · change τ (SimplexCategory.toTop.map (shuffleProjR (p' + 1) (q' + 1) π hπ) _) =
           τ (faceMap _ (SimplexCategory.toTop.map (shuffleProjR (p' + 1) q' _ hπ') _))
    rw [faceMap]; congr 1
    have hc : SimplexCategory.δ i ≫ eqToHom (congrArg SimplexCategory.mk hN.symm) ≫
          shuffleProjR (p' + 1) (q' + 1) π hπ =
        eqToHom (congrArg SimplexCategory.mk hR.symm) ≫
          shuffleProjR (p' + 1) q' (fun k => deleteAt πM i (k.cast hR)) hπ' ≫
          SimplexCategory.δ ⟨shuffle2Idx πM true i, hj⟩ := by
      ext u
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        delta_toOrderHom]
      rw [eqToHom_toOrderHom hN.symm, eqToHom_toOrderHom hR.symm]
      have hdel_le : shuffle2Idx (deleteAt πM i) true u < q' + 1 := by
        have h1 := shuffle2Idx_le (deleteAt πM i) true u
        have h2 := deleteAt_card πM i true
        rw [hT, hfc, if_pos rfl] at h2; omega
      change shuffle2Idx π true ((Fin.succAbove i u).cast (congrArg (· + 1) hN.symm)) =
        (Fin.succAbove ⟨shuffle2Idx πM true i, hj⟩
          ⟨shuffle2Idx (fun k => deleteAt πM i (k.cast hR)) true (u.cast (congrArg (· + 1) hR.symm)), _⟩).1
      rw [← shuffle2Idx_cast hN.symm π true (Fin.succAbove i u),
          (shuffle_face_coords true πM i hns hfc hj u hdel_le).1]
      apply congrArg Fin.val; apply congrArg (Fin.succAbove _)
      exact Fin.ext (by simpa using (shuffle2Idx_cast hR (deleteAt πM i) true (u.cast (congrArg (· + 1) hR.symm))).symm)
    simpa only [SimplexCategory.toTop.map_comp, CategoryTheory.types_comp_apply] using
      congrArg (fun f => (SimplexCategory.toTop.map f) t) hc

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundaryHelpers
