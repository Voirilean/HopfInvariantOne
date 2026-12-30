import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.FaceBijection

/-!
# Chain-Map Property of the Eilenberg–Zilber Shuffle Product

Proves `boundary_ezShuffle_eq_zero`: `ezShuffle (p + 1) (q + 1)` sends mod 2 singular cycles
to mod 2 singular cycles via the 3-way partition of boundary faces into cancelling interior
corners, left-boundary (`false`) faces, and right-boundary (`true`) faces.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision

private noncomputable local instance instFintypeShuf (p q : ℕ) : Fintype (Shuf p q) :=
  @Subtype.fintype _ (IsShuf p q) (fun _ => Classical.propDecidable _) _

private lemma eqToHom_toOrderHom {m n : ℕ} (h : m = n) (x : Fin (m + 1)) :
    (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom x = x.cast (congrArg (· + 1) h) := by
  subst h; rfl

private lemma cast_chain_sum {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n)
    {ι : Type*} (s : Finset ι) (F : ι → SingChain Z m) :
    (h ▸ ∑ a ∈ s, F a : SingChain Z n) = ∑ a ∈ s, (h ▸ F a : SingChain Z n) := by
  subst h; rfl

private lemma cast_chain_single {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n)
    (γ : SingSimplex Z m) :
    (h ▸ Finsupp.single γ (1 : ZMod 2) : SingChain Z n) =
      Finsupp.single (γ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h.symm))))
        (1 : ZMod 2) := by
  subst h
  apply congrArg (fun f => Finsupp.single f (1 : ZMod 2))
  ext t
  exact congrArg γ (by
    change t = (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk m))) t
    rw [SimplexCategory.toTop.map_id]; rfl)

private lemma isShuf_of_true_card {p q : ℕ} {π : Fin (p + q) → Bool}
    (h : (Finset.univ.filter (fun k => π k = true)).card = q) : IsShuf p q π := by
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin (p + q)))) (p := fun k => π k = true)
  have hneg : Finset.univ.filter (fun k : Fin (p + q) => ¬ π k = true) =
      Finset.univ.filter (fun k : Fin (p + q) => π k = false) := by ext k; simp
  rw [hneg, h, Finset.card_univ, Fintype.card_fin] at hpart; unfold IsShuf; omega

private def cornerInv (p q : ℕ)
    (x : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1)) :
    Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) :=
  if h : isCorner x.1.1 x.2 then
    let h1 := h.choose_spec.choose
    let e : Equiv.Perm (Fin ((p + 1) + (q + 1))) := Equiv.swap ⟨x.2.1 - 1, by omega⟩ ⟨x.2.1, h1⟩
    (⟨x.1.1 ∘ e, by
      unfold IsShuf
      trans (Finset.univ.filter (fun k => x.1.1 k = false)).card
      · exact Finset.card_bij (fun k _ => e k) (fun k hk => by simpa using hk)
          (fun _ _ _ _ h => e.injective h) (fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩)
      · exact x.1.2⟩, x.2)
  else x

private lemma cornerInv_fst (p q : ℕ)
    (y : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1))
    (hy : isCorner y.1.1 y.2) (k : Fin ((p + 1) + (q + 1))) :
    (cornerInv p q y).1.1 k =
      y.1.1 (Equiv.swap ⟨y.2.1 - 1, by rcases hy with ⟨_, h1, _⟩; omega⟩
        ⟨y.2.1, hy.choose_spec.choose⟩ k) := by
  unfold cornerInv; rw [dif_pos hy]; rfl

private lemma corner_sum_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    ∑ x ∈ Finset.univ.filter (fun x : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) =>
      isCorner x.1.1 x.2),
      Finsupp.single ((shufSimplex σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2) = 0 := by
  let S_corner := Finset.univ.filter
    (fun x : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) => isCorner x.1.1 x.2)
  let term : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) → SingChain (X × Y) ((p + 1) + q) :=
    fun x => Finsupp.single ((shufSimplex σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)
  refine sum_eq_zero_of_invol S_corner (cornerInv p q) term ?_ ?_ ?_ ?_
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    simp only [cornerInv, dif_pos hc, S_corner, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc with ⟨h0, h1, hne⟩
    refine ⟨h0, h1, ?_⟩
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hne.symm
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    have hc' : isCorner (cornerInv p q x).1.1 (cornerInv p q x).2 := by
      simp only [cornerInv, dif_pos hc]
      rcases hc with ⟨h0, h1, hne⟩
      exact ⟨h0, h1, by simp [hne.symm]⟩
    have h1 : (cornerInv p q x).2 = x.2 := by simp only [cornerInv, dif_pos hc]
    refine Prod.ext (Subtype.ext ?_) (by rw [cornerInv, dif_pos hc']; exact h1)
    funext k
    rw [cornerInv_fst p q (cornerInv p q x) hc' k]
    have hswap : Equiv.swap
        (⟨(cornerInv p q x).2.1 - 1, by rcases hc' with ⟨_, h1, _⟩; omega⟩ : Fin ((p + 1) + (q + 1)))
        ⟨(cornerInv p q x).2.1, hc'.choose_spec.choose⟩ =
        Equiv.swap ⟨x.2.1 - 1, by rcases hc with ⟨_, h1, _⟩; omega⟩ ⟨x.2.1, hc.choose_spec.choose⟩ := by
      congr 1 <;> exact Fin.ext (by dsimp only; rw [h1])
    rw [hswap, cornerInv_fst p q x hc]
    have hinv := Equiv.apply_symm_apply
      (Equiv.swap (⟨x.2.1 - 1, by rcases hc with ⟨_, h1, _⟩; omega⟩ : Fin ((p + 1) + (q + 1)))
        ⟨x.2.1, hc.choose_spec.choose⟩) k
    rw [Equiv.symm_swap] at hinv
    exact congrArg x.1.1 hinv
  · intro x hx heq
    have hc := (Finset.mem_filter.mp hx).2
    have hfun := congrArg (fun z => z.1.1 ⟨x.2.1 - 1, by rcases hc with ⟨_, h1, _⟩; omega⟩) heq
    simp only [cornerInv, dif_pos hc] at hfun
    rcases hc with ⟨h0, h1, hne⟩
    simp only [Function.comp_apply, Equiv.swap_apply_left] at hfun
    exact hne hfun.symm
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    simp only [cornerInv, dif_pos hc, term]
    apply congrArg (fun f => Finsupp.single f (1 : ZMod 2))
    rcases hc with ⟨h0, h1, _⟩
    let e : Equiv.Perm (Fin ((p + 1) + (q + 1))) := Equiv.swap ⟨x.2.1 - 1, by omega⟩ ⟨x.2.1, h1⟩
    have hπe : IsShuf (p + 1) (q + 1) (x.1.1 ∘ e) := by
      unfold IsShuf
      trans (Finset.univ.filter (fun k => x.1.1 k = false)).card
      · exact Finset.card_bij (fun k _ => e k) (fun k hk => by simpa using hk)
          (fun _ _ _ _ h => e.injective h) (fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩)
      · exact x.1.2
    have hp0 : SimplexCategory.δ x.2 ≫ proj0 (p := p + 1) (q := q + 1) (x.1.1 ∘ e) hπe =
        SimplexCategory.δ x.2 ≫ proj0 (p := p + 1) (q := q + 1) x.1.1 x.1.2 := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext m; apply Fin.ext
      exact swap_shIdx x.1.1 x.2 h0 h1 false (x.2.succAbove m) (Fin.succAbove_ne x.2 m)
    have hp1 : SimplexCategory.δ x.2 ≫ proj1 (p := p + 1) (q := q + 1) (x.1.1 ∘ e) hπe =
        SimplexCategory.δ x.2 ≫ proj1 (p := p + 1) (q := q + 1) x.1.1 x.1.2 := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext m; apply Fin.ext
      exact swap_shIdx x.1.1 x.2 h0 h1 true (x.2.succAbove m) (Fin.succAbove_ne x.2 m)
    ext t
    · exact congrArg σ (by
        have hL := toTop_map_comp_apply (SimplexCategory.δ x.2) (proj0 (p := p + 1) (q := q + 1) (x.1.1 ∘ e) hπe) t
        have hR := toTop_map_comp_apply (SimplexCategory.δ x.2) (proj0 (p := p + 1) (q := q + 1) x.1.1 x.1.2) t
        exact hL.trans ((congrFun (congrArg (fun f => (SimplexCategory.toTop.map f : _ → _)) hp0) t).trans hR.symm))
    · exact congrArg τ (by
        have hL := toTop_map_comp_apply (SimplexCategory.δ x.2) (proj1 (p := p + 1) (q := q + 1) (x.1.1 ∘ e) hπe) t
        have hR := toTop_map_comp_apply (SimplexCategory.δ x.2) (proj1 (p := p + 1) (q := q + 1) x.1.1 x.1.2) t
        exact hL.trans ((congrFun (congrArg (fun f => (SimplexCategory.toTop.map f : _ → _)) hp1) t).trans hR.symm))

private lemma shIdx_comp_finCongr {p q : ℕ} (c : Bool) (π : Fin ((p + (q + 1)) + 1) → Bool)
    (i : Fin ((p + (q + 1)) + 2)) (m : Fin (((p + 1) + q) + 1)) :
    let eCast : Fin ((p + 1) + (q + 1)) ≃ Fin ((p + (q + 1)) + 1) := finCongr (by omega)
    let eCast1 : Fin (((p + 1) + (q + 1)) + 1) ≃ Fin ((p + (q + 1)) + 2) := finCongr (by omega)
    shIdx (π ∘ eCast) c ((eCast1.symm i).succAbove m) =
      shIdx π c (i.succAbove (m.cast (by omega))) := by
  intro eCast eCast1
  have h1 : ((eCast1.symm i).succAbove m).1 = (i.succAbove (m.cast (by omega))).1 := by
    by_cases hlt : m.1 < i.1
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [eCast1] using hlt)),
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hlt))]; rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [eCast1]; omega)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; rfl
  unfold shIdx
  refine Finset.card_bij (fun k _ => eCast k) ?_ (fun _ _ _ _ h => eCast.injective h) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact ⟨by simpa [eCast, h1] using hk.1, hk.2⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨eCast.symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact ⟨by simpa [eCast, h1] using hy.1, hy.2⟩

private lemma false_face_sum_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    ∑ x ∈ Finset.univ.filter (fun x : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) =>
      isFaceOf false x.1.1 x.2),
      Finsupp.single ((shufSimplex σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2) =
    ((by omega : p + (q + 1) = (p + 1) + q) ▸
      ezShuffle p (q + 1) (boundary X p (Finsupp.single σ 1)) (Finsupp.single τ 1) :
      SingChain (X × Y) ((p + 1) + q)) := by
  have heq_deg : p + (q + 1) = (p + 1) + q := by omega
  have hrhs : (heq_deg ▸ ezShuffle p (q + 1) (boundary X p (Finsupp.single σ 1)) (Finsupp.single τ 1) :
      SingChain (X × Y) ((p + 1) + q)) =
      ∑ q' : Shuf p (q + 1) × Fin (p + 2),
        Finsupp.single ((shufSimplex (σ.comp (faceMap q'.2)) τ q'.1.1 q'.1.2).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_deg.symm)))) (1 : ZMod 2) := by
    rw [boundary_single, map_sum, LinearMap.sum_apply, cast_chain_sum heq_deg]
    simp_rw [ezShuffle_single, ezSimplex, cast_chain_sum heq_deg, cast_chain_single heq_deg]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [hrhs]
  let eCast : Fin ((p + 1) + (q + 1)) ≃ Fin ((p + (q + 1)) + 1) := finCongr (by omega)
  let eCast1 : Fin (((p + 1) + (q + 1)) + 1) ≃ Fin ((p + (q + 1)) + 2) := finCongr (by omega)
  have hfalse := face_sum_eq (N := p + (q + 1)) (k := p) false
    (f := fun π hπ i =>
      Finsupp.single ((shufSimplex σ τ (π ∘ eCast) (by
        unfold IsShuf
        trans (Finset.univ.filter (fun k => π k = false)).card
        · exact Finset.card_bij (fun k _ => eCast k) (fun k hk => by simpa using hk)
            (fun _ _ _ _ h => eCast.injective h) (fun j hj => ⟨eCast.symm j, by simpa using hj, by simp⟩)
        · exact hπ)).comp
        (faceMap (eCast1.symm i))) (1 : ZMod 2))
    (g := fun π' hπ' j =>
      Finsupp.single ((shufSimplex (σ.comp (faceMap j)) τ π' hπ').comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_deg.symm)))) (1 : ZMod 2))
    (by
      intro π hπ i hf hπ'
      apply congrArg (fun f => Finsupp.single f (1 : ZMod 2))
      let π_orig := π ∘ eCast
      have hπ_orig : IsShuf (p + 1) (q + 1) π_orig := by
        unfold IsShuf
        trans (Finset.univ.filter (fun k => π k = false)).card
        · exact Finset.card_bij (fun k _ => eCast k) (fun k hk => by simpa using hk)
            (fun _ _ _ _ h => eCast.injective h) (fun j hj => ⟨eCast.symm j, by simpa using hj, by simp⟩)
        · exact hπ
      let j : Fin (p + 2) := ⟨shIdx π false i, by have := shIdx_le_total π false i; rw [hπ] at this; omega⟩
      have hp0 : SimplexCategory.δ (eCast1.symm i) ≫ proj0 (p := p + 1) (q := q + 1) π_orig hπ_orig =
          eqToHom (congrArg SimplexCategory.mk heq_deg.symm) ≫
            proj0 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ' ≫ SimplexCategory.δ j := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext m; apply Fin.ext
        change shIdx π_orig false ((eCast1.symm i).succAbove m) =
          (j.succAbove ⟨shIdx (fun x => π ((delStep i).succAbove x)) false
            ((eqToHom (congrArg SimplexCategory.mk heq_deg.symm)).toOrderHom m), _⟩).1
        rw [shIdx_comp_finCongr false π i m, eqToHom_toOrderHom heq_deg.symm m]
        rw [← shIdx_delStep_eq hf (m.cast (congrArg (· + 1) heq_deg.symm))]
        by_cases hlt : shIdx (fun x => π ((delStep i).succAbove x)) false (m.cast (congrArg (· + 1) heq_deg.symm)) < j.1
        · rw [if_pos hlt, Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr (by rw [Fin.coe_castSucc]; exact hlt))]; rfl
        · rw [if_neg hlt, Fin.succAbove_of_le_castSucc j _ (Fin.le_def.mpr (by simp only [Fin.coe_castSucc]; omega))]; rfl
      have hp1 : SimplexCategory.δ (eCast1.symm i) ≫ proj1 (p := p + 1) (q := q + 1) π_orig hπ_orig =
          eqToHom (congrArg SimplexCategory.mk heq_deg.symm) ≫
            proj1 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ' := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext m; apply Fin.ext
        change shIdx π_orig true ((eCast1.symm i).succAbove m) =
          shIdx (fun x => π ((delStep i).succAbove x)) true
            ((eqToHom (congrArg SimplexCategory.mk heq_deg.symm)).toOrderHom m)
        rw [shIdx_comp_finCongr true π i m, eqToHom_toOrderHom heq_deg.symm m]
        exact (shIdx_delStep_ne Bool.false_ne_true hf (m.cast (congrArg (· + 1) heq_deg.symm))).symm
      ext t
      · exact congrArg σ (by
          have hL := toTop_map_comp_apply (SimplexCategory.δ (eCast1.symm i))
            (proj0 (p := p + 1) (q := q + 1) π_orig hπ_orig) t
          have hR1 := toTop_map_comp_apply (eqToHom (congrArg SimplexCategory.mk heq_deg.symm))
            (proj0 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ') t
          have hR2 := toTop_map_comp_apply
            (eqToHom (congrArg SimplexCategory.mk heq_deg.symm) ≫
              proj0 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ')
            (SimplexCategory.δ j) t
          have hR : SimplexCategory.toTop.map (SimplexCategory.δ j)
              (SimplexCategory.toTop.map (proj0 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ')
                (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_deg.symm)) t)) =
              SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_deg.symm) ≫
                proj0 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ' ≫
                SimplexCategory.δ j) t := by
            rw [hR1, hR2, Category.assoc]
          exact hL.trans ((congrFun (congrArg (fun f => (SimplexCategory.toTop.map f : _ → _)) hp0) t).trans hR.symm))
      · exact congrArg τ (by
          have hL := toTop_map_comp_apply (SimplexCategory.δ (eCast1.symm i))
            (proj1 (p := p + 1) (q := q + 1) π_orig hπ_orig) t
          have hR := toTop_map_comp_apply (eqToHom (congrArg SimplexCategory.mk heq_deg.symm))
            (proj1 (p := p) (q := q + 1) (fun x => π ((delStep i).succAbove x)) hπ') t
          exact hL.trans ((congrFun (congrArg (fun f => (SimplexCategory.toTop.map f : _ → _)) hp1) t).trans hR.symm)))
  trans (∑ q' : { π' : Fin (p + (q + 1)) → Bool //
      (Finset.univ.filter (fun x => π' x = false)).card = p } × Fin (p + 2),
    Finsupp.single ((shufSimplex (σ.comp (faceMap q'.2)) τ q'.1.1 q'.1.2).comp
      (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_deg.symm)))) (1 : ZMod 2))
  · rw [← hfalse]
    refine Finset.sum_bij (fun x _ =>
      (⟨x.1.1 ∘ eCast.symm, by
        trans (Finset.univ.filter (fun k => x.1.1 k = false)).card
        · exact Finset.card_bij (fun k _ => eCast.symm k) (fun k hk => by simpa using hk)
            (fun _ _ _ _ h => eCast.symm.injective h) (fun j hj => ⟨eCast j, by simpa using hj, by simp⟩)
        · exact x.1.2⟩,
       eCast1 x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, h0, hc⟩ | ⟨_, hN, hc⟩ | ⟨h0, h1, hc1, hc2⟩
      · left; exact ⟨by omega, by simpa [eCast1] using h0, by simpa [eCast] using hc⟩
      · right; left; refine ⟨by omega, by simp [eCast1]; omega, ?_⟩
        have hidx : eCast.symm ⟨p + (q + 1) + 1 - 1, by omega⟩ = ⟨(p + 1) + (q + 1) - 1, by omega⟩ :=
          Fin.ext (by simp [eCast]; omega)
        simpa only [Function.comp_apply, hidx] using hc
      · right; right; exact ⟨by simpa [eCast1] using h0, by simp [eCast1]; omega,
          by convert hc1 using 2, by convert hc2 using 2⟩
    · intro x₁ _ x₂ _ h
      refine Prod.ext (Subtype.ext ?_) (eCast1.injective (congrArg (fun z => z.2) h))
      funext k; simpa using congrFun (congrArg (fun z => z.1.1) h) (eCast k)
    · intro y hy
      refine ⟨(⟨y.1.1 ∘ eCast, by
        unfold IsShuf
        trans (Finset.univ.filter (fun k => y.1.1 k = false)).card
        · exact Finset.card_bij (fun k _ => eCast k) (fun k hk => by simpa using hk)
            (fun _ _ _ _ h => eCast.injective h) (fun j hj => ⟨eCast.symm j, by simpa using hj, by simp⟩)
        · exact y.1.2⟩,
        eCast1.symm y.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨_, h0, hc⟩ | ⟨_, hN, hc⟩ | ⟨h0, h1, hc1, hc2⟩
        · left; exact ⟨by omega, by simpa [eCast1] using h0, by simpa [eCast] using hc⟩
        · right; left; refine ⟨by omega, by simp [eCast1]; omega, ?_⟩
          have hidx : eCast ⟨(p + 1) + (q + 1) - 1, by omega⟩ = ⟨p + (q + 1) + 1 - 1, by omega⟩ :=
            Fin.ext (by simp [eCast]; omega)
          simpa only [Function.comp_apply, hidx] using hc
        · right; right; exact ⟨by simpa [eCast1] using h0, by simp [eCast1]; omega,
            by convert hc1 using 2, by convert hc2 using 2⟩
      · refine Prod.ext (Subtype.ext ?_) (by simp)
        funext k; simp
    · intro x _
      have hfun : (x.1.1 ∘ eCast.symm) ∘ eCast = x.1.1 := by funext k; simp
      simp only [Equiv.symm_apply_apply]
      congr 2
  · refine Finset.sum_bij (fun q' _ => (⟨q'.1.1, q'.1.2⟩, q'.2))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h)) (congrArg (fun z => z.2) h))
      (fun q' _ => ⟨(⟨q'.1.1, q'.1.2⟩, q'.2), Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

private lemma true_face_sum_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    ∑ x ∈ Finset.univ.filter (fun x : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) =>
      isFaceOf true x.1.1 x.2),
      Finsupp.single ((shufSimplex σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2) =
    ezShuffle (p + 1) q (Finsupp.single σ 1) (boundary Y q (Finsupp.single τ 1)) := by
  rw [boundary_single, map_sum]
  simp_rw [ezShuffle_single, ezSimplex]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have htrue := face_sum_eq (N := (p + 1) + q) (k := q) true
    (f := fun π hπ i =>
      Finsupp.single ((shufSimplex σ τ π (isShuf_of_true_card (p := p + 1) (q := q + 1) hπ)).comp (faceMap i)) (1 : ZMod 2))
    (g := fun π' hπ' j =>
      Finsupp.single (shufSimplex σ (τ.comp (faceMap j)) π' (isShuf_of_true_card (p := p + 1) (q := q) hπ')) (1 : ZMod 2))
    (by
      intro π hπ i hf hπ'
      apply congrArg (fun f => Finsupp.single f (1 : ZMod 2))
      let j : Fin (q + 2) := ⟨shIdx π true i, by have := shIdx_le_total π true i; rw [hπ] at this; omega⟩
      have hp0 : SimplexCategory.δ i ≫ proj0 (p := p + 1) (q := q + 1) π (isShuf_of_true_card (p := p + 1) (q := q + 1) hπ) =
          proj0 (p := p + 1) (q := q) (fun x => π ((delStep i).succAbove x)) (isShuf_of_true_card (p := p + 1) (q := q) hπ') := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext m; apply Fin.ext
        exact (shIdx_delStep_ne Bool.false_ne_true.symm hf m).symm
      have hp1 : SimplexCategory.δ i ≫ proj1 (p := p + 1) (q := q + 1) π (isShuf_of_true_card (p := p + 1) (q := q + 1) hπ) =
          proj1 (p := p + 1) (q := q) (fun x => π ((delStep i).succAbove x)) (isShuf_of_true_card (p := p + 1) (q := q) hπ') ≫ SimplexCategory.δ j := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext m; apply Fin.ext
        change shIdx π true (i.succAbove m) =
          (j.succAbove ⟨shIdx (fun x => π ((delStep i).succAbove x)) true m, _⟩).1
        rw [← shIdx_delStep_eq hf m]
        by_cases hlt : shIdx (fun x => π ((delStep i).succAbove x)) true m < j.1
        · rw [if_pos hlt, Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr (by rw [Fin.coe_castSucc]; exact hlt))]; rfl
        · rw [if_neg hlt, Fin.succAbove_of_le_castSucc j _ (Fin.le_def.mpr (by simp only [Fin.coe_castSucc]; omega))]; rfl
      ext t
      · exact congrArg σ (by
          have hL := toTop_map_comp_apply (SimplexCategory.δ i)
            (proj0 (p := p + 1) (q := q + 1) π (isShuf_of_true_card (p := p + 1) (q := q + 1) hπ)) t
          exact hL.trans (congrFun (congrArg (fun f => (SimplexCategory.toTop.map f : _ → _)) hp0) t))
      · exact congrArg τ (by
          have hL := toTop_map_comp_apply (SimplexCategory.δ i)
            (proj1 (p := p + 1) (q := q + 1) π (isShuf_of_true_card (p := p + 1) (q := q + 1) hπ)) t
          have hR := toTop_map_comp_apply
            (proj1 (p := p + 1) (q := q) (fun x => π ((delStep i).succAbove x))
              (isShuf_of_true_card (p := p + 1) (q := q) hπ'))
            (SimplexCategory.δ j) t
          exact hL.trans ((congrFun (congrArg (fun f => (SimplexCategory.toTop.map f : _ → _)) hp1) t).trans hR.symm)))
  trans (∑ q' : { π' : Fin ((p + 1) + q) → Bool //
      (Finset.univ.filter (fun x => π' x = true)).card = q } × Fin (q + 2),
    Finsupp.single (shufSimplex σ (τ.comp (faceMap q'.2)) q'.1.1 (isShuf_of_true_card (p := p + 1) (q := q) q'.1.2)) (1 : ZMod 2))
  · rw [← htrue]
    refine Finset.sum_bij (fun x _ => (⟨x.1.1, isShuf_true_card x.1.2⟩, x.2))
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h)) (congrArg (fun z => z.2) h))
      (fun y hy => ⟨(⟨y.1.1, isShuf_of_true_card (p := p + 1) (q := q + 1) y.1.2⟩, y.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.sum_bij (fun q' _ => (⟨q'.1.1, isShuf_of_true_card (p := p + 1) (q := q) q'.1.2⟩, q'.2))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h)) (congrArg (fun z => z.2) h))
      (fun q' _ => ⟨(⟨q'.1.1, isShuf_true_card q'.1.2⟩, q'.2), Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

private lemma boundary_ezSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X (p + 1)) (τ : SingSimplex Y (q + 1)) :
    boundary (X × Y) ((p + 1) + q) (ezSimplex (p + 1) (q + 1) σ τ) =
      ((by omega : p + (q + 1) = (p + 1) + q) ▸
        ezShuffle p (q + 1) (boundary X p (Finsupp.single σ 1)) (Finsupp.single τ 1) :
        SingChain (X × Y) ((p + 1) + q)) +
      ezShuffle (p + 1) q (Finsupp.single σ 1) (boundary Y q (Finsupp.single τ 1)) := by
  unfold ezSimplex
  rw [map_sum]
  simp_rw [boundary_single]
  rw [← Fintype.sum_prod_type']
  let S_all : Finset (Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1)) := Finset.univ
  let S_corner := S_all.filter (fun x => isCorner x.1.1 x.2)
  let S_false := S_all.filter (fun x => isFaceOf false x.1.1 x.2)
  let S_true := S_all.filter (fun x => isFaceOf true x.1.1 x.2)
  let term : Shuf (p + 1) (q + 1) × Fin (((p + 1) + (q + 1)) + 1) → SingChain (X × Y) ((p + 1) + q) :=
    fun x => Finsupp.single ((shufSimplex σ τ x.1.1 x.1.2).comp (faceMap x.2)) (1 : ZMod 2)
  have hpart : ∑ x ∈ S_all, term x =
      ∑ x ∈ S_corner, term x + ∑ x ∈ S_false, term x + ∑ x ∈ S_true, term x := by
    have hdisj1 : Disjoint S_corner S_false := by
      rw [Finset.disjoint_left]; intro ⟨π, i⟩ hc hf
      rcases (Finset.mem_filter.mp hc).2 with ⟨h0, h1, hne⟩
      rcases (Finset.mem_filter.mp hf).2 with ⟨_, h0', _⟩ | ⟨_, hN', _⟩ | ⟨_, _, hf1, hf2⟩
      · omega
      · omega
      · exact hne (hf1.trans hf2.symm)
    have hdisj2 : Disjoint (S_corner ∪ S_false) S_true := by
      rw [Finset.disjoint_left]; intro ⟨π, i⟩ hcf ht
      rcases Finset.mem_union.mp hcf with hc | hf
      · rcases (Finset.mem_filter.mp hc).2 with ⟨h0, h1, hne⟩
        rcases (Finset.mem_filter.mp ht).2 with ⟨_, h0', _⟩ | ⟨_, hN', _⟩ | ⟨_, _, ht1, ht2⟩
        · omega
        · omega
        · exact hne (ht1.trans ht2.symm)
      · rcases (Finset.mem_filter.mp hf).2 with ⟨_, h0, hf0⟩ | ⟨_, hN, hfN⟩ | ⟨h0, h1, hf1, _⟩
        · rcases (Finset.mem_filter.mp ht).2 with ⟨_, _, ht0⟩ | ⟨_, hN', _⟩ | ⟨h0', _, _, _⟩
          · exact Bool.false_ne_true (hf0.symm.trans ht0)
          · omega
          · omega
        · rcases (Finset.mem_filter.mp ht).2 with ⟨_, h0', _⟩ | ⟨_, _, htN⟩ | ⟨_, h1', _, _⟩
          · omega
          · exact Bool.false_ne_true (hfN.symm.trans htN)
          · omega
        · rcases (Finset.mem_filter.mp ht).2 with ⟨_, h0', _⟩ | ⟨_, hN', _⟩ | ⟨_, _, ht1, _⟩
          · omega
          · omega
          · exact Bool.false_ne_true (hf1.symm.trans ht1)
    have hunion : S_corner ∪ S_false ∪ S_true = S_all := by
      ext ⟨π, i⟩
      simp only [Finset.mem_union, S_corner, S_false, S_true, S_all, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases h0 : i.1 = 0
      · cases hpi : π.1 ⟨0, by omega⟩
        · left; right; exact Or.inl ⟨by omega, h0, hpi⟩
        · right; exact Or.inl ⟨by omega, h0, hpi⟩
      · by_cases hN : i.1 = (p + 1) + (q + 1)
        · cases hpi : π.1 ⟨(p + 1) + (q + 1) - 1, by omega⟩
          · left; right; exact Or.inr (Or.inl ⟨by omega, hN, hpi⟩)
          · right; exact Or.inr (Or.inl ⟨by omega, hN, hpi⟩)
        · cases h1 : π.1 ⟨i.1 - 1, by omega⟩ <;> cases h2 : π.1 ⟨i.1, by omega⟩
          · left; right; exact Or.inr (Or.inr ⟨by omega, by omega, h1, h2⟩)
          · left; left; exact ⟨by omega, by omega, by rw [h1, h2]; decide⟩
          · left; left; exact ⟨by omega, by omega, by rw [h1, h2]; decide⟩
          · right; exact Or.inr (Or.inr ⟨by omega, by omega, h1, h2⟩)
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  change ∑ x ∈ S_all, term x = _
  rw [hpart, corner_sum_eq_zero, zero_add, false_face_sum_eq, true_face_sum_eq,
    boundary_single, boundary_single]

theorem boundary_ezShuffle_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} {c : SingChain X (p + 1)} {d : SingChain Y (q + 1)}
    (hc : boundary X p c = 0) (hd : boundary Y q d = 0) :
    boundary (X × Y) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) c d) = 0 := by
  have hcast_zero : ∀ {m n : ℕ} (h : m = n),
      (h ▸ (0 : SingChain (X × Y) m) : SingChain (X × Y) n) = 0 := by
    intro m n h; subst h; rfl
  have hcast_add : ∀ {m n : ℕ} (h : m = n) (u v : SingChain (X × Y) m),
      (h ▸ (u + v) : SingChain (X × Y) n) = (h ▸ u) + (h ▸ v) := by
    intro m n h u v; subst h; rfl
  have hcast_smul : ∀ {m n : ℕ} (h : m = n) (r : ZMod 2) (u : SingChain (X × Y) m),
      (h ▸ (r • u) : SingChain (X × Y) n) = r • (h ▸ u) := by
    intro m n h r u; subst h; rfl
  have hleib : ∀ (c : SingChain X (p + 1)) (d : SingChain Y (q + 1)),
      boundary (X × Y) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) c d) =
        ((by omega : p + (q + 1) = (p + 1) + q) ▸
          ezShuffle p (q + 1) (boundary X p c) d : SingChain (X × Y) ((p + 1) + q)) +
        ezShuffle (p + 1) q c (boundary Y q d) := by
    intro c d
    induction c using Finsupp.induction_linear with
    | h0 => simp [hcast_zero]
    | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂, hcast_add]; abel
    | hsingle σ r =>
      induction d using Finsupp.induction_linear with
      | h0 => simp [hcast_zero]
      | hadd d₁ d₂ h₁ h₂ => simp [h₁, h₂, hcast_add]; abel
      | hsingle τ s =>
        have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp [Finsupp.smul_single]
        have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by simp [Finsupp.smul_single]
        rw [hr, hs]
        simp only [map_smul, LinearMap.smul_apply, ezShuffle_single, hcast_smul, smul_add]
        rw [boundary_ezSimplex]
        simp only [smul_add]
  rw [hleib c d, hc, hd, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  exact hcast_zero _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1
