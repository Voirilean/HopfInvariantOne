import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue

/-!
# Skeletal Homotopy Extension Primitives on `GeomReal S`

Defines `SkelHtpyState`, inductive extension `extendSkelHtpyState`, horn extension
`hornExtendStep`/`hornExtendIter`, and global homotopy assembly `assembleHomotopy`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.SkelHtpy

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

lemma continuous_of_id_prod_quot {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {r : E → E → Prop} (f : unitInterval × Quot r → Y)
    (hf : Continuous (fun p : unitInterval × E => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, x⟩ hsx
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : unitInterval => f (t, Quot.mk r e)) :=
    hf.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hsx
  let W : Set (Quot r) := {x' | ∀ t ∈ K, f (t, x') ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : K ×ˢ ({e'} : Set E) ⊆
        (fun p : unitInterval × E => f (p.1, Quot.mk r p.2)) ⁻¹' U := by
      rintro ⟨t, e''⟩ ⟨ht, he''⟩
      dsimp only at ht he''
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨V, O, _, hO_open, hK_V, he'_O, hVO_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hVO_sub (Set.mk_mem_prod (hK_V ht) he'')
  refine ⟨interior K ×ˢ W, ?_, isOpen_interior.prod hW_open, ?_⟩
  · rintro ⟨t, x'⟩ ⟨ht, hx'⟩; exact hx' t (interior_subset ht)
  · exact ⟨hK_int, fun t ht => hK_sub ht⟩

private lemma factor_through_delta {a n : ℕ}
    (α : SimplexCategory.mk a ⟶ SimplexCategory.mk (n + 1))
    (hnsurj : ¬ Function.Surjective α.toOrderHom) :
    ∃ (i : Fin (n + 2)) (β : SimplexCategory.mk a ⟶ SimplexCategory.mk n),
      β ≫ SimplexCategory.δ i = α := by
  classical
  let g : Fin (a + 1) → Fin (n + 2) := α.toOrderHom
  have hex : ∃ i : Fin (n + 2), ∀ k : Fin (a + 1), g k ≠ i := by
    by_contra h; push_neg at h; exact hnsurj h
  obtain ⟨i, hi⟩ := hex
  have hlift : ∀ k : Fin (a + 1), ∃ b : Fin (n + 1), i.succAbove b = g k :=
    fun k => Fin.exists_succAbove_eq (hi k)
  let f : Fin (a + 1) → Fin (n + 1) := fun k => (hlift k).choose
  have hf_spec : ∀ k : Fin (a + 1), i.succAbove (f k) = g k := fun k => (hlift k).choose_spec
  have hf_mono : Monotone f := by
    intro k₁ k₂ hk
    have hle : i.succAbove (f k₁) ≤ i.succAbove (f k₂) := by
      rw [hf_spec, hf_spec]; exact α.toOrderHom.monotone hk
    exact (Fin.strictMono_succAbove i).le_iff_le.mp hle
  refine ⟨i, SimplexCategory.mkHom ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext; ext k; exact congrArg Fin.val (hf_spec k)

noncomputable def cellMap (S : SimpSet) (d : ℕ) (x : S.obj d) :
    C(StdSimplex d, GeomReal S) :=
  (geomRealUnit S).toFun d x

private lemma ez_deg_dim_le (S : SimpSet) {n : ℕ} (x : S.obj (n + 1))
    (hx : ¬ NonDeg S (n + 1) x) : (ez_exists S x).choose ≤ n := by
  have haux : ∀ (m : ℕ) (σ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (w : S.obj m),
      Function.Surjective σ.toOrderHom → NonDeg S m w → S.map σ w = x → m ≤ n := by
    intro m σ w hsurj hnd hw
    have hle : m ≤ n + 1 := by
      have hc := Fintype.card_le_of_surjective σ.toOrderHom hsurj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
    by_contra hgt
    have hmeq : m = n + 1 := by omega
    subst hmeq
    have hσid : σ = 𝟙 _ := eq_id_of_surjective σ hsurj
    rw [hσid, S.map_id] at hw; exact hx (hw ▸ hnd)
  exact haux _ _ _
    (ez_exists S x).choose_spec.choose_spec.choose_spec.1
    (ez_exists S x).choose_spec.choose_spec.choose_spec.2.1
    (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2

structure SkelHtpyState (S : SimpSet) {B : Type} [TopologicalSpace B]
    (h : C(GeomReal S, B)) (n : ℕ) where
  H : ∀ (d : ℕ), d ≤ n → S.obj d → C(unitInterval × StdSimplex d, B)
  H0 : ∀ (d : ℕ) (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d),
    H d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)
  compat : ∀ (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (α : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (x : S.obj b)
    (r : unitInterval) (t : StdSimplex a),
    H a ha (S.map α x) (r, t) = H b hb x (r, SimplexCategory.toTop.map α t)

noncomputable def extendSkelHtpyState {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) :
    SkelHtpyState S h (n + 1) := by
  classical
  let Htop : S.obj (n + 1) → C(unitInterval × StdSimplex (n + 1), B) := fun x =>
    if hx : NonDeg S (n + 1) x then Hnd x hx
    else
      (st.H (ez_exists S x).choose (ez_deg_dim_le S x hx)
        (ez_exists S x).choose_spec.choose_spec.choose).comp
        (ContinuousMap.prodMk ContinuousMap.fst
          ((SimplexCategory.toTop.map (ez_exists S x).choose_spec.choose).comp ContinuousMap.snd))
  have Htop_deg_aux : ∀ {k : ℕ} (hk : k ≤ n)
      (τ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k) (z : S.obj k)
      (m : ℕ) (hm : m ≤ n) (σ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (w : S.obj m),
      Function.Surjective σ.toOrderHom → NonDeg S m w → S.map σ w = S.map τ z →
      ∀ (r : unitInterval) (t : StdSimplex (n + 1)),
        st.H m hm w (r, SimplexCategory.toTop.map σ t) =
          st.H k hk z (r, SimplexCategory.toTop.map τ t) := by
    intro k hk τ z m hm σ w hsurj hnd hw r t
    obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor τ
    have hr'_le : r' ≤ k := by
      have hc := Fintype.card_le_of_injective ι.toOrderHom hι_inj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
    obtain ⟨d, σ', w', hσ'_surj, hnd', hw'⟩ := ez_exists S (S.map ι z)
    have hw_eq : S.map σ w = S.map (e ≫ σ') w' := by
      rw [hw, S.map_comp, hw', ← S.map_comp, heι]
    rcases ez_unique S σ (e ≫ σ') w w' hsurj (hσ'_surj.comp he_surj) hnd hnd' hw_eq with
      ⟨hmd, hσ_eq, hw_eq'⟩
    subst hmd; dsimp only at hσ_eq hw_eq'; subst hσ_eq; subst hw_eq'
    have hcomp1 : SimplexCategory.toTop.map (e ≫ σ') t =
        SimplexCategory.toTop.map σ' (SimplexCategory.toTop.map e t) := by
      rw [SimplexCategory.toTop.map_comp]; rfl
    have hcomp2 : SimplexCategory.toTop.map τ t =
        SimplexCategory.toTop.map ι (SimplexCategory.toTop.map e t) := by
      rw [← heι, SimplexCategory.toTop.map_comp]; rfl
    rw [hcomp1, ← st.compat r' m (le_trans hr'_le hk) hm σ' w r
      (SimplexCategory.toTop.map e t), hw',
      st.compat r' k (le_trans hr'_le hk) hk ι z r (SimplexCategory.toTop.map e t), ← hcomp2]
  have Htop_deg : ∀ {k : ℕ} (hk : k ≤ n)
      (τ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k)
      (z : S.obj k) (r : unitInterval) (t : StdSimplex (n + 1)),
      Htop (S.map τ z) (r, t) = st.H k hk z (r, SimplexCategory.toTop.map τ t) := by
    intro k hk τ z r t
    have hnotnd : ¬ NonDeg S (n + 1) (S.map τ z) :=
      fun hnd => hnd ⟨k, τ, z, Nat.lt_succ_of_le hk, rfl⟩
    dsimp only [Htop]; rw [dif_neg hnotnd]
    exact Htop_deg_aux hk τ z _ (ez_deg_dim_le S (S.map τ z) hnotnd) _ _
      (ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.1
      (ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.2.1
      (ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.2.2 r t
  let Hnew : ∀ (d : ℕ), d ≤ n + 1 → S.obj d → C(unitInterval × StdSimplex d, B) :=
    fun d hd x =>
      if hle : d ≤ n then st.H d hle x
      else
        have hdeq : d = n + 1 := by omega
        hdeq ▸ Htop (hdeq ▸ x)
  have Hnew_top : ∀ (x : S.obj (n + 1)), Hnew (n + 1) le_rfl x = Htop x := fun x => by
    dsimp only [Hnew]; rw [dif_neg (by omega)]
  refine { H := Hnew, H0 := ?_, compat := ?_ }
  · intro d hd x t
    by_cases hle : d ≤ n
    · dsimp only [Hnew]; rw [dif_pos hle]; exact st.H0 d hle x t
    · have hdeq : d = n + 1 := by omega
      subst hdeq
      rw [Hnew_top]
      by_cases hx : NonDeg S (n + 1) x
      · dsimp only [Htop]; rw [dif_pos hx]; exact Hnd_zero x hx t
      · dsimp only [Htop]; rw [dif_neg hx]
        have hw := (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
        change st.H _ _ _ (0, SimplexCategory.toTop.map _ t) = _
        rw [st.H0]
        have hglue := Quot.sound (GeomRealRel.glue (ez_exists S x).choose_spec.choose
          (ez_exists S x).choose_spec.choose_spec.choose t)
        rw [hw] at hglue; exact congrArg h hglue.symm
  · intro a b ha hb α x r t
    by_cases ha' : a ≤ n
    · by_cases hb' : b ≤ n
      · dsimp only [Hnew]; rw [dif_pos ha', dif_pos hb']; exact st.compat a b ha' hb' α x r t
      · have hbeq : b = n + 1 := by omega
        subst hbeq
        rw [Hnew_top]
        dsimp only [Hnew]; rw [dif_pos ha']
        by_cases hx : NonDeg S (n + 1) x
        · have hnsurj : ¬ Function.Surjective α.toOrderHom := by
            intro hsurj
            have hc := Fintype.card_le_of_surjective α.toOrderHom hsurj
            simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
          obtain ⟨i, β, hβ⟩ := factor_through_delta α hnsurj
          rw [← hβ, S.map_comp, st.compat a n ha' le_rfl β (S.map (SimplexCategory.δ i) x) r t]
          dsimp only [Htop]; rw [dif_pos hx]
          have hcomp : SimplexCategory.toTop.map (β ≫ SimplexCategory.δ i) t =
              faceMap i (SimplexCategory.toTop.map β t) := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          rw [hcomp, Hnd_face x hx i r (SimplexCategory.toTop.map β t)]
        · dsimp only [Htop]; rw [dif_neg hx]
          have hm : (ez_exists S x).choose ≤ n := ez_deg_dim_le S x hx
          have hw := (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
          have hmap : S.map α x = S.map (α ≫ (ez_exists S x).choose_spec.choose)
              (ez_exists S x).choose_spec.choose_spec.choose := by rw [S.map_comp, hw]
          change st.H a ha' (S.map α x) (r, t) =
            st.H (ez_exists S x).choose hm (ez_exists S x).choose_spec.choose_spec.choose
              (r, SimplexCategory.toTop.map (ez_exists S x).choose_spec.choose
                (SimplexCategory.toTop.map α t))
          rw [hmap, st.compat a (ez_exists S x).choose ha' hm
            (α ≫ (ez_exists S x).choose_spec.choose) _ r t, SimplexCategory.toTop.map_comp]; rfl
    · have haeq : a = n + 1 := by omega
      subst haeq
      rw [Hnew_top]
      by_cases hb' : b ≤ n
      · dsimp only [Hnew]; rw [dif_pos hb']; exact Htop_deg hb' α x r t
      · have hbeq : b = n + 1 := by omega
        subst hbeq
        rw [Hnew_top]
        by_cases hx : NonDeg S (n + 1) x
        · by_cases hsurj : Function.Surjective α.toOrderHom
          · have hαid : α = 𝟙 _ := eq_id_of_surjective α hsurj
            subst hαid; rw [S.map_id, SimplexCategory.toTop.map_id]; rfl
          · obtain ⟨i, β, hβ⟩ := factor_through_delta α hsurj
            rw [← hβ, S.map_comp, Htop_deg le_rfl β (S.map (SimplexCategory.δ i) x) r t]
            dsimp only [Htop]; rw [dif_pos hx]
            have hcomp : SimplexCategory.toTop.map (β ≫ SimplexCategory.δ i) t =
                faceMap i (SimplexCategory.toTop.map β t) := by
              rw [SimplexCategory.toTop.map_comp]; rfl
            rw [hcomp, Hnd_face x hx i r (SimplexCategory.toTop.map β t)]
        · have hm : (ez_exists S x).choose ≤ n := ez_deg_dim_le S x hx
          have hw := (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
          have hmap : S.map α x = S.map (α ≫ (ez_exists S x).choose_spec.choose)
              (ez_exists S x).choose_spec.choose_spec.choose := by rw [S.map_comp, hw]
          have hrhs : Htop x (r, SimplexCategory.toTop.map α t) =
              st.H (ez_exists S x).choose hm (ez_exists S x).choose_spec.choose_spec.choose
                (r, SimplexCategory.toTop.map (ez_exists S x).choose_spec.choose
                  (SimplexCategory.toTop.map α t)) := by
            dsimp only [Htop]; rw [dif_neg hx]; rfl
          rw [hrhs, hmap, Htop_deg hm (α ≫ (ez_exists S x).choose_spec.choose) _ r t,
            SimplexCategory.toTop.map_comp]; rfl

private lemma skelHtpy_face_compat {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i j : Fin (n + 2)) (s : unitInterval) (t : StdSimplex (n + 1))
    (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (s, faceUnmap i ⟨t, hi⟩) =
      st.H n le_rfl (S.map (SimplexCategory.δ j) x) (s, faceUnmap j ⟨t, hj⟩) := by
  refine face_overlap_of_compat
    (fun k u => st.H n le_rfl (S.map (SimplexCategory.δ k) x) (s, u))
    (fun {r'} hnr a b hab u => ?_) i j t hi hj
  subst hnr; dsimp only
  have h1 := st.compat r' (r' + 1) (Nat.le_succ r') le_rfl
    (SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab)))
    (S.map (SimplexCategory.δ a) x) s u
  have h2 := st.compat r' (r' + 1) (Nat.le_succ r') le_rfl
    (SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab)))
    (S.map (SimplexCategory.δ b) x) s u
  have hδ : SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab)) ≫
      SimplexCategory.δ a =
      SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab)) ≫
      SimplexCategory.δ b := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; apply Fin.ext
    change (a.succAbove ((b.pred _).succAbove k)).1 = (b.succAbove ((a.castPred _).succAbove k)).1
    have hab' : a.1 < b.1 := hab
    simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_pred, Fin.coe_castPred]
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
  have hmid :
      st.H r' (Nat.le_succ r') (S.map (SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab))) (S.map (SimplexCategory.δ a) x)) (s, u) =
      st.H r' (Nat.le_succ r') (S.map (SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab))) (S.map (SimplexCategory.δ b) x)) (s, u) := by
    rw [← S.map_comp, ← S.map_comp, hδ]
  exact h1.symm.trans (hmid.trans h2)

private lemma skelHtpy_face_zero {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i : Fin (n + 2)) (u : StdSimplex n) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (0, u) =
      (h.comp (cellMap S (n + 1) x)) (faceMap i u) := by
  rw [st.H0]; exact congrArg h (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x u))

noncomputable def hornExtendStep {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) :
    SkelHtpyState S h (n + 1) :=
  extendSkelHtpyState st
    (fun x _ =>
      let K := glueHorn (h.comp (cellMap S (n + 1) x))
        (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
        (skelHtpy_face_zero st x) (skelHtpy_face_compat st x)
      K.1.comp (ContinuousMap.prodMk
        ((simplexBallHomeo n : C(StdSimplex (n + 1), ClosedBall (n + 1))).comp ContinuousMap.snd)
        ContinuousMap.fst))
    (fun x _ t =>
      (glueHorn (h.comp (cellMap S (n + 1) x))
        (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
        (skelHtpy_face_zero st x) (skelHtpy_face_compat st x)).2.1 t)
    (fun x _ i r u =>
      (glueHorn (h.comp (cellMap S (n + 1) x))
        (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
        (skelHtpy_face_zero st x) (skelHtpy_face_compat st x)).2.2 i r u)

noncomputable def hornExtendIter {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {k : ℕ} (st : SkelHtpyState S h k) :
    ∀ m : ℕ, SkelHtpyState S h (k + m)
  | 0 => st
  | m + 1 => hornExtendStep (hornExtendIter st m)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.SkelHtpy
