import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState

/-!
# Skeletal Homotopy Extension and Assembly Engine

Reuses `SkelHtpyState` and `extendSkelHtpyState` from `CosetCartanLift.Obs.HEP.SkelState`
and provides the horn-extension step/iterator, endpoint preservation at `r = 1`, and global
homotopy assembly on `unitInterval × GeomReal S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.SkelEngine

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState

def zeroSimplexPt : StdSimplex 0 :=
  ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩

lemma stdSimplexZero_eq (t : StdSimplex 0) : t = zeroSimplexPt := by
  apply Subtype.ext
  funext i
  fin_cases i
  have ht : ∑ j : Fin 1, t.1 j = 1 := t.2
  simpa [zeroSimplexPt] using ht

noncomputable def cellMap (S : SimpSet) (d : ℕ) (x : S.obj d) :
    C(StdSimplex d, GeomReal S) :=
  (geomRealUnit S).toFun d x

lemma extendSkelHtpyState_at_one {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {b₀ : B} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), CellTop.NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u))
    (hst1 : ∀ d (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d), st.H d hd x (1, t) = b₀)
    (Hnd1 : ∀ x hx (t : StdSimplex (n + 1)), Hnd x hx (1, t) = b₀)
    (d : ℕ) (hd : d ≤ n + 1) (x : S.obj d) (t : StdSimplex d) :
    (extendSkelHtpyState st Hnd Hnd_zero Hnd_face).H d hd x (1, t) = b₀ := by
  by_cases hle : d ≤ n
  · rw [extendSkelHtpyState_of_le st Hnd Hnd_zero Hnd_face hle x]
    exact hst1 d hle x t
  · have hdeq : d = n + 1 := by omega
    subst hdeq
    dsimp only [extendSkelHtpyState]
    rw [dif_neg (by omega)]
    by_cases hx : CellTop.NonDeg S (n + 1) x
    · rw [dif_pos hx]; exact Hnd1 x hx t
    · rw [dif_neg hx]; exact hst1 _ _ _ _

lemma skelHtpy_face_compat {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i j : Fin (n + 2)) (s : unitInterval) (t : StdSimplex (n + 1))
    (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (s, faceUnmap i ⟨t, hi⟩) =
      st.H n le_rfl (S.map (SimplexCategory.δ j) x) (s, faceUnmap j ⟨t, hj⟩) := by
  refine face_overlap_of_compat
    (fun k u => st.H n le_rfl (S.map (SimplexCategory.δ k) x) (s, u))
    (fun {r'} hnr a b hab u => ?_) i j t hi hj
  subst hnr
  dsimp only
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
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    apply Fin.ext
    change (a.succAbove ((b.pred _).succAbove k)).1 =
      (b.succAbove ((a.castPred _).succAbove k)).1
    have hab' : a.1 < b.1 := hab
    simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_pred, Fin.coe_castPred]
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
  have hmid :
      st.H r' (Nat.le_succ r') (S.map (SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab))) (S.map (SimplexCategory.δ a) x)) (s, u) =
      st.H r' (Nat.le_succ r') (S.map (SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab))) (S.map (SimplexCategory.δ b) x)) (s, u) := by
    rw [← S.map_comp, ← S.map_comp, hδ]
  exact h1.symm.trans (hmid.trans h2)

lemma skelHtpy_face_zero {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i : Fin (n + 2)) (u : StdSimplex n) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (0, u) =
      (h.comp (cellMap S (n + 1) x)) (faceMap i u) := by
  rw [st.H0]
  exact congrArg h (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x u))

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

lemma coherent_state_eq {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x)
    {m n d : ℕ} (hdm : d ≤ m) (hdn : d ≤ n) (hmn : m ≤ n) (x : S.obj d) :
    (seq n).H d hdn x = (seq m).H d hdm x := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    exact (hcoh k d (le_trans hdm hmk) x).trans (ih (le_trans hdm hmk))

noncomputable def assembleHomotopy {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x) :
    { H : C(unitInterval × GeomReal S, B) //
      (∀ y : GeomReal S, H (0, y) = h y) ∧
      (∀ (d : ℕ) (x : S.obj d) (r : unitInterval) (t : StdSimplex d),
        H (r, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = (seq d).H d le_rfl x (r, t)) } := by
  let Hraw : unitInterval × (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) → B :=
    fun q => (seq q.2.1.1).H q.2.1.1 le_rfl q.2.1.2 (q.1, q.2.2)
  have hrel : ∀ (r : unitInterval)
      (a b : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1),
      GeomRealRel S a b → Hraw (r, a) = Hraw (r, b) := by
    intro r a b hab
    cases hab with
    | @glue m n α x t =>
      dsimp only [Hraw]
      let N := max m n
      have hmN : m ≤ N := le_max_left m n
      have hnN : n ≤ N := le_max_right m n
      rw [← coherent_state_eq seq hcoh le_rfl hmN hmN (S.map α x),
          ← coherent_state_eq seq hcoh le_rfl hnN hnN x]
      exact (seq N).compat m n hmN hnN α x r t
  let Hfun : unitInterval × GeomReal S → B :=
    fun p => Quot.lift (fun a => Hraw (p.1, a)) (hrel p.1) p.2
  have hHraw_cont : Continuous Hraw := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r, ⟨⟨d, x⟩, t⟩⟩
    let idx : Σ n : ℕ, S.obj n := ⟨d, x⟩
    let U : Set (unitInterval × (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1)) :=
      Set.univ ×ˢ (Sigma.mk idx '' Set.univ)
    have hU_open : IsOpen U := isOpen_univ.prod (isOpenMap_sigmaMk _ isOpen_univ)
    have hmem : (r, ⟨idx, t⟩) ∈ U := ⟨Set.mem_univ _, t, Set.mem_univ _, rfl⟩
    have hOn : ContinuousOn Hraw U := by
      rw [continuousOn_iff_continuous_restrict, continuous_def]
      intro V hV
      have hopen_map : IsOpenMap (fun q : unitInterval × StdSimplex d =>
          (q.1, (⟨idx, q.2⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1))) :=
        IsOpenMap.prodMap IsOpenMap.id isOpenMap_sigmaMk
      have hpre_eq : (Set.restrict U Hraw) ⁻¹' V =
          Subtype.val ⁻¹' ((fun q : unitInterval × StdSimplex d =>
            (q.1, (⟨idx, q.2⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1))) ''
            (((seq d).H d le_rfl x) ⁻¹' V)) := by
        ext ⟨⟨r', ⟨p', t'⟩⟩, hmem'⟩
        rcases hmem'.2 with ⟨u, _, hu⟩
        cases hu
        simp only [Set.mem_preimage, Set.restrict_apply, Set.mem_image, Prod.mk.injEq,
          Sigma.mk.inj_iff, heq_eq_eq]
        constructor
        · intro hV'; exact ⟨(r', u), hV', rfl, trivial, rfl⟩
        · rintro ⟨⟨r'', u''⟩, hV'', hr, _, hu'⟩; cases hr; cases hu'; exact hV''
      rw [hpre_eq]
      exact (hopen_map _ (hV.preimage ((seq d).H d le_rfl x).continuous)).preimage
        continuous_subtype_val
    exact hOn.continuousAt (hU_open.mem_nhds hmem)
  have hH_cont : Continuous Hfun := continuous_of_id_prod_quot Hfun hHraw_cont
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_⟩
  · intro y
    induction y using Quot.ind with
    | _ p =>
      rcases p with ⟨⟨d, x⟩, t⟩
      exact (seq d).H0 d le_rfl x t
  · intro d x r t; rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.SkelEngine
