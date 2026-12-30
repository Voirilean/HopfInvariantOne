import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState

/-!
# Homotopy Extension Property from Skeleton Dimension `k` on `GeomReal S`

Proves `GeomRealCellHEP` (`M10M_SQFAM_COSET_CARTAN_LIFT_OBS_HEP`) by initializing a
`SkelHtpyState` at dimension `k` (constant `y₀` below `k`, prescribed rel-boundary
homotopies `g` on non-degenerate `k`-simplices, extended to degenerate `k`-simplices via
Eilenberg–Zilber), iterating simplex horn retractions (`glueHorn`) in all higher dimensions,
and assembling the coherent family into a continuous homotopy on `I × GeomReal S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState

private noncomputable def cellMap (S : SimpSet) (d : ℕ) (x : S.obj d) :
    C(StdSimplex d, GeomReal S) :=
  (geomRealUnit S).toFun d x

private lemma skelHtpy_face_compat {S : SimpSet} {B : Type} [TopologicalSpace B]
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

private lemma skelHtpy_face_zero {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i : Fin (n + 2)) (u : StdSimplex n) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (0, u) =
      (h.comp (cellMap S (n + 1) x)) (faceMap i u) := by
  rw [st.H0]
  exact congrArg h (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x u))

private noncomputable def hornExtendStep {S : SimpSet} {B : Type} [TopologicalSpace B]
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

private noncomputable def hornExtendIter {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {k : ℕ} (st : SkelHtpyState S h k) :
    ∀ m : ℕ, SkelHtpyState S h (k + m)
  | 0 => st
  | m + 1 => hornExtendStep (hornExtendIter st m)

private lemma coherent_state_eq {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x)
    {m n d : ℕ} (hdm : d ≤ m) (hdn : d ≤ n) (hmn : m ≤ n) (x : S.obj d) :
    (seq n).H d hdn x = (seq m).H d hdm x := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    exact (hcoh k d (le_trans hdm hmk) x).trans (ih (le_trans hdm hmk))

private noncomputable def assembleHomotopy {S : SimpSet} {B : Type} [TopologicalSpace B]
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

theorem geomRealCellHEP : GeomRealCellHEP := by
  intro S Y _ k y₀ h hh g hg0 hg_bdry
  cases k with
  | zero =>
    have hnd0 : ∀ x : S.obj 0, ¬ IsDegenerate S x := by
      rintro x ⟨m, _, _, hm, _⟩; omega
    let st0 : SkelHtpyState S h 0 :=
      { H := fun d hd x => by
          obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
          exact g x (hnd0 x)
        H0 := fun d hd x t => by
          obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
          exact hg0 x (hnd0 x) t
        compat := fun a b ha hb α x r t => by
          obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha
          obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb
          have hα : α = 𝟙 _ := CellTop.eq_id_of_surjective α (fun j => ⟨0, by
            apply Fin.ext
            have h1 := (α.toOrderHom 0).2
            have h2 := j.2
            simp only [SimplexCategory.len_mk] at h1 h2
            omega⟩)
          subst hα
          rw [S.map_id, SimplexCategory.toTop.map_id]; rfl }
    let seq : ∀ n, SkelHtpyState S h n := Nat.rec st0 (fun _ st => hornExtendStep st)
    have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
        (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x :=
      fun n d hd x => extendSkelHtpyState_of_le (seq n) _ _ _ hd x
    obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq hcoh
    refine ⟨H, hH0, fun d hd => by omega, ?_⟩
    intro x hx s t
    rw [hHcell 0 x s t]
    rfl
  | succ k' =>
    let st_prev : SkelHtpyState S h k' :=
      constSkelHtpyState k' (fun d hd x t => hh d (Nat.lt_succ_of_le hd) x t)
    let st_k : SkelHtpyState S h (k' + 1) :=
      extendSkelHtpyState st_prev
        (fun x hx => g x hx)
        (fun x hx t => hg0 x hx t)
        (fun x hx i r u => hg_bdry x hx r (faceMap i u) ⟨i, Subtype.ext (faceMap_coord_self i u)⟩)
    let seqAbove : ∀ m, SkelHtpyState S h (k' + 1 + m) := hornExtendIter st_k
    let seq : ∀ n, SkelHtpyState S h n := fun n =>
      if hle : n ≤ k' then
        constSkelHtpyState n (fun d hd x t => hh d (Nat.lt_succ_of_le (le_trans hd hle)) x t)
      else
        (by omega : k' + 1 + (n - (k' + 1)) = n) ▸ seqAbove (n - (k' + 1))
    have hseq_le : ∀ n (hle : n ≤ k'),
        seq n = constSkelHtpyState n (fun d hd x t => hh d (Nat.lt_succ_of_le (le_trans hd hle)) x t) :=
      fun n hle => dif_pos hle
    have hseq_ge : ∀ m, seq (k' + 1 + m) = seqAbove m := by
      intro m
      dsimp only [seq]
      rw [dif_neg (by omega)]
      have hsub : k' + 1 + m - (k' + 1) = m := by omega
      generalize_proofs hpf
      revert hpf
      rw [hsub]
      intro hpf
      rfl
    have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
        (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x := by
      intro n d hd x
      by_cases hlt : n < k'
      · rw [hseq_le (n + 1) hlt, hseq_le n (le_of_lt hlt)]; rfl
      · by_cases heq : n = k'
        · subst heq
          have h1 : seq (n + 1) = st_k := hseq_ge 0
          rw [h1, hseq_le n le_rfl]
          exact extendSkelHtpyState_of_le st_prev _ _ _ hd x
        · obtain ⟨m, rfl⟩ : ∃ m, n = k' + 1 + m := ⟨n - (k' + 1), by omega⟩
          change (seq (k' + 1 + (m + 1))).H d _ x = (seq (k' + 1 + m)).H d hd x
          rw [hseq_ge (m + 1), hseq_ge m]
          dsimp only [seqAbove, hornExtendIter, hornExtendStep]
          exact extendSkelHtpyState_of_le (hornExtendIter st_k m) _ _ _ hd x
    obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq hcoh
    refine ⟨H, hH0, ?_, ?_⟩
    · intro d hd x t s
      rw [hHcell d x s t, hseq_le d (Nat.lt_succ_iff.mp hd)]
      rfl
    · intro x hx s t
      rw [hHcell (k' + 1) x s t]
      have h1 : seq (k' + 1) = st_k := hseq_ge 0
      rw [h1, extendSkelHtpyState_top_nondeg st_prev _ _ _ x hx]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.Basic
