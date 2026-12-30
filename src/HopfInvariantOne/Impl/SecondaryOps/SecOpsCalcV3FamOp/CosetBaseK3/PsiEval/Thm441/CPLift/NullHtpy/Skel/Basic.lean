import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.SkelEngine
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PathFiberConn
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.HemiAdj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity

/-!
# Skeletal Compression (< q - 1) and Nullhomotopy Extension (> q - 1) into `Ω(K(ℤ₂, q), b₀)`

Proves `SkelCompressAndExtendLoopEM` (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_SKEL`):
1. For `q ≥ 2`, `HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀` is path-connected and all maps
   `S^m → HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀` for `m ≠ q - 1` are nullhomotopic to `constLoop b₀`.
2. Any continuous map `f : GeomReal S → HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀` is homotopic to a map `f'`
   constant `constLoop b₀` on `geomRealSkel S (q - 2)`.
3. Any continuous map `f : GeomReal S → HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀` constant `constLoop b₀` on
   `geomRealSkel S (q - 1)` is nullhomotopic to `ContinuousMap.const (GeomReal S) (constLoop b₀)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.SkelEngine

/-! ### 1. Homotopy group vanishing for `HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀` (`q ≥ 2`) -/

private lemma loopEMPathConn (q : ℕ) (hq : 2 ≤ q) (b₀ : emSpace q) :
    PathConnectedSpace (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) := by
  let e := loopSpaceHomeoPathFiber b₀
  haveI :=
    pathConnectedSpace_pathFiber_of_pi1_trivial b₀ b₀ ⟨e (constLoop b₀)⟩
      (emSpacePiVanish q (by omega) 1 (by omega))
  refine ⟨⟨constLoop b₀⟩, fun x y => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (e x) (e y)
  exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

private lemma loopEMPiVanish (q : ℕ) (hq : 2 ≤ q) (b₀ : emSpace q)
    (m : ℕ) (hm : m ≠ q - 1) (f : C(Sphere m, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀)) :
    ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) (constLoop b₀)) := by
  haveI : PathConnectedSpace (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) := loopEMPathConn q hq b₀
  let e := loopSpaceHomeoPathFiber b₀
  let Φ : C(Sphere m, _) := ⟨fun x => e (f x), e.continuous.comp f.continuous⟩
  have hadj : ContinuousMap.Homotopic (pathFiberAdj Φ) (ContinuousMap.const (Sphere (m + 1)) b₀) :=
    emSpacePiVanish q (by omega) (m + 1) (by omega) (pathFiberAdj Φ) _
  obtain ⟨c', hc'⟩ := sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ ⟨b₀, hadj⟩
  have h1 : ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) (e.symm c')) := by
    rcases hc' with ⟨H⟩
    refine ⟨⟨⟨fun p => e.symm (H p), e.symm.continuous.comp H.continuous⟩, ?_, ?_⟩⟩
    · intro x
      change e.symm (H (0, x)) = f x
      rw [H.apply_zero]
      exact e.symm_apply_apply (f x)
    · intro x
      change e.symm (H (1, x)) = e.symm c'
      rw [H.apply_one]
      rfl
  have h2 : ContinuousMap.Homotopic (ContinuousMap.const (Sphere m) (e.symm c'))
      (ContinuousMap.const (Sphere m) (constLoop b₀)) := by
    refine ⟨⟨(PathConnectedSpace.somePath (e.symm c') (constLoop b₀)).toContinuousMap.comp
      ContinuousMap.fst, ?_, ?_⟩⟩
    · intro _; exact Path.source _
    · intro _; exact Path.target _
  exact h1.trans h2

/-! ### 2. Prism-fill step into `HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀` -/

private noncomputable def prismFillStep {S : SimpSet} {q : ℕ} (hq : 2 ≤ q) (b₀ : emSpace q)
    {h : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀)} {n : ℕ} (hne : n + 1 ≠ q - 1)
    (st : SkelHtpyState S h n)
    (hst1 : ∀ d (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d),
      st.H d hd x (1, t) = constLoop b₀) :
    { st' : SkelHtpyState S h (n + 1) //
      (∀ d (hd : d ≤ n) (x : S.obj d), st'.H d (Nat.le_succ_of_le hd) x = st.H d hd x) ∧
      (∀ d (hd : d ≤ n + 1) (x : S.obj d) (t : StdSimplex d),
        st'.H d hd x (1, t) = constLoop b₀) } := by
  classical
  have hcell : ∀ x : S.obj (n + 1),
      ∃ Hnew : C(unitInterval × StdSimplex (n + 1), HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀),
        (∀ t, Hnew (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩)) ∧
        (∀ t, Hnew (1, t) = constLoop b₀) ∧
        (∀ (i : Fin (n + 2)) r u,
          Hnew (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) := by
    intro x
    let G := gluePrismBoundary (constLoop b₀) (h.comp (cellMap S (n + 1) x))
      (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
      (skelHtpy_face_zero st x)
      (fun i u => hst1 n le_rfl (S.map (SimplexCategory.δ i) x) u)
      (skelHtpy_face_compat st x)
    have hhom := loopEMPiVanish q hq b₀ (n + 1) hne G.1
    obtain ⟨Fext, hFext⟩ := extendFromSphere (constLoop b₀) G.1 hhom
    let Hnew : C(unitInterval × StdSimplex (n + 1), HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) :=
      Fext.comp ((simplexPrismHomeo n : C(StdSimplex (n + 1) × unitInterval, ClosedBall (n + 2))).comp
        ContinuousMap.prodSwap)
    refine ⟨Hnew, ?_, ?_, ?_⟩
    · intro t
      have hbdry : ‖(simplexPrismHomeo n (t, 0)).1‖ = 1 :=
        (simplexPrismHomeo_boundary_iff (t, 0)).mpr (Or.inr (Or.inl rfl))
      let u : Sphere (n + 1) := ⟨(simplexPrismHomeo n (t, 0)).1, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hbdry⟩
      have hu : sphereToClosedBall (n + 1) u = simplexPrismHomeo n (t, 0) := Subtype.ext rfl
      change Fext (simplexPrismHomeo n (t, 0)) = _
      rw [← hu, hFext u]
      exact G.2.1 t
    · intro t
      have hbdry : ‖(simplexPrismHomeo n (t, 1)).1‖ = 1 :=
        (simplexPrismHomeo_boundary_iff (t, 1)).mpr (Or.inr (Or.inr rfl))
      let u : Sphere (n + 1) := ⟨(simplexPrismHomeo n (t, 1)).1, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hbdry⟩
      have hu : sphereToClosedBall (n + 1) u = simplexPrismHomeo n (t, 1) := Subtype.ext rfl
      change Fext (simplexPrismHomeo n (t, 1)) = _
      rw [← hu, hFext u]
      exact G.2.2.1 t
    · intro i r u
      have hbdry : ‖(simplexPrismHomeo n (faceMap i u, r)).1‖ = 1 :=
        (simplexPrismHomeo_boundary_iff (faceMap i u, r)).mpr (Or.inl ⟨i, faceMap_coord_self i u⟩)
      let v : Sphere (n + 1) := ⟨(simplexPrismHomeo n (faceMap i u, r)).1, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hbdry⟩
      have hv : sphereToClosedBall (n + 1) v = simplexPrismHomeo n (faceMap i u, r) := Subtype.ext rfl
      change Fext (simplexPrismHomeo n (faceMap i u, r)) = _
      rw [← hv, hFext v]
      exact G.2.2.2 i r u
  let st' := extendSkelHtpyState st
    (fun x _ => (hcell x).choose)
    (fun x _ t => (hcell x).choose_spec.1 t)
    (fun x _ i r u => (hcell x).choose_spec.2.2 i r u)
  refine ⟨st', ?_, ?_⟩
  · intro d hd x
    exact extendSkelHtpyState_of_le st _ _ _ hd x
  · intro d hd x t
    exact extendSkelHtpyState_at_one st _ _ _ hst1 (fun x _ t => (hcell x).choose_spec.2.1 t) d hd x t

private noncomputable def prismFillIter {S : SimpSet} {q : ℕ} (hq : 2 ≤ q) (b₀ : emSpace q)
    {h : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀)} (st : SkelHtpyState S h (q - 1))
    (hst1 : ∀ d (hd : d ≤ q - 1) (x : S.obj d) (t : StdSimplex d),
      st.H d hd x (1, t) = constLoop b₀) :
    ∀ m : ℕ, { st' : SkelHtpyState S h (q - 1 + m) //
      ∀ d (hd : d ≤ q - 1 + m) (x : S.obj d) (t : StdSimplex d),
        st'.H d hd x (1, t) = constLoop b₀ }
  | 0 => ⟨st, hst1⟩
  | m + 1 =>
      let prev := prismFillIter hq b₀ st hst1 m
      let res := prismFillStep hq b₀ (by omega : q - 1 + m + 1 ≠ q - 1) prev.1 prev.2
      ⟨res.1, res.2.2⟩

/-! ### 3. Part 1: Skeletal compression below `q - 1` -/

private lemma compress_skel_zero (S : SimpSet) (q : ℕ) (hq : 2 ≤ q) (b₀ : emSpace q)
    (h : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀)) :
    ∃ h' : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀),
      ContinuousMap.Homotopic h h' ∧
      ∀ y ∈ geomRealSkel S 0, h' y = constLoop b₀ := by
  haveI : PathConnectedSpace (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) := loopEMPathConn q hq b₀
  let st0 : SkelHtpyState S h 0 :=
    { H := fun d hd x => by
        obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
        exact (PathConnectedSpace.somePath
          (h (Quot.mk (GeomRealRel S) ⟨⟨0, x⟩, zeroSimplexPt⟩))
          (constLoop b₀)).toContinuousMap.comp ContinuousMap.fst
      H0 := fun d hd x t => by
        obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
        rw [stdSimplexZero_eq t]
        exact Path.source _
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
  let h' : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) :=
    H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) (1 : unitInterval))
      (ContinuousMap.id (GeomReal S)))
  refine ⟨h', ⟨⟨H, hH0, fun _ => rfl⟩⟩, ?_⟩
  rintro y ⟨d, hd, x, t, rfl⟩
  obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
  change H (1, Quot.mk (GeomRealRel S) ⟨⟨0, x⟩, t⟩) = constLoop b₀
  rw [hHcell 0 x 1 t]
  exact Path.target _

private lemma compress_skel_succ (S : SimpSet) (q : ℕ) (hq : 2 ≤ q) (b₀ : emSpace q)
    {k : ℕ} (hk : k + 1 < q - 1)
    (h : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀))
    (hh : ∀ y ∈ geomRealSkel S k, h y = constLoop b₀) :
    ∃ h' : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀),
      ContinuousMap.Homotopic h h' ∧
      ∀ y ∈ geomRealSkel S (k + 1), h' y = constLoop b₀ := by
  let st_k : SkelHtpyState S h k := constSkelHtpyState k (fun d hd x t => hh _ ⟨d, hd, x, t, rfl⟩)
  have hst_k1 : ∀ d (hd : d ≤ k) (x : S.obj d) (t : StdSimplex d),
      st_k.H d hd x (1, t) = constLoop b₀ := fun _ _ _ _ => rfl
  let fill := prismFillStep hq b₀ (by omega : k + 1 ≠ q - 1) st_k hst_k1
  let seqAbove : ∀ m, SkelHtpyState S h (k + 1 + m) := hornExtendIter fill.1
  let seq' : ∀ n, SkelHtpyState S h n := fun n =>
    if hle : n ≤ k then
      constSkelHtpyState n (fun d hd x t => hh _ ⟨d, le_trans hd hle, x, t, rfl⟩)
    else
      (by omega : k + 1 + (n - (k + 1)) = n) ▸ seqAbove (n - (k + 1))
  have hseq'_le : ∀ n (hle : n ≤ k),
      seq' n = constSkelHtpyState n (fun d hd x t => hh _ ⟨d, le_trans hd hle, x, t, rfl⟩) :=
    fun n hle => dif_pos hle
  have hseq'_ge : ∀ m, seq' (k + 1 + m) = seqAbove m := by
    intro m
    dsimp only [seq']
    rw [dif_neg (by omega)]
    have hsub : k + 1 + m - (k + 1) = m := by omega
    generalize_proofs hpf
    revert hpf
    rw [hsub]
    intro hpf
    rfl
  have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq' (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq' n).H d hd x := by
    intro n d hd x
    by_cases hlt : n < k
    · rw [hseq'_le (n + 1) hlt, hseq'_le n (le_of_lt hlt)]; rfl
    · by_cases heq : n = k
      · subst heq
        have h1 : seq' (n + 1) = fill.1 := hseq'_ge 0
        rw [h1, hseq'_le n le_rfl]
        exact fill.2.1 d hd x
      · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
        change (seq' (k + 1 + (m + 1))).H d _ x = (seq' (k + 1 + m)).H d hd x
        rw [hseq'_ge (m + 1), hseq'_ge m]
        dsimp only [seqAbove, hornExtendIter, hornExtendStep]
        exact extendSkelHtpyState_of_le (hornExtendIter fill.1 m) _ _ _ hd x
  obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq' hcoh
  let h' : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) :=
    H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) (1 : unitInterval))
      (ContinuousMap.id (GeomReal S)))
  refine ⟨h', ⟨⟨H, hH0, fun _ => rfl⟩⟩, ?_⟩
  rintro y ⟨d, hd, x, t, rfl⟩
  change H (1, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = constLoop b₀
  rw [hHcell d x 1 t]
  rw [← coherent_state_eq seq' hcoh le_rfl hd hd x]
  have h1 : seq' (k + 1) = fill.1 := hseq'_ge 0
  rw [h1]
  exact fill.2.2 d hd x t

private lemma compress_below_pred (S : SimpSet) (q : ℕ) (hq : 2 ≤ q) (b₀ : emSpace q)
    (h : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀)) :
    ∃ h' : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀),
      ContinuousMap.Homotopic h h' ∧
      ∀ y ∈ geomRealSkel S (q - 2), h' y = constLoop b₀ := by
  have hind : ∀ k : ℕ, k ≤ q - 2 →
      ∃ h' : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀),
        ContinuousMap.Homotopic h h' ∧
        ∀ y ∈ geomRealSkel S k, h' y = constLoop b₀ := by
    intro k
    induction k with
    | zero => intro _; exact compress_skel_zero S q hq b₀ h
    | succ k ih =>
      intro hk
      obtain ⟨h1, hhom1, hh1⟩ := ih (by omega)
      obtain ⟨h2, hhom2, hh2⟩ := compress_skel_succ S q hq b₀ (by omega) h1 hh1
      exact ⟨h2, hhom1.trans hhom2, hh2⟩
  exact hind (q - 2) le_rfl

/-! ### 4. Part 2: Nullhomotopy extension above `q - 1` -/

private lemma extend_above_pred (S : SimpSet) (q : ℕ) (hq : 2 ≤ q) (b₀ : emSpace q)
    (h : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀))
    (hh : ∀ y ∈ geomRealSkel S (q - 1), h y = constLoop b₀) :
    ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (constLoop b₀)) := by
  let st_p : SkelHtpyState S h (q - 1) :=
    constSkelHtpyState (q - 1) (fun d hd x t => hh _ ⟨d, hd, x, t, rfl⟩)
  have hst_p1 : ∀ d (hd : d ≤ q - 1) (x : S.obj d) (t : StdSimplex d),
      st_p.H d hd x (1, t) = constLoop b₀ := fun _ _ _ _ => rfl
  let seqAbove := prismFillIter hq b₀ st_p hst_p1
  let seq : ∀ n, SkelHtpyState S h n := fun n =>
    if hle : n ≤ q - 1 then
      constSkelHtpyState n (fun d hd x t => hh _ ⟨d, le_trans hd hle, x, t, rfl⟩)
    else
      (by omega : q - 1 + (n - (q - 1)) = n) ▸ (seqAbove (n - (q - 1))).1
  have hseq_le : ∀ n (hle : n ≤ q - 1),
      seq n = constSkelHtpyState n (fun d hd x t => hh _ ⟨d, le_trans hd hle, x, t, rfl⟩) :=
    fun n hle => dif_pos hle
  have hseq_ge : ∀ m, seq (q - 1 + m) = (seqAbove m).1 := by
    intro m
    cases m with
    | zero => exact dif_pos le_rfl
    | succ m =>
      dsimp only [seq]
      rw [dif_neg (by omega)]
      have hsub : q - 1 + (m + 1) - (q - 1) = m + 1 := by omega
      generalize_proofs hpf
      revert hpf
      rw [hsub]
      intro hpf
      rfl
  have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x := by
    intro n d hd x
    by_cases hlt : n < q - 1
    · rw [hseq_le (n + 1) hlt, hseq_le n (le_of_lt hlt)]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = q - 1 + m := ⟨n - (q - 1), by omega⟩
      change (seq (q - 1 + (m + 1))).H d _ x = (seq (q - 1 + m)).H d hd x
      rw [hseq_ge (m + 1), hseq_ge m]
      exact (prismFillStep hq b₀ (by omega : q - 1 + m + 1 ≠ q - 1) (seqAbove m).1 (seqAbove m).2).2.1 d hd x
  obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq hcoh
  refine ⟨⟨H, hH0, ?_⟩⟩
  intro y
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨d, x⟩, t⟩
    change H (1, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = constLoop b₀
    rw [hHcell d x 1 t]
    by_cases hle : d ≤ q - 1
    · rw [hseq_le d hle]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d = q - 1 + m := ⟨d - (q - 1), by omega⟩
      rw [hseq_ge m]
      exact (seqAbove m).2 (q - 1 + m) le_rfl x t

/-! ### 5. Main theorem -/

theorem skelCompressAndExtendLoopEM : SkelCompressAndExtendLoopEM := by
  intro S q hq b₀
  exact ⟨compress_below_pred S q hq b₀, extend_above_pred S q hq b₀⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.Basic
