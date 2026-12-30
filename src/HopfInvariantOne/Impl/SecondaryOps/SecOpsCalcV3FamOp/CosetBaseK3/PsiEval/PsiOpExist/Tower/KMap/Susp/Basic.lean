import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.RotSq

/-!
# Compatible Suspension Maps `suspE` and `suspF` for the `Ψ` Two-Stage Postnikov Tower

Proves `KMapSuspTowerExistsPsi` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP_SUSP`):
given any classifying map family `kMap m : K(ℤ₂, m) → ∏_{i : Fin 3} K(ℤ₂, m + psiDeg i)`
realizing `(Sq^1, Sq^3, Sq^4)`, constructs compatible suspension maps
`suspE m : Σ E_m → E_{m+1}` and `suspF m : Σ F_m → F_{m+1}` satisfying:
1. `hsuspE_proj`: `(p_{m+1} ∘ suspE m)^*(ι_{m+1}) = σ.susp (p_m^* ι_m)`.
2. `hsusp_comm`: `suspE m ∘ Σ i_m = i_{m+1} ∘ suspF m` strictly on the nose.
3. `hsuspF_loop`: `(suspF m)^*(psiLoopClass (m+1) i) = σ.susp (psiLoopClass m i)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.RotSq

private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega

/-- Coordinate suspension map `Σ K_m → emSpace ((m + 1) + psiDeg i)` translated so that both
suspension poles and the basepoint line `(y_m, t)` map strictly to `y_{m+1} i`. -/
private noncomputable def epsKCoord (m : ℕ)
    (y_m : ∀ j : Fin 3, emSpace (m + psiDeg j))
    (y_next : ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) (i : Fin 3) :
    C(Suspension (∀ j : Fin 3, emSpace (m + psiDeg j)), emSpace ((m + 1) + psiDeg i)) :=
  (translateEM ((m + 1) + psiDeg i) (y_next i)).comp
    ((emSpaceCast (by omega : (m + psiDeg i) + 1 = (m + 1) + psiDeg i)).comp
      ((suspEps (m + psiDeg i)).comp
        (suspMap ((translateEM (m + psiDeg i) (y_m i)).comp (emPsiProdProj m i)))))

private lemma translateEM_apply (n : ℕ) (b₀ x : emSpace n) :
    translateEM n b₀ x = emAdd n (x, b₀) := rfl

private lemma suspMap_mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (t : unitInterval) :
    suspMap f (Quot.mk SuspRel (x, t)) = Quot.mk SuspRel (f x, t) := rfl

private lemma epsKCoord_pole_zero (m : ℕ)
    (y_m : ∀ j : Fin 3, emSpace (m + psiDeg j))
    (y_next : ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) (i : Fin 3)
    (z : ∀ j : Fin 3, emSpace (m + psiDeg j)) :
    epsKCoord m y_m y_next i (Quot.mk SuspRel (z, 0)) = y_next i := by
  simp only [epsKCoord, ContinuousMap.comp_apply, suspMap_mk, translateEM_apply]
  rw [suspEps_pole_zero, emSpaceCast_basepoint, emAdd_zero_left]

private lemma epsKCoord_pole_one (m : ℕ)
    (y_m : ∀ j : Fin 3, emSpace (m + psiDeg j))
    (y_next : ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) (i : Fin 3)
    (z : ∀ j : Fin 3, emSpace (m + psiDeg j)) :
    epsKCoord m y_m y_next i (Quot.mk SuspRel (z, 1)) = y_next i := by
  simp only [epsKCoord, ContinuousMap.comp_apply, suspMap_mk, translateEM_apply]
  rw [suspEps_pole_one, emSpaceCast_basepoint, emAdd_zero_left]

private lemma epsKCoord_basepoint (m : ℕ) (hm : 1 ≤ m)
    (y_m : ∀ j : Fin 3, emSpace (m + psiDeg j))
    (y_next : ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) (i : Fin 3)
    (t : unitInterval) :
    epsKCoord m y_m y_next i (Quot.mk SuspRel (y_m, t)) = y_next i := by
  simp only [epsKCoord, ContinuousMap.comp_apply, suspMap_mk, translateEM_apply, emPsiProdProj,
    ContinuousMap.coe_mk]
  rw [emAdd_self, suspEps_basepoint (m + psiDeg i) (by have := psiDeg_pos i; omega) t,
    emSpaceCast_basepoint, emAdd_zero_left]

private lemma cohomologyMap_epsKCoord (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) (m : ℕ) (hm : 1 ≤ m)
    (y_m : ∀ j : Fin 3, emSpace (m + psiDeg j))
    (y_next : ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) (i : Fin 3) :
    cohomologyMap (epsKCoord m y_m y_next i) ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i)) =
      cohomologyCast (by omega : (m + psiDeg i) + 1 = (m + 1) + psiDeg i)
        (σ.susp (m + psiDeg i) (by have := psiDeg_pos i; omega)
          (cohomologyMap (emPsiProdProj m i) (m + psiDeg i) (ι.ι (m + psiDeg i)))) := by
  have hpos := psiDeg_pos i
  dsimp only [epsKCoord]
  rw [cohomologyMap_comp_apply, cohomologyMap_translateEM ι ((m + 1) + psiDeg i) (by omega),
    cohomologyMap_comp_apply, cohomologyMap_emSpaceCast ι (by omega : (m + psiDeg i) + 1 = (m + 1) + psiDeg i),
    cohomologyMap_cast_apply, cohomologyMap_comp_apply,
    suspEps_pullback_eq_susp S σ ι (m + psiDeg i) (by omega),
    ← hσ.natural _ (m + psiDeg i) (by omega),
    cohomologyMap_comp_apply, cohomologyMap_translateEM ι (m + psiDeg i) (by omega)]

/-- Product suspension map `Σ K_m → K_{m+1}`. -/
private noncomputable def epsK (m : ℕ)
    (y_m : ∀ j : Fin 3, emSpace (m + psiDeg j))
    (y_next : ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) :
    C(Suspension (∀ j : Fin 3, emSpace (m + psiDeg j)),
      ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) where
  toFun z i := epsKCoord m y_m y_next i z
  continuous_toFun := continuous_pi fun i => (epsKCoord m y_m y_next i).continuous

/-- Basepoint-normalized rel-poles homotopy `H'_i : I × Σ B_m → emSpace ((m + 1) + psiDeg i)`
from `emBasepoint` to `emAdd (g₁, g₂)` satisfying `H'_i (s, [b_m, t]) = emBasepoint`. -/
private lemma exists_normalized_diff_htpy
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m)
    (k_m : C(emSpace m, ∀ j : Fin 3, emSpace (m + psiDeg j)))
    (k_next : C(emSpace (m + 1), ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)))
    (hk_m : ∀ i : Fin 3,
      cohomologyMap ((emPsiProdProj m i).comp k_m) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        S.sq (psiDeg i) m (ι.ι m))
    (hk_next : ∀ i : Fin 3,
      cohomologyMap ((emPsiProdProj (m + 1) i).comp k_next) ((m + 1) + psiDeg i)
          (ι.ι ((m + 1) + psiDeg i)) =
        S.sq (psiDeg i) (m + 1) (ι.ι (m + 1)))
    (i : Fin 3) :
    let q := (m + 1) + psiDeg i
    let g₁ : C(Suspension (emSpace m), emSpace q) :=
      ((emPsiProdProj (m + 1) i).comp k_next).comp (suspEps m)
    let g₂ : C(Suspension (emSpace m), emSpace q) :=
      (epsKCoord m (k_m (emBasepoint m)) (k_next (emBasepoint (m + 1))) i).comp (suspMap k_m)
    let h : C(Suspension (emSpace m), emSpace q) := (emAdd q).comp (g₁.prodMk g₂)
    ∃ H' : ContinuousMap.Homotopy (ContinuousMap.const (Suspension (emSpace m)) (emBasepoint q)) h,
      (∀ s x, H' (s, Quot.mk SuspRel (x, 0)) = emBasepoint q ∧
              H' (s, Quot.mk SuspRel (x, 1)) = emBasepoint q) ∧
      (∀ s t, H' (s, Quot.mk SuspRel (emBasepoint m, t)) = emBasepoint q) := by
  intro q g₁ g₂ h
  have hpos := psiDeg_pos i
  have hq2 : 2 ≤ q := by dsimp only [q]; omega
  have hg₁_poles : ∀ x, g₁ (Quot.mk SuspRel (x, 0)) = k_next (emBasepoint (m + 1)) i ∧
      g₁ (Quot.mk SuspRel (x, 1)) = k_next (emBasepoint (m + 1)) i := fun x =>
    ⟨by change k_next (suspEps m (Quot.mk SuspRel (x, 0))) i = _; rw [suspEps_pole_zero],
     by change k_next (suspEps m (Quot.mk SuspRel (x, 1))) i = _; rw [suspEps_pole_one]⟩
  have hg₂_poles : ∀ x, g₂ (Quot.mk SuspRel (x, 0)) = k_next (emBasepoint (m + 1)) i ∧
      g₂ (Quot.mk SuspRel (x, 1)) = k_next (emBasepoint (m + 1)) i := fun x =>
    ⟨by dsimp only [g₂]; rw [ContinuousMap.comp_apply, suspMap_mk]
        exact epsKCoord_pole_zero m _ _ i (k_m x),
     by dsimp only [g₂]; rw [ContinuousMap.comp_apply, suspMap_mk]
        exact epsKCoord_pole_one m _ _ i (k_m x)⟩
  have hh_poles : ∀ x, h (Quot.mk SuspRel (x, 0)) = emBasepoint q ∧
      h (Quot.mk SuspRel (x, 1)) = emBasepoint q := fun x =>
    ⟨by change emAdd q (g₁ _, g₂ _) = _; rw [(hg₁_poles x).1, (hg₂_poles x).1, emAdd_self],
     by change emAdd q (g₁ _, g₂ _) = _; rw [(hg₁_poles x).2, (hg₂_poles x).2, emAdd_self]⟩
  have hh_base : ∀ t, h (Quot.mk SuspRel (emBasepoint m, t)) = emBasepoint q := fun t => by
    have h1 : g₁ (Quot.mk SuspRel (emBasepoint m, t)) = k_next (emBasepoint (m + 1)) i := by
      change k_next (suspEps m (Quot.mk SuspRel (emBasepoint m, t))) i = _
      rw [suspEps_basepoint m hm t]
    have h2 : g₂ (Quot.mk SuspRel (emBasepoint m, t)) = k_next (emBasepoint (m + 1)) i := by
      dsimp only [g₂]; rw [ContinuousMap.comp_apply, suspMap_mk]
      exact epsKCoord_basepoint m hm _ _ i t
    change emAdd q (g₁ _, g₂ _) = _
    rw [h1, h2, emAdd_self]
  have hcohom_eq : cohomologyMap g₁ q (ι.ι q) = cohomologyMap g₂ q (ι.ι q) := by
    have h1 : cohomologyMap g₁ q (ι.ι q) = S.sq (psiDeg i) (m + 1) (σ.susp m hm (ι.ι m)) := by
      dsimp only [g₁]
      rw [cohomologyMap_comp_apply, hk_next i, ← hS.natural, suspEps_pullback_eq_susp S σ ι m hm]
    have h2 : cohomologyMap g₂ q (ι.ι q) = S.sq (psiDeg i) (m + 1) (σ.susp m hm (ι.ι m)) := by
      dsimp only [g₂]
      rw [cohomologyMap_comp_apply, cohomologyMap_epsKCoord S σ hσ ι m hm _ _ i,
        cohomologyMap_cast_apply, ← hσ.natural k_m (m + psiDeg i) (by omega),
        ← cohomologyMap_comp_apply, hk_m i, hσ.props.susp_sq (psiDeg i) m hm (ι.ι m)]
    rw [h1, h2]
  have hh_cohom : cohomologyMap h q (ι.ι q) = 0 := by
    dsimp only [h]
    rw [cohomologyMap_emAdd_prodMk ι q (by omega) g₁ g₂, hcohom_eq]
    have hadd_self : ∀ a : SingCohomology (Suspension (emSpace m)) q, a + a = 0 := fun a => by
      rw [← one_smul (ZMod 2) a, ← add_smul, show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul]
    exact hadd_self _
  obtain ⟨H, hH_poles⟩ := psiSuspEMNullHtpy ι (emSimpSet m) q hq2 (emBasepoint q) h hh_poles hh_cohom
  let cMap : C(Suspension (emSpace m), Suspension (emSpace m)) :=
    suspMap (ContinuousMap.const (emSpace m) (emBasepoint m))
  let H' : ContinuousMap.Homotopy (ContinuousMap.const (Suspension (emSpace m)) (emBasepoint q)) h :=
    { toFun := fun p => emAdd q (H p, H (p.1, cMap p.2))
      continuous_toFun :=
        (emAdd q).continuous.comp
          (H.continuous.prod_mk (H.continuous.comp (continuous_fst.prod_mk (cMap.continuous.comp continuous_snd))))
      map_zero_left := fun z => by
        change emAdd q (H (0, z), H (0, cMap z)) = emBasepoint q
        rw [H.apply_zero z, H.apply_zero (cMap z)]
        exact emAdd_self q (emBasepoint q)
      map_one_left := fun z => by
        change emAdd q (H (1, z), H (1, cMap z)) = h z
        rw [H.apply_one z, H.apply_one (cMap z)]
        have hc : h (cMap z) = emBasepoint q := by
          refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
          dsimp only [cMap, suspMap, ContinuousMap.coe_mk, ContinuousMap.const_apply]
          exact hh_base t
        rw [hc, emAdd_zero_right] }
  refine ⟨H', ?_, ?_⟩
  · intro s x
    constructor
    · change emAdd q (H (s, Quot.mk SuspRel (x, 0)), H (s, Quot.mk SuspRel (emBasepoint m, 0))) = emBasepoint q
      rw [(hH_poles s x).1, (hH_poles s (emBasepoint m)).1, emAdd_self]
    · change emAdd q (H (s, Quot.mk SuspRel (x, 1)), H (s, Quot.mk SuspRel (emBasepoint m, 1))) = emBasepoint q
      rw [(hH_poles s x).2, (hH_poles s (emBasepoint m)).2, emAdd_self]
  · intro s t
    change emAdd q (H (s, Quot.mk SuspRel (emBasepoint m, t)),
      H (s, Quot.mk SuspRel (emBasepoint m, t))) = emBasepoint q
    exact emAdd_self q _

/-- Construction of `suspE` and `suspF` at a single degree `m ≥ 1`. -/
private lemma build_susp_step
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m)
    (k_m : C(emSpace m, ∀ j : Fin 3, emSpace (m + psiDeg j)))
    (k_next : C(emSpace (m + 1), ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)))
    (hk_m : ∀ i : Fin 3,
      cohomologyMap ((emPsiProdProj m i).comp k_m) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        S.sq (psiDeg i) m (ι.ι m))
    (hk_next : ∀ i : Fin 3,
      cohomologyMap ((emPsiProdProj (m + 1) i).comp k_next) ((m + 1) + psiDeg i)
          (ι.ι ((m + 1) + psiDeg i)) =
        S.sq (psiDeg i) (m + 1) (ι.ι (m + 1))) :
    ∃ (suspE : C(Suspension (HomotopyFiber k_m (k_m (emBasepoint m))),
          HomotopyFiber k_next (k_next (emBasepoint (m + 1)))))
      (suspF : C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 3, emSpace (m + psiDeg j)) (k_m (emBasepoint m))),
          HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) (k_next (emBasepoint (m + 1))))),
      (cohomologyMap ((homotopyFiberProj _ _).comp suspE) (m + 1) (ι.ι (m + 1)) =
        σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))) ∧
      (∀ (q : ℕ) (x : SingCohomology (HomotopyFiber k_next (k_next (emBasepoint (m + 1)))) q),
        cohomologyMap (suspE.comp (suspMap (homotopyFiberIncl k_m (emBasepoint m)))) q x =
          cohomologyMap ((homotopyFiberIncl k_next (emBasepoint (m + 1))).comp suspF) q x) ∧
      (∀ i : Fin 3,
        cohomologyMap suspF ((m + 1) + psiDeg i - 1)
            (psiLoopClass S σ ι (m + 1) (one_le_add_right hm) (k_next (emBasepoint (m + 1))) i) =
          cohomologyCast
            (by have := psiDeg_pos i; omega : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1)
            (σ.susp (m + psiDeg i - 1) (by have := psiDeg_pos i; omega)
              (psiLoopClass S σ ι m hm (k_m (emBasepoint m)) i))) := by
  let y_m := k_m (emBasepoint m)
  let y_next := k_next (emBasepoint (m + 1))
  let E_m := HomotopyFiber k_m y_m
  let E_next := HomotopyFiber k_next y_next
  let F_m := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 3, emSpace (m + psiDeg j)) y_m
  let F_next := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) y_next
  let hH := fun i : Fin 3 =>
    Classical.choose (exists_normalized_diff_htpy S σ hS hσ ι m hm k_m k_next hk_m hk_next i)
  have hH_spec : ∀ i : Fin 3,
      (∀ s x, hH i (s, Quot.mk SuspRel (x, 0)) = emBasepoint ((m + 1) + psiDeg i) ∧
              hH i (s, Quot.mk SuspRel (x, 1)) = emBasepoint ((m + 1) + psiDeg i)) ∧
      (∀ s t, hH i (s, Quot.mk SuspRel (emBasepoint m, t)) = emBasepoint ((m + 1) + psiDeg i)) :=
    fun i => Classical.choose_spec (exists_normalized_diff_htpy S σ hS hσ ι m hm k_m k_next hk_m hk_next i)
  -- Construct `suspE : Suspension E_m → E_next`
  let pathRawE : C((E_m × unitInterval) × unitInterval, ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) :=
    ⟨fun p i =>
      emAdd ((m + 1) + psiDeg i)
        (epsKCoord m y_m y_next i (Quot.mk SuspRel (p.1.1.1.2 p.2, p.1.2)),
         hH i (p.2, Quot.mk SuspRel (p.1.1.1.1, p.1.2))),
     continuous_pi fun i =>
       (emAdd _).continuous.comp
         (((epsKCoord m y_m y_next i).continuous.comp
            (continuous_quot_mk.comp
              ((ContinuousEval.continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prod_mk
                  continuous_snd)).prod_mk
                (continuous_snd.comp continuous_fst)))).prod_mk
          ((hH i).continuous.comp
            (continuous_snd.prod_mk
              (continuous_quot_mk.comp
                ((continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prod_mk
                  (continuous_snd.comp continuous_fst))))))⟩
  let suspE : C(Suspension E_m, E_next) :=
    ⟨Quot.lift
      (fun p : E_m × unitInterval =>
        (⟨(suspEps m (Quot.mk SuspRel (p.1.1.1, p.2)), ContinuousMap.curry pathRawE p),
          ⟨funext fun i => by
            change emAdd _ (epsKCoord m y_m y_next i (Quot.mk SuspRel (p.1.1.2 0, p.2)),
              hH i (0, Quot.mk SuspRel (p.1.1.1, p.2))) = y_next i
            rw [p.1.2.1, epsKCoord_basepoint m hm y_m y_next i p.2, (hH i).apply_zero]
            exact emAdd_zero_right _ _,
           funext fun i => by
            change emAdd _ (epsKCoord m y_m y_next i (Quot.mk SuspRel (p.1.1.2 1, p.2)),
              hH i (1, Quot.mk SuspRel (p.1.1.1, p.2))) = k_next (suspEps m (Quot.mk SuspRel (p.1.1.1, p.2))) i
            rw [p.1.2.2, (hH i).apply_one]
            simp only [ContinuousMap.comp_apply, ContinuousMap.prodMk, ContinuousMap.coe_mk,
              suspMap_mk, emPsiProdProj]
            rw [emAdd_comm, emAdd_cancel_right]⟩⟩ : E_next))
      (by
        intro a b hr
        cases hr with
        | zero e₁ e₂ =>
          apply Subtype.ext; apply Prod.ext
          · exact (suspEps_pole_zero m e₁.1.1).trans (suspEps_pole_zero m e₂.1.1).symm
          · ext s i
            change emAdd _ (epsKCoord m y_m y_next i (Quot.mk SuspRel (e₁.1.2 s, 0)),
              hH i (s, Quot.mk SuspRel (e₁.1.1, 0))) =
              emAdd _ (epsKCoord m y_m y_next i (Quot.mk SuspRel (e₂.1.2 s, 0)),
                hH i (s, Quot.mk SuspRel (e₂.1.1, 0)))
            rw [epsKCoord_pole_zero, epsKCoord_pole_zero, (hH_spec i).1 s e₁.1.1 |>.1,
              (hH_spec i).1 s e₂.1.1 |>.1]
        | one e₁ e₂ =>
          apply Subtype.ext; apply Prod.ext
          · exact (suspEps_pole_one m e₁.1.1).trans (suspEps_pole_one m e₂.1.1).symm
          · ext s i
            change emAdd _ (epsKCoord m y_m y_next i (Quot.mk SuspRel (e₁.1.2 s, 1)),
              hH i (s, Quot.mk SuspRel (e₁.1.1, 1))) =
              emAdd _ (epsKCoord m y_m y_next i (Quot.mk SuspRel (e₂.1.2 s, 1)),
                hH i (s, Quot.mk SuspRel (e₂.1.1, 1)))
            rw [epsKCoord_pole_one, epsKCoord_pole_one, (hH_spec i).1 s e₁.1.1 |>.2,
              (hH_spec i).1 s e₂.1.1 |>.2]),
     continuous_quot_lift _
       (Continuous.subtype_mk
         (((suspEps m).continuous.comp
           (continuous_quot_mk.comp
             ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))).prod_mk
          (ContinuousMap.curry pathRawE).continuous) _)⟩
  -- Construct `suspF : Suspension F_m → F_next`
  let pathRawF : C((F_m × unitInterval) × unitInterval, ∀ j : Fin 3, emSpace ((m + 1) + psiDeg j)) :=
    ⟨fun p => epsK m y_m y_next (Quot.mk SuspRel (p.1.1.1 p.2, p.1.2)),
     (epsK m y_m y_next).continuous.comp
       (continuous_quot_mk.comp
         ((ContinuousEval.continuous_eval.comp
           ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)).prod_mk
          (continuous_snd.comp continuous_fst)))⟩
  let suspF : C(Suspension F_m, F_next) :=
    ⟨Quot.lift
      (fun p : F_m × unitInterval =>
        (⟨ContinuousMap.curry pathRawF p,
          ⟨funext fun i => by
            change epsKCoord m y_m y_next i (Quot.mk SuspRel (p.1.1 0, p.2)) = y_next i
            rw [p.1.2.1]; exact epsKCoord_basepoint m hm y_m y_next i p.2,
           funext fun i => by
            change epsKCoord m y_m y_next i (Quot.mk SuspRel (p.1.1 1, p.2)) = y_next i
            rw [p.1.2.2]; exact epsKCoord_basepoint m hm y_m y_next i p.2⟩⟩ : F_next))
      (by
        intro a b hr
        cases hr with
        | zero γ₁ γ₂ =>
          apply Subtype.ext; ext s i
          change epsKCoord m y_m y_next i (Quot.mk SuspRel (γ₁.1 s, 0)) =
            epsKCoord m y_m y_next i (Quot.mk SuspRel (γ₂.1 s, 0))
          rw [epsKCoord_pole_zero, epsKCoord_pole_zero]
        | one γ₁ γ₂ =>
          apply Subtype.ext; ext s i
          change epsKCoord m y_m y_next i (Quot.mk SuspRel (γ₁.1 s, 1)) =
            epsKCoord m y_m y_next i (Quot.mk SuspRel (γ₂.1 s, 1))
          rw [epsKCoord_pole_one, epsKCoord_pole_one]),
     continuous_quot_lift _ (Continuous.subtype_mk (ContinuousMap.curry pathRawF).continuous _)⟩
  have hsuspE_fst : ∀ e t, (suspE (Quot.mk SuspRel (e, t))).1.1 =
      suspEps m (Quot.mk SuspRel (e.1.1, t)) := fun e t => by
    simp only [suspE, ContinuousMap.coe_mk]
  have hsuspE_path : ∀ e t s i, (suspE (Quot.mk SuspRel (e, t))).1.2 s i =
      emAdd ((m + 1) + psiDeg i)
        (epsKCoord m y_m y_next i (Quot.mk SuspRel (e.1.2 s, t)),
         hH i (s, Quot.mk SuspRel (e.1.1, t))) := fun e t s i => by
    simp only [suspE, pathRawE, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
  have hsuspF_path : ∀ γ t s i, (suspF (Quot.mk SuspRel (γ, t))).1 s i =
      epsKCoord m y_m y_next i (Quot.mk SuspRel (γ.1 s, t)) := fun γ t s i => by
    simp only [suspF, pathRawF, epsK, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
  refine ⟨suspE, suspF, ?_, ?_, ?_⟩
  · -- 1. `hsuspE_proj`
    have hproj : (homotopyFiberProj k_next y_next).comp suspE =
        (suspEps m).comp (suspMap (homotopyFiberProj k_m y_m)) := by
      ext z; refine Quot.inductionOn z fun ⟨e, t⟩ => ?_
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, suspMap_mk]
      exact hsuspE_fst e t
    rw [hproj, cohomologyMap_comp_apply, suspEps_pullback_eq_susp S σ ι m hm,
      ← hσ.natural (homotopyFiberProj k_m y_m) m hm (ι.ι m)]
  · -- 2. `hsusp_comm` (strict equality of maps!)
    have hcomm : suspE.comp (suspMap (homotopyFiberIncl k_m (emBasepoint m))) =
        (homotopyFiberIncl k_next (emBasepoint (m + 1))).comp suspF := by
      ext z; refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
      apply Subtype.ext; apply Prod.ext
      · simp only [ContinuousMap.comp_apply, suspMap_mk, homotopyFiberIncl, suspE, suspF,
          ContinuousMap.coe_mk]
        exact suspEps_basepoint m hm t
      · ext s i
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, suspMap_mk]
        change (suspE (Quot.mk SuspRel (homotopyFiberIncl k_m (emBasepoint m) γ, t))).1.2 s i =
          (suspF (Quot.mk SuspRel (γ, t))).1 s i
        rw [hsuspE_path, hsuspF_path]
        change emAdd ((m + 1) + psiDeg i)
          (epsKCoord m y_m y_next i (Quot.mk SuspRel (γ.1 s, t)),
           hH i (s, Quot.mk SuspRel (emBasepoint m, t))) =
          epsKCoord m y_m y_next i (Quot.mk SuspRel (γ.1 s, t))
        rw [(hH_spec i).2 s t, emAdd_zero_right]
    intro q x; rw [hcomm]
  · -- 3. `hsuspF_loop`
    intro i
    have hpos := psiDeg_pos i
    have hdeg1 : (m + psiDeg i - 1) + 1 = m + psiDeg i := by omega
    have hdeg2 : ((m + 1) + psiDeg i - 1) + 1 = (m + 1) + psiDeg i := by omega
    have hdeg3 : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1 := by omega
    have hdeg4 : (m + psiDeg i) + 1 = (m + 1) + psiDeg i := by omega
    -- Apply the bijection `σ.susp ((m + 1) + psiDeg i - 1)` to both sides
    apply (σ.susp ((m + 1) + psiDeg i - 1) (by omega)).injective
    -- LHS after applying `σ.susp`:
    have hLHS : σ.susp ((m + 1) + psiDeg i - 1) (by omega)
        (cohomologyMap suspF ((m + 1) + psiDeg i - 1)
          (psiLoopClass S σ ι (m + 1) (one_le_add_right hm) y_next i)) =
        cohomologyCast hdeg2.symm
          (cohomologyMap (((emPsiProdProj (m + 1) i).comp (evalLoop _ y_next)).comp (suspMap suspF))
            ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i))) := by
      rw [hσ.natural suspF ((m + 1) + psiDeg i - 1) (by omega)]
      dsimp only [psiLoopClass]
      rw [(σ.susp ((m + 1) + psiDeg i - 1) (by omega)).apply_symm_apply,
        cohomologyMap_cast_apply]
      congr 1
      rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply, cohomologyMap_comp_apply]
    -- RHS after applying `σ.susp`:
    have hRHS : σ.susp ((m + 1) + psiDeg i - 1) (by omega)
        (cohomologyCast hdeg3
          (σ.susp (m + psiDeg i - 1) (by omega) (psiLoopClass S σ ι m hm y_m i))) =
        cohomologyCast hdeg2.symm
          (cohomologyMap ((epsKCoord m y_m y_next i).comp (suspMap (evalLoop _ y_m)))
            ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i))) := by
      rw [susp_cast σ hdeg3 (by omega)]
      dsimp only [psiLoopClass]
      rw [(σ.susp (m + psiDeg i - 1) (by omega)).apply_symm_apply,
        susp_cast σ hdeg1.symm (by omega), cohomologyCast_trans_apply,
        hσ.natural ((emPsiProdProj m i).comp (evalLoop _ y_m)) (m + psiDeg i) (by omega)]
      rw [cohomologyMap_comp_apply, cohomologyMap_epsKCoord S σ hσ ι m hm y_m y_next i,
        cohomologyMap_cast_apply, cohomologyCast_trans_apply,
        ← hσ.natural (evalLoop _ y_m) (m + psiDeg i) (by omega),
        ← cohomologyMap_comp_apply, ← hσ.natural ((emPsiProdProj m i).comp (evalLoop _ y_m)) (m + psiDeg i) (by omega)]
    rw [hLHS, hRHS]
    congr 1
    -- Now compare `Map1 = proj_i ∘ evalLoop_{m+1} ∘ suspMap suspF` and `Map2 = epsKCoord_i ∘ suspMap evalLoop_m`
    let f : C(F_m × (unitInterval × unitInterval), emSpace ((m + 1) + psiDeg i)) :=
      ⟨fun p => epsKCoord m y_m y_next i (Quot.mk SuspRel (p.1.1 p.2.1, p.2.2)),
       (epsKCoord m y_m y_next i).continuous.comp
         (continuous_quot_mk.comp
           ((ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp continuous_fst).prod_mk (continuous_fst.comp continuous_snd))).prod_mk
            (continuous_snd.comp continuous_snd)))⟩
    have hf_bdry : ∀ γ t s, (t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1) → f (γ, (t, s)) = y_next i := by
      intro γ t s hts
      simp only [f, ContinuousMap.coe_mk]
      rcases hts with rfl | rfl | rfl | rfl
      · rw [γ.2.1]; exact epsKCoord_basepoint m hm y_m y_next i s
      · rw [γ.2.2]; exact epsKCoord_basepoint m hm y_m y_next i s
      · exact epsKCoord_pole_zero m y_m y_next i (γ.1 t)
      · exact epsKCoord_pole_one m y_m y_next i (γ.1 t)
    let M1 : C(Suspension (Suspension F_m), emSpace ((m + 1) + psiDeg i)) :=
      ((emPsiProdProj (m + 1) i).comp (evalLoop _ y_next)).comp (suspMap suspF)
    let M2 : C(Suspension (Suspension F_m), emSpace ((m + 1) + psiDeg i)) :=
      (epsKCoord m y_m y_next i).comp (suspMap (evalLoop _ y_m))
    let M3 : C(Suspension (Suspension F_m), emSpace ((m + 1) + psiDeg i)) :=
      M1.comp (suspMap (suspFlip F_m))
    have hHrot : ContinuousMap.Homotopy M2 M3 :=
      doubleSusp_rot_homotopy (y_next i) f hf_bdry M2 M3
        (fun γ t s => by
          simp only [M2, ContinuousMap.comp_apply, suspMap_mk, evalLoop, f, ContinuousMap.coe_mk])
        (fun γ t s => by
          simp only [M3, M1, ContinuousMap.comp_apply, suspMap_mk, suspFlip, evalLoop,
            emPsiProdProj, f, ContinuousMap.coe_mk]
          exact hsuspF_path γ (unitInterval.symm t) s i)
    have hM2_M3 : cohomologyMap M2 ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i)) =
        cohomologyMap M3 ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i)) :=
      congrFun (congrArg DFunLike.coe (homotopy_invariance hHrot ((m + 1) + psiDeg i)))
        (ι.ι ((m + 1) + psiDeg i))
    have hM1_eq : M1 = M3.comp (suspMap (suspFlip F_m)) := by
      ext w
      refine Quot.inductionOn w fun ⟨z, s⟩ => ?_
      simp only [M3, ContinuousMap.comp_apply, suspMap_mk]
      have hff : suspFlip F_m (suspFlip F_m z) = z :=
        congrFun (congrArg DFunLike.coe (suspFlip_comp_self F_m)) z
      rw [hff]
    have hM2_is_susp : cohomologyMap M2 ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i)) =
        cohomologyCast hdeg4
          (σ.susp (m + psiDeg i) (by omega)
            (cohomologyCast hdeg1
              (σ.susp (m + psiDeg i - 1) (by omega) (psiLoopClass S σ ι m hm y_m i)))) := by
      dsimp only [M2, psiLoopClass]
      rw [cohomologyMap_comp_apply, cohomologyMap_epsKCoord S σ hσ ι m hm y_m y_next i,
        cohomologyMap_cast_apply, ← hσ.natural (evalLoop _ y_m) (m + psiDeg i) (by omega),
        (σ.susp (m + psiDeg i - 1) (by omega)).apply_symm_apply,
        cohomologyCast_trans_apply, cohomologyCast_rfl_apply, ← cohomologyMap_comp_apply]
    change cohomologyMap M1 ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i)) =
      cohomologyMap M2 ((m + 1) + psiDeg i) (ι.ι ((m + 1) + psiDeg i))
    rw [hM1_eq, cohomologyMap_comp_apply, ← hM2_M3, hM2_is_susp, cohomologyMap_cast_apply,
      ← hσ.natural (suspFlip F_m) (m + psiDeg i) (by omega),
      cohomologyMap_cast_apply, cohomologyMap_suspFlip_eq_id hσ ι (m + psiDeg i - 1) (by omega)]

/-- Proof of `KMapSuspTowerExistsPsi`: compatible suspension maps `suspE` and `suspF` on any
classifying map family `kMap` for `Ψ`. -/
theorem kMapSuspTowerExistsPsi : KMapSuspTowerExistsPsi := by
  intro S σ hS hσ ι kMap hkMap
  let step := fun (m : ℕ) (hm : 1 ≤ m) =>
    build_susp_step S σ hS hσ ι m hm (kMap m hm) (kMap (m + 1) (one_le_add_right hm))
      (hkMap m hm) (hkMap (m + 1) (one_le_add_right hm))
  refine ⟨fun m hm => Classical.choose (step m hm),
          fun m hm => Classical.choose (Classical.choose_spec (step m hm)),
          fun m hm => (Classical.choose_spec (Classical.choose_spec (step m hm))).1,
          fun m hm => (Classical.choose_spec (Classical.choose_spec (step m hm))).2.1,
          fun m hm => (Classical.choose_spec (Classical.choose_spec (step m hm))).2.2⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.Basic
