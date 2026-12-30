import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

def seg (a b : ℝ) (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (a * (t : ℝ) + b)

lemma continuous_seg (a b : ℝ) : Continuous (seg a b) :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).add continuous_const)

lemma seg_eq_zero_of_le {a b : ℝ} {t : unitInterval} (h : a * (t : ℝ) + b ≤ 0) :
    seg a b t = 0 := by
  unfold seg
  exact Set.projIcc_of_le_left zero_le_one h

lemma seg_eq_one_of_ge {a b : ℝ} {t : unitInterval} (h : 1 ≤ a * (t : ℝ) + b) :
    seg a b t = 1 := by
  unfold seg
  exact Set.projIcc_of_right_le zero_le_one h

def concat3Fun {K : Type} (c₁ c₂ c₃ : unitInterval → K) (t : unitInterval) : K :=
  if (t : ℝ) ≤ (1 : ℝ) / 3 then c₁ (seg 3 0 t)
  else if (t : ℝ) ≤ (2 : ℝ) / 3 then c₂ (seg 3 (-1) t)
  else c₃ (seg 3 (-2) t)

lemma continuous_concat3 {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    (c₁ c₂ c₃ : X → unitInterval → K)
    (h1 : Continuous (fun p : X × unitInterval => c₁ p.1 p.2))
    (h2 : Continuous (fun p : X × unitInterval => c₂ p.1 p.2))
    (h3 : Continuous (fun p : X × unitInterval => c₃ p.1 p.2))
    (h12 : ∀ x, c₁ x 1 = c₂ x 0)
    (h23 : ∀ x, c₂ x 1 = c₃ x 0) :
    Continuous (fun p : X × unitInterval => concat3Fun (c₁ p.1) (c₂ p.1) (c₃ p.1) p.2) := by
  unfold concat3Fun
  refine Continuous.if_le
    (h1.comp (continuous_fst.prod_mk ((continuous_seg 3 0).comp continuous_snd)))
    (Continuous.if_le
      (h2.comp (continuous_fst.prod_mk ((continuous_seg 3 (-1)).comp continuous_snd)))
      (h3.comp (continuous_fst.prod_mk ((continuous_seg 3 (-2)).comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun p hp => by
        have hseg2 : seg 3 (-1) p.2 = 1 := seg_eq_one_of_ge (by linarith)
        have hseg3 : seg 3 (-2) p.2 = 0 := seg_eq_zero_of_le (by linarith)
        rw [hseg2, hseg3, h23]))
    (continuous_subtype_val.comp continuous_snd) continuous_const
    (fun p hp => by
      have hle : (p.2 : ℝ) ≤ (2 : ℝ) / 3 := by linarith
      rw [if_pos hle]
      have hseg1 : seg 3 0 p.2 = 1 := seg_eq_one_of_ge (by linarith)
      have hseg2 : seg 3 (-1) p.2 = 0 := seg_eq_zero_of_le (by linarith)
      rw [hseg1, hseg2, h12])

lemma concat3Fun_zero {K : Type} (c₁ c₂ c₃ : unitInterval → K) :
    concat3Fun c₁ c₂ c₃ 0 = c₁ 0 := by
  unfold concat3Fun
  rw [if_pos (by norm_num : ((0 : unitInterval) : ℝ) ≤ (1 : ℝ) / 3)]
  have h0 : seg 3 0 0 = 0 := seg_eq_zero_of_le (by norm_num)
  rw [h0]

lemma concat3Fun_one {K : Type} (c₁ c₂ c₃ : unitInterval → K) :
    concat3Fun c₁ c₂ c₃ 1 = c₃ 1 := by
  unfold concat3Fun
  rw [if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ (1 : ℝ) / 3),
    if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ (2 : ℝ) / 3)]
  have h1 : seg 3 (-2) 1 = 1 := seg_eq_one_of_ge (by norm_num)
  rw [h1]

lemma continuous_susp_homotopy {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    (F : unitInterval × (X × unitInterval) → K)
    (hF : Continuous F)
    (hlift : ∀ s a b, SuspRel a b → F (s, a) = F (s, b)) :
    Continuous (fun p : unitInterval × Suspension X =>
      Quot.lift (fun x => F (p.1, x)) (hlift p.1) p.2) := by
  let g0 : X × unitInterval → C(unitInterval, K) :=
    fun x => ⟨fun s => F (s, x), hF.comp (continuous_id.prod_mk continuous_const)⟩
  have hg0 : Continuous g0 :=
    ContinuousMap.continuous_of_continuous_uncurry g0 (hF.comp continuous_swap)
  let g : Suspension X → C(unitInterval, K) :=
    Quot.lift g0 (fun a b hr => by ext s; exact hlift s a b hr)
  have hg : Continuous g := continuous_quot_lift _ hg0
  have heq : (fun p : unitInterval × Suspension X =>
      Quot.lift (fun x => F (p.1, x)) (hlift p.1) p.2) =
      fun p => (g p.2) p.1 := by
    funext ⟨s, z⟩
    refine Quot.inductionOn z fun x => by dsimp only [g, g0]; rfl
  rw [heq]
  exact ContinuousEval.continuous_eval.comp ((hg.comp continuous_snd).prod_mk continuous_fst)

def baseBridge {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) : C(unitInterval, K₂) where
  toFun t :=
    if (t : ℝ) ≤ (1 : ℝ) / 2 then k₂ (p (seg 2 0 t))
    else H (seg (-2) 2 t, x₀)
  continuous_toFun := by
    refine Continuous.if_le
      (k₂.continuous.comp (p.continuous.comp (continuous_seg 2 0)))
      (H.continuous.comp ((continuous_seg (-2) 2).prod_mk continuous_const))
      continuous_subtype_val continuous_const
      (fun t ht => by
        have h1 : seg 2 0 t = 1 := seg_eq_one_of_ge (by linarith)
        have h2 : seg (-2) 2 t = 1 := seg_eq_one_of_ge (by linarith)
        rw [h1, h2, p.target]
        exact (H.apply_one x₀).symm)

lemma baseBridge_zero {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) :
    baseBridge k₁ k₂ x₀ y₀ b h H p 0 = k₂ y₀ := by
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [if_pos (by norm_num)]
  have h0 : seg 2 0 0 = 0 := seg_eq_zero_of_le (by norm_num)
  rw [h0, p.source]

lemma baseBridge_one {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) :
    baseBridge k₁ k₂ x₀ y₀ b h H p 1 = h (k₁ x₀) := by
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [if_neg (by norm_num)]
  have h0 : seg (-2) 2 1 = 0 := seg_eq_zero_of_le (by norm_num)
  rw [h0]
  exact H.apply_zero x₀

lemma baseBridge_le_half {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    baseBridge k₁ k₂ x₀ y₀ b h H p t = k₂ (p (seg 2 0 t)) := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  exact if_pos ht

lemma baseBridge_gt_half {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) (t : unitInterval) (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    baseBridge k₁ k₂ x₀ y₀ b h H p t = H (seg (-2) 2 t, x₀) := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  exact if_neg ht

lemma baseBridge_seg3_zero {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) (u : unitInterval) :
    baseBridge k₁ k₂ x₀ y₀ b h H p
      ⟨1 - (u : ℝ) / 2, by linarith [u.2.2], by linarith [u.2.1]⟩ = H (u, x₀) := by
  by_cases hu0 : (u : ℝ) = 1
  · have hu1 : u = 1 := Subtype.ext hu0
    subst hu1
    have hle : ((⟨1 - ((1 : unitInterval) : ℝ) / 2,
        by linarith [(1 : unitInterval).2.2], by linarith [(1 : unitInterval).2.1]⟩ :
        unitInterval) : ℝ) ≤ 1 / 2 := by
      dsimp only; rw [Set.Icc.coe_one]; norm_num
    rw [baseBridge_le_half _ _ _ _ _ _ _ _ _ hle]
    have h2 : seg 2 0 ⟨1 - ((1 : unitInterval) : ℝ) / 2,
        by linarith [(1 : unitInterval).2.2], by linarith [(1 : unitInterval).2.1]⟩ = 1 :=
      seg_eq_one_of_ge (by dsimp only; rw [Set.Icc.coe_one]; norm_num)
    rw [h2, p.target, H.apply_one]; rfl
  · have hgt : ¬ (((⟨1 - (u : ℝ) / 2, by linarith [u.2.2], by linarith [u.2.1]⟩ :
        unitInterval) : ℝ) ≤ 1 / 2) := by
      have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu0
      dsimp only; linarith
    rw [baseBridge_gt_half _ _ _ _ _ _ _ _ _ hgt]
    congr 1
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    unfold seg
    have hval : (-2 : ℝ) * (1 - (u : ℝ) / 2) + 2 = (u : ℝ) := by ring
    simp only [hval]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one u.2)

def loopConj {K : Type} [TopologicalSpace K] {b₀ b₁ : K}
    (α : C(unitInterval, K)) (hα0 : α 0 = b₀) (hα1 : α 1 = b₁) :
    C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) where
  toFun δ :=
    ⟨⟨concat3Fun (fun t => α t) (fun t => δ.1 t) (fun t => α (unitInterval.symm t)),
      by
        have hc := continuous_concat3
          (X := Unit)
          (fun _ t => α t) (fun _ t => δ.1 t) (fun _ t => α (unitInterval.symm t))
          (α.continuous.comp continuous_snd)
          (δ.1.continuous.comp continuous_snd)
          (α.continuous.comp (unitInterval.continuous_symm.comp continuous_snd))
          (fun _ => by dsimp only; rw [hα1, δ.2.1])
          (fun _ => by dsimp only; rw [δ.2.2, unitInterval.symm_zero, hα1])
        exact hc.comp ((continuous_const (y := ())).prod_mk continuous_id)⟩,
     by
       constructor
       · dsimp only [ContinuousMap.coe_mk]
         rw [concat3Fun_zero, hα0]
       · dsimp only [ContinuousMap.coe_mk]
         rw [concat3Fun_one, unitInterval.symm_one, hα0]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_concat3
      (fun (_ : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁) t => α t)
      (fun δ t => δ.1 t)
      (fun _ t => α (unitInterval.symm t))
      (α.continuous.comp continuous_snd)
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
      (α.continuous.comp (unitInterval.continuous_symm.comp continuous_snd))
      (fun δ => by dsimp only; rw [hα1, δ.2.1])
      (fun δ => by dsimp only; rw [δ.2.2, unitInterval.symm_zero, hα1])

lemma evalLoop_comp_suspMap_loopConj_homotopic
    {K : Type} [TopologicalSpace K] {b₀ b₁ : K}
    (α : C(unitInterval, K)) (hα0 : α 0 = b₀) (hα1 : α 1 = b₁) :
    ContinuousMap.Homotopic
      ((evalLoop K b₀).comp (suspMap (loopConj α hα0 hα1)))
      (evalLoop K b₁) := by
  let mid : C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁), K) :=
    { toFun := Quot.lift (fun p : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁ × unitInterval => p.1.1 (seg 3 (-1) p.2)) (by
        intro a b h
        cases h with
        | zero δ₁ δ₂ =>
          have h0 : seg 3 (-1) 0 = 0 := seg_eq_zero_of_le (by norm_num)
          change δ₁.1 (seg 3 (-1) 0) = δ₂.1 (seg 3 (-1) 0)
          rw [h0, δ₁.2.1, δ₂.2.1]
        | one δ₁ δ₂ =>
          have h1 : seg 3 (-1) 1 = 1 := seg_eq_one_of_ge (by norm_num)
          change δ₁.1 (seg 3 (-1) 1) = δ₂.1 (seg 3 (-1) 1)
          rw [h1, δ₁.2.2, δ₂.2.2])
      continuous_toFun := by
        apply continuous_quot_lift
        exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prod_mk
            ((continuous_seg 3 (-1)).comp continuous_snd)) }
  let H1fun : unitInterval × (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁ × unitInterval) → K := fun p =>
    concat3Fun
      (fun u => α (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) + (1 - (p.1 : ℝ)) * (u : ℝ))))
      (fun u => p.2.1.1 u)
      (fun u => α (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) + (1 - (p.1 : ℝ)) * (1 - (u : ℝ)))))
      p.2.2
  have hH1_cont : Continuous H1fun := by
    have hc := continuous_concat3
      (X := unitInterval × HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁)
      (fun q u => α (Set.projIcc 0 1 zero_le_one ((q.1 : ℝ) + (1 - (q.1 : ℝ)) * (u : ℝ))))
      (fun q u => q.2.1 u)
      (fun q u => α (Set.projIcc 0 1 zero_le_one ((q.1 : ℝ) + (1 - (q.1 : ℝ)) * (1 - (u : ℝ)))))
      (α.continuous.comp (continuous_projIcc.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
          ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
            (continuous_subtype_val.comp continuous_snd)))))
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))
      (α.continuous.comp (continuous_projIcc.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
          ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))))
      (fun q => by
        dsimp only
        have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((q.1 : ℝ) + (1 - (q.1 : ℝ)) * ((1 : unitInterval) : ℝ)) = 1 := by
          apply Set.projIcc_of_right_le zero_le_one; norm_num
        rw [h1, hα1, q.2.2.1])
      (fun q => by
        dsimp only
        have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((q.1 : ℝ) + (1 - (q.1 : ℝ)) * (1 - ((0 : unitInterval) : ℝ))) = 1 := by
          apply Set.projIcc_of_right_le zero_le_one; norm_num
        rw [h1, hα1, q.2.2.2])
    exact hc.comp ((continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
      (continuous_snd.comp continuous_snd))
  have hH1_lift : ∀ s : unitInterval, ∀ a b : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁ × unitInterval,
      SuspRel a b → H1fun (s, a) = H1fun (s, b) := by
    intro s a b hr
    cases hr with
    | zero δ₁ δ₂ =>
      change concat3Fun _ _ _ 0 = concat3Fun _ _ _ 0
      rw [concat3Fun_zero, concat3Fun_zero]
    | one δ₁ δ₂ =>
      change concat3Fun _ _ _ 1 = concat3Fun _ _ _ 1
      rw [concat3Fun_one, concat3Fun_one]
  let H1 : ContinuousMap.Homotopy ((evalLoop K b₀).comp (suspMap (loopConj α hα0 hα1))) mid :=
    { toFun := fun p => Quot.lift (fun x => H1fun (p.1, x)) (hH1_lift p.1) p.2
      continuous_toFun := continuous_susp_homotopy H1fun hH1_cont hH1_lift
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨δ, t⟩ => ?_
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, evalLoop, suspMap, loopConj]
        dsimp only [H1fun]
        unfold concat3Fun
        split_ifs with h1 h2
        · dsimp only
          congr 1
          have hv : ((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) * ((seg 3 0 t : unitInterval) : ℝ) =
              ((seg 3 0 t : unitInterval) : ℝ) := by simp
          rw [hv]
          exact Set.projIcc_of_mem zero_le_one (seg 3 0 t).2
        · rfl
        · dsimp only
          congr 1
          apply Subtype.ext
          have h := (seg 3 (-2) t).2
          have hval : (0 : ℝ) + (1 - 0) * (1 - ((seg 3 (-2) t : unitInterval) : ℝ)) =
              1 - ((seg 3 (-2) t : unitInterval) : ℝ) := by ring
          simp only [Set.Icc.coe_zero, hval]
          exact congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨by linarith [h.2], by linarith [h.1]⟩)
      map_one_left := fun z => by
        refine Quot.inductionOn z fun ⟨δ, t⟩ => ?_
        simp only [ContinuousMap.coe_mk, mid]
        dsimp only [H1fun]
        unfold concat3Fun
        split_ifs with h1 h2
        · dsimp only
          have hs : Set.projIcc (0 : ℝ) 1 zero_le_one
              (((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) * ((seg 3 0 t : unitInterval) : ℝ)) = 1 := by
            apply Set.projIcc_of_right_le zero_le_one; norm_num
          have ht : seg 3 (-1) t = 0 := seg_eq_zero_of_le (by linarith)
          rw [hs, hα1, ht, δ.2.1]
        · rfl
        · dsimp only
          have hs : Set.projIcc (0 : ℝ) 1 zero_le_one
              (((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) * (1 - ((seg 3 (-2) t : unitInterval) : ℝ))) = 1 := by
            apply Set.projIcc_of_right_le zero_le_one; norm_num
          have ht : seg 3 (-1) t = 1 := seg_eq_one_of_ge (by linarith)
          rw [hs, hα1, ht, δ.2.2] }
  let H2fun : unitInterval × (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁ × unitInterval) → K := fun p =>
    p.2.1.1 (Set.projIcc 0 1 zero_le_one
      ((1 - (p.1 : ℝ)) * (3 * (p.2.2 : ℝ) - 1) + (p.1 : ℝ) * (p.2.2 : ℝ)))
  have hH2_cont : Continuous H2fun :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prod_mk
        ((continuous_projIcc (h := zero_le_one)).comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub
              continuous_const)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))))
  have hH2_lift : ∀ s : unitInterval, ∀ a b : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₁ × unitInterval,
      SuspRel a b → H2fun (s, a) = H2fun (s, b) := by
    intro s a b hr
    cases hr with
    | zero δ₁ δ₂ =>
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one
          ((1 - (s : ℝ)) * (3 * ((0 : unitInterval) : ℝ) - 1) + (s : ℝ) * ((0 : unitInterval) : ℝ)) = 0 := by
        apply Set.projIcc_of_le_left zero_le_one; simp only [Set.Icc.coe_zero]; linarith [s.2.2]
      change δ₁.1 _ = δ₂.1 _
      rw [h0, δ₁.2.1, δ₂.2.1]
    | one δ₁ δ₂ =>
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one
          ((1 - (s : ℝ)) * (3 * ((1 : unitInterval) : ℝ) - 1) + (s : ℝ) * ((1 : unitInterval) : ℝ)) = 1 := by
        apply Set.projIcc_of_right_le zero_le_one; simp only [Set.Icc.coe_one]; linarith [s.2.2]
      change δ₁.1 _ = δ₂.1 _
      rw [h1, δ₁.2.2, δ₂.2.2]
  let H2 : ContinuousMap.Homotopy mid (evalLoop K b₁) :=
    { toFun := fun p => Quot.lift (fun x => H2fun (p.1, x)) (hH2_lift p.1) p.2
      continuous_toFun := continuous_susp_homotopy H2fun hH2_cont hH2_lift
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨δ, t⟩ => ?_
        show δ.1 (Set.projIcc 0 1 zero_le_one ((1 - (0 : ℝ)) * (3 * (t : ℝ) - 1) + (0 : ℝ) * (t : ℝ))) =
          δ.1 (seg 3 (-1) t)
        congr 1; unfold seg; congr 1; ring
      map_one_left := fun z => by
        refine Quot.inductionOn z fun ⟨δ, t⟩ => ?_
        show δ.1 (Set.projIcc 0 1 zero_le_one ((1 - (1 : ℝ)) * (3 * (t : ℝ) - 1) + (1 : ℝ) * (t : ℝ))) = δ.1 t
        congr 1
        have hv : (1 - (1 : ℝ)) * (3 * (t : ℝ) - 1) + (1 : ℝ) * (t : ℝ) = (t : ℝ) := by ring
        rw [hv]
        exact Set.projIcc_of_mem zero_le_one t.2 }
  exact ⟨H1.trans H2⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare
