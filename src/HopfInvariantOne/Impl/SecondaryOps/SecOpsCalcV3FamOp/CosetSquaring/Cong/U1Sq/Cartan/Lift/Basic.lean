import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.FiberTrans

/-!
# Proof of `M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_LIFT` (`CartanProdFiberLift`)

Assembles the universal product representative `c₁ ∈ H^{(m₁+m₂)+(d.N-1)}(E₁ × E₂; ℤ₂)`
congruent to `u.op.val (m₁ + m₂) (u₁ ⌣ u₂)` modulo indeterminacy whose restriction to `F₁ × E₂`
agrees with `φ₁ ⌣ u₂ + u₁ ⌣ φ₂`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision (restrictPairMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.FiberTrans

noncomputable section

set_option maxHeartbeats 800000 in
theorem cartanProdFiberLift : CartanProdFiberLift := by
  intro S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  have hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
  have hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
  have hm₁₂_pos : 1 ≤ m₁ + m₂ := by omega
  let td₁ := u.univ m₁ hm₁_pos
  let td₂ := u.univ m₂ hm₂_pos
  let td₁₂ := u.univ (m₁ + m₂) hm₁₂_pos
  let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
  let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
  let E₁₂ := HomotopyFiber td₁₂.kMap (td₁₂.kMap (emBasepoint (m₁ + m₂)))
  let p₁ := homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))
  let p₂ := homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))
  let p₁₂ := homotopyFiberProj td₁₂.kMap (td₁₂.kMap (emBasepoint (m₁ + m₂)))
  let i₁ := homotopyFiberIncl td₁.kMap (emBasepoint m₁)
  let u₁ : SingCohomology (E₁ × E₂) m₁ := cohomologyMap (p₁.comp ContinuousMap.fst) m₁ (ι.ι m₁)
  let u₂ : SingCohomology (E₁ × E₂) m₂ := cohomologyMap (p₂.comp ContinuousMap.snd) m₂ (ι.ι m₂)
  let φ₁ : SingCohomology (E₁ × E₂) (m₁ + (d.N - 1)) :=
    cohomologyMap ContinuousMap.fst (m₁ + (d.N - 1)) td₁.φ
  let φ₂ : SingCohomology (E₁ × E₂) (m₂ + (d.N - 1)) :=
    cohomologyMap ContinuousMap.snd (m₂ + (d.N - 1)) td₂.φ
  let W := GeomReal (singSimpSet (E₁ × E₂))
  let q_W := geomRealCounit (E₁ × E₂)
  let b : C(emSpace m₁ × E₂, emSpace (m₁ + m₂)) :=
    (emCup m₁ m₂).comp (ContinuousMap.prodMap (ContinuousMap.id _) p₂)
  let f : C(W, emSpace (m₁ + m₂)) :=
    b.comp ((ContinuousMap.prodMap p₁ (ContinuousMap.id E₂)).comp q_W)
  have hf_cohom : cohomologyMap f (m₁ + m₂) (ι.ι (m₁ + m₂)) =
      cohomologyMap q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) := by
    have hf_eq : f = (emCup m₁ m₂).comp ((ContinuousMap.prodMap p₁ p₂).comp q_W) := by
      ext _; rfl
    rw [hf_eq, cohomologyMap_comp, LinearMap.comp_apply,
        cohomologyMap_emCup ι m₁ m₂ hm₁_pos hm₂_pos,
        cupProduct_natural, cupProduct_natural]
    have h1 : cohomologyMap ((ContinuousMap.prodMap p₁ p₂).comp q_W) m₁
        (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) =
        cohomologyMap q_W m₁ u₁ := by
      dsimp only [u₁]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
          ← LinearMap.comp_apply, ← cohomologyMap_comp]
      congr 1
    have h2 : cohomologyMap ((ContinuousMap.prodMap p₁ p₂).comp q_W) m₂
        (cohomologyMap ContinuousMap.snd m₂ (ι.ι m₂)) =
        cohomologyMap q_W m₂ u₂ := by
      dsimp only [u₂]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
          ← LinearMap.comp_apply, ← cohomologyMap_comp]
      congr 1
    rw [h1, h2]
  have hsq_u1 : ∀ r : ℕ, r ≤ d.J → S.sq (2 ^ r) m₁ u₁ = 0 := fun r hr => by
    dsimp only [u₁]
    rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, sq_proj_fund_eq_zero hS td₁ r hr, map_zero]
  have hsq_u2 : ∀ j : ℕ, 0 < j → j ≤ 2 ^ d.J → S.sq j m₂ u₂ = 0 :=
    sq_eq_zero_of_pow_two_zero hα fun r hr => by
      dsimp only [u₂]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, sq_proj_fund_eq_zero hS td₂ r hr, map_zero]
  have hcup_dom : InDomain S d.J (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) := fun r hr => by
    have hpow : 2 ^ r ≤ 2 ^ d.J := Nat.pow_le_pow_right (by omega) hr
    have hact := act_cupProduct_of_sq_zero hS hα (x := u₁) (y := u₂)
      (fun j hj1 hj2 => hsq_u2 j hj1 (le_trans hj2 hpow))
      ⟨sq (2 ^ r), sq_mem_degreePiece _⟩
    rw [hα.act_sq, hα.act_sq] at hact
    rw [hact, hsq_u1 r hr, LinearMap.map_zero, LinearMap.zero_apply, map_zero]
  have hf_sq : ∀ r : Fin (d.J + 1), S.sq (2 ^ r.1) (m₁ + m₂) (cohomologyMap f (m₁ + m₂) (ι.ι (m₁ + m₂))) = 0 := by
    intro r
    rw [hf_cohom, hS.natural, hcup_dom r.1 (Nat.lt_succ_iff.mp r.2), map_zero]
  obtain ⟨g, hg_proj⟩ := lift_map_to_twoStage hS td₁₂ f hf_sq
  let A_W : Set W := q_W ⁻¹' ((p₁ ⁻¹' {emBasepoint m₁}) ×ˢ Set.univ)
  have hg_maps : Set.MapsTo g A_W (p₁₂ ⁻¹' {emBasepoint (m₁ + m₂)}) := fun w hw => by
    have hp : p₁₂ (g w) = emCup m₁ m₂ (p₁ (q_W w).1, p₂ (q_W w).2) :=
      ContinuousMap.congr_fun hg_proj w
    have hw1 : p₁ (q_W w).1 = emBasepoint m₁ := hw.1
    change p₁₂ (g w) = emBasepoint (m₁ + m₂)
    rw [hp, hw1, emCup_zero_left]
  have hq1_maps : Set.MapsTo (ContinuousMap.fst.comp q_W) A_W (p₁ ⁻¹' {emBasepoint m₁}) :=
    fun _ hw => hw.1
  let g_F : C(↥A_W, Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁₂.kMap (emBasepoint (m₁ + m₂)))) :=
    (hofibFiberHomeoLoop td₁₂.kMap (emBasepoint (m₁ + m₂)) :
      C(↥(p₁₂ ⁻¹' {emBasepoint (m₁ + m₂)}), _)).comp (restrictPairMap g hg_maps)
  let q_F : C(↥A_W, Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁.kMap (emBasepoint m₁))) :=
    (hofibFiberHomeoLoop td₁.kMap (emBasepoint m₁) :
      C(↥(p₁ ⁻¹' {emBasepoint m₁}), _)).comp (restrictPairMap (ContinuousMap.fst.comp q_W) hq1_maps)
  let u₂_W : SingCohomology W m₂ := cohomologyMap ((p₂.comp ContinuousMap.snd).comp q_W) m₂ (ι.ι m₂)
  have hcorr := exists_fiber_correction S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁_pos hm₂_pos hm₁₂_pos g hg_proj
  let w : ∀ r : Fin (d.J + 1), SingCohomology W ((m₁ + m₂) + 2 ^ r.1 - 1) :=
    fun r => Classical.choose (hcorr r)
  have hw : ∀ r : Fin (d.J + 1),
      cohomologyMap (subtypeIncl A_W) ((m₁ + m₂) + 2 ^ r.1 - 1) (w r) =
        cohomologyMap g_F ((m₁ + m₂) + 2 ^ r.1 - 1)
          (loopClass S σ ι (m₁ + m₂) d.J hm₁₂_pos (td₁₂.kMap (emBasepoint (m₁ + m₂))) r) -
        cohomologyCast
          (by have := Nat.two_pow_pos r.1; omega : (m₁ + 2 ^ r.1 - 1) + m₂ = (m₁ + m₂) + 2 ^ r.1 - 1)
          (cupProduct (m₁ + 2 ^ r.1 - 1) m₂
            (cohomologyMap q_F (m₁ + 2 ^ r.1 - 1)
              (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) r))
            (cohomologyMap (subtypeIncl A_W) m₂ u₂_W)) :=
    fun r => Classical.choose_spec (hcorr r)
  have hr_bound : ∀ r : Fin (d.J + 1), 2 ^ r.1 ≤ d.N := fun r => by
    have hle : r.1 ≤ k := by have := Nat.lt_succ_iff.mp r.2; have := d.hJk; omega
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle
    have := d.hNk; omega
  let c₁' : SingCohomology W ((m₁ + m₂) + (d.N - 1)) :=
    cohomologyMap g ((m₁ + m₂) + (d.N - 1)) td₁₂.φ -
      ∑ r : Fin (d.J + 1), coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (w r)
  let c₁ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (d.N - 1)) :=
    (counitEquiv (E₁ × E₂) ((m₁ + m₂) + (d.N - 1))).symm c₁'
  have hc₁_pull : cohomologyMap q_W ((m₁ + m₂) + (d.N - 1)) c₁ = c₁' :=
    (counitEquiv (E₁ × E₂) ((m₁ + m₂) + (d.N - 1))).apply_symm_apply c₁'
  refine ⟨c₁, ?_, ?_⟩
  · -- 1. Congruence modulo indeterminacy
    apply mem_indet_of_counit hα
    rw [map_sub, hc₁_pull]
    have hnat := u.op.natural q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) hcup_dom
    have hcomp := u.compat (m₁ + m₂) hm₁₂_pos g
    rw [hg_proj, hf_cohom] at hcomp
    have hsum_indet : (∑ r : Fin (d.J + 1),
        coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (w r)) ∈
        indeterminacy S α d.z d.N d.hN (m₁ + m₂) :=
      Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨r.1, hr_bound r, w r, rfl⟩
    have h1 : cohomologyMap q_W ((m₁ + m₂) + (d.N - 1)) (u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) - c₁' =
        (u.op.val (m₁ + m₂) (cohomologyMap q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) -
          cohomologyMap g ((m₁ + m₂) + (d.N - 1)) td₁₂.φ) -
        (u.op.val (m₁ + m₂) (cohomologyMap q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) -
          cohomologyMap q_W ((m₁ + m₂) + (d.N - 1)) (u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂))) +
        ∑ r : Fin (d.J + 1), coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (w r) := by
      dsimp only [c₁']; abel
    rw [h1]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hcomp hnat) hsum_indet
  · -- 2. Restriction to `F₁ × E₂`
    let F₁ := Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁.kMap (emBasepoint m₁))
    let inc : C(F₁ × E₂, E₁ × E₂) := ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)
    have hu1_zero : cohomologyMap inc m₁ u₁ = 0 := by
      dsimp only [u₁, inc]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hconst : (p₁.comp ContinuousMap.fst).comp (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) =
          ContinuousMap.const (F₁ × E₂) (emBasepoint m₁) := by ext _; rfl
      rw [hconst]
      exact cohomologyMap_const_eq_zero (emBasepoint m₁) m₁ hm₁_pos (ι.ι m₁)
    rw [map_add, cohomologyMap_cast, cohomologyMap_cast, cupProduct_natural,
        cupProduct_natural, hu1_zero, LinearMap.map_zero, LinearMap.zero_apply,
        map_zero, add_zero]
    apply (counit_cohomology_bijective (F₁ × E₂) ((m₁ + m₂) + (d.N - 1))).1
    let q_FE := geomRealCounit (F₁ × E₂)
    let j_W : C(GeomReal (singSimpSet (F₁ × E₂)), W) := geomRealMap (singSimpMap inc)
    have hj_comm : q_W.comp j_W = inc.comp q_FE := counit_comp_singMap inc
    have hj_mem : ∀ x, j_W x ∈ A_W := fun x => by
      have h : q_W (j_W x) = inc (q_FE x) := ContinuousMap.congr_fun hj_comm x
      change (q_W (j_W x)).1 ∈ p₁ ⁻¹' {emBasepoint m₁} ∧ (q_W (j_W x)).2 ∈ Set.univ
      rw [h]; exact ⟨rfl, trivial⟩
    let j_A : C(GeomReal (singSimpSet (F₁ × E₂)), ↥A_W) :=
      ⟨fun x => ⟨j_W x, hj_mem x⟩, j_W.continuous.subtype_mk hj_mem⟩
    have hsub_jA : (subtypeIncl A_W).comp j_A = j_W := by ext _; rfl
    have hL_pull : cohomologyMap q_FE ((m₁ + m₂) + (d.N - 1))
        (cohomologyMap inc ((m₁ + m₂) + (d.N - 1)) c₁) =
        cohomologyMap j_A ((m₁ + m₂) + (d.N - 1))
          (cohomologyMap (subtypeIncl A_W) ((m₁ + m₂) + (d.N - 1)) c₁') := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← hj_comm, cohomologyMap_comp,
          LinearMap.comp_apply, hc₁_pull, ← hsub_jA, cohomologyMap_comp, LinearMap.comp_apply]
    rw [hL_pull]
    have hg_sub : g.comp (subtypeIncl A_W) =
        (homotopyFiberIncl td₁₂.kMap (emBasepoint (m₁ + m₂))).comp g_F := by
      ext ⟨w, hw⟩; apply Subtype.ext; apply Prod.ext
      · exact hg_maps hw
      · rfl
    have hsq_u2A : ∀ j : ℕ, 0 < j → j ≤ 2 ^ d.J →
        S.sq j m₂ (cohomologyMap (subtypeIncl A_W) m₂ u₂_W) = 0 := fun j hj1 hj2 => by
      have hu2W : u₂_W = cohomologyMap q_W m₂ u₂ := by
        dsimp only [u₂_W, u₂]; rw [cohomologyMap_comp, LinearMap.comp_apply]
      rw [hu2W, hS.natural, hS.natural, hsq_u2 j hj1 hj2, map_zero, map_zero]
    have hc1'_sub : cohomologyMap (subtypeIncl A_W) ((m₁ + m₂) + (d.N - 1)) c₁' =
        cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
          (cupProduct (m₁ + (d.N - 1)) m₂
            (cohomologyMap q_F (m₁ + (d.N - 1)) (cohomologyMap i₁ (m₁ + (d.N - 1)) td₁.φ))
            (cohomologyMap (subtypeIncl A_W) m₂ u₂_W)) := by
      dsimp only [c₁']
      rw [map_sub, map_sum, ← LinearMap.comp_apply, ← cohomologyMap_comp, hg_sub,
          cohomologyMap_comp, LinearMap.comp_apply, td₁₂.hφ_fiber, map_sum]
      have hcoef_sub : ∀ {X : Type} [TopologicalSpace X] (r : Fin (d.J + 1))
          (a b : SingCohomology X (m₁ + m₂ + 2 ^ r.1 - 1)),
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (a - b) =
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) a -
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) b := by
        intro X _ r a b; unfold coefActLow; rw [map_sub, map_sub]
      simp_rw [cohomologyMap_coefActLow hα, hw, hcoef_sub]
      rw [Finset.sum_sub_distrib, sub_sub_cancel]
      rw [td₁.hφ_fiber, map_sum, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold coefActLow
      rw [act_cohomologyCast, cohomologyCast_comp, cohomologyMap_cast,
          ← hα.act_natural]
      have hdeg_le : d.N - 2 ^ r.1 ≤ 2 ^ d.J := by
        have hJ : 2 ^ k = 2 ^ d.J := congrArg (2 ^ ·) d.hJk.symm
        have hr : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
        rw [d.hNk, hJ]
        exact Nat.sub_le_iff_le_add.2 (Nat.add_le_add_left hr (2 ^ d.J))
      have hact := act_cupProduct_of_sq_zero hS hα
        (x := cohomologyMap q_F (m₁ + 2 ^ r.1 - 1)
          (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) r))
        (y := cohomologyMap (subtypeIncl A_W) m₂ u₂_W)
        (fun j hj1 hj2 => hsq_u2A j hj1 (le_trans hj2 hdeg_le))
        ⟨d.z r.1, (d.hN r.1).2⟩
      rw [hact, cohomologyCast_comp]
      have hcast_cup : ∀ {a b c : ℕ} (h : a = b) (x : SingCohomology (↥A_W) a)
          (y : SingCohomology (↥A_W) c),
          cupProduct b c (cohomologyCast h x) y =
            cohomologyCast (by omega : a + c = b + c) (cupProduct a c x y) := by
        intro a b c h x y; subst h; rfl
      rw [hcast_cup, cohomologyCast_comp]
    rw [hc1'_sub, cohomologyMap_cast, cupProduct_natural,
        cohomologyMap_cast, cupProduct_natural]
    have hqF_jA : q_F.comp j_A = ContinuousMap.fst.comp q_FE := by
      ext x
      apply Subtype.ext; ext t j
      have h : q_W (j_W x) = inc (q_FE x) := ContinuousMap.congr_fun hj_comm x
      change (q_W (j_W x)).1.1.2 t j = (q_FE x).1.1 t j
      rw [h]; rfl
    have hphi1 : cohomologyMap j_A (m₁ + (d.N - 1))
        (cohomologyMap q_F (m₁ + (d.N - 1)) (cohomologyMap i₁ (m₁ + (d.N - 1)) td₁.φ)) =
        cohomologyMap q_FE (m₁ + (d.N - 1)) (cohomologyMap inc (m₁ + (d.N - 1)) φ₁) := by
      dsimp only [φ₁]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hqF_jA,
          ← LinearMap.comp_apply, ← cohomologyMap_comp,
          ← LinearMap.comp_apply, ← cohomologyMap_comp,
          ← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hmap : i₁.comp (ContinuousMap.fst.comp q_FE) =
          ContinuousMap.fst.comp (inc.comp q_FE) := by ext _; rfl
      rw [hmap]
    have hu2_eq : cohomologyMap j_A m₂ (cohomologyMap (subtypeIncl A_W) m₂ u₂_W) =
        cohomologyMap q_FE m₂ (cohomologyMap inc m₂ u₂) := by
      dsimp only [u₂_W, u₂]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hsub_jA,
          ← LinearMap.comp_apply, ← cohomologyMap_comp,
          ← LinearMap.comp_apply, ← cohomologyMap_comp,
          ← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hmap : ((p₂.comp ContinuousMap.snd).comp q_W).comp j_W =
          (p₂.comp ContinuousMap.snd).comp (inc.comp q_FE) := by
        rw [← hj_comm]; ext _; rfl
      rw [hmap]
    rw [hphi1, hu2_eq]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic
