import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.FiberTrans

/-!
# Fiber-Adjusted Universal Product Representative for `k = 2`

Adapts `CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic.cartanProdFiberLift` to `k = 2` universal
operations from `UniversalCosetSystem`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.FiberLift

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision (restrictPairMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.FiberTrans

noncomputable section

set_option maxHeartbeats 2400000 in
theorem cartanProdFiberLiftK2
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (U : UniversalCosetSystem S α σ ι)
    (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5)
    (hcut : ∀ r : ℕ, 2 < r → z r = 0) (hz : IsMinimalCycle z)
    (hrel : RelHolds S α z 5 hN) (hstd : z 2 = Specs.SteenrodAlgebra.sq 1)
    (m₁ m₂ : ℕ) (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂) :
    let d := stdCycleK2 z hN hcut hz hrel hstd
    let op := (U.genOp z 5 hN 2 hcut hz hrel).op
    let td₁ := tdK2 U z hN hcut hz hrel hstd m₁ hm₁_pos
    let td₂ := tdK2 U z hN hcut hz hrel hstd m₂ hm₂_pos
    let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
    let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
    let i₁ := homotopyFiberIncl td₁.kMap (emBasepoint m₁)
    let u₁ : SingCohomology (E₁ × E₂) m₁ :=
      cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₁ (ι.ι m₁)
    let u₂ : SingCohomology (E₁ × E₂) m₂ :=
      cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₂ (ι.ι m₂)
    let φ₁ : SingCohomology (E₁ × E₂) (m₁ + 4) :=
      cohomologyMap ContinuousMap.fst (m₁ + 4) td₁.φ
    let φ₂ : SingCohomology (E₁ × E₂) (m₂ + 4) :=
      cohomologyMap ContinuousMap.snd (m₂ + 4) td₂.φ
    ∃ c₁ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + 4),
      (op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₁ ∈
        indeterminacy S α z 5 hN (m₁ + m₂)) ∧
      (cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂))
          ((m₁ + m₂) + 4) c₁ =
        cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂))
          ((m₁ + m₂) + 4)
          (cohomologyCast (by omega : (m₁ + 4) + m₂ = (m₁ + m₂) + 4)
              (cupProduct (m₁ + 4) m₂ φ₁ u₂) +
            cohomologyCast (by omega : m₁ + (m₂ + 4) = (m₁ + m₂) + 4)
              (cupProduct m₁ (m₂ + 4) u₁ φ₂))) := by
  intro d op td₁ td₂ E₁ E₂ i₁ u₁ u₂ φ₁ φ₂
  have hm₁₂_pos : 1 ≤ m₁ + m₂ := by omega
  let td₁₂ := tdK2 U z hN hcut hz hrel hstd (m₁ + m₂) hm₁₂_pos
  let p₁ := homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))
  let p₂ := homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))
  let p₁₂ := homotopyFiberProj td₁₂.kMap (td₁₂.kMap (emBasepoint (m₁ + m₂)))
  let W := GeomReal (singSimpSet (E₁ × E₂))
  let q_W := geomRealCounit (E₁ × E₂)
  let b : C(emSpace m₁ × E₂, emSpace (m₁ + m₂)) :=
    (emCup m₁ m₂).comp (ContinuousMap.prodMap (ContinuousMap.id _) p₂)
  let f : C(W, emSpace (m₁ + m₂)) :=
    b.comp ((ContinuousMap.prodMap p₁ (ContinuousMap.id E₂)).comp q_W)
  have hf_cohom : cohomologyMap f (m₁ + m₂) (ι.ι (m₁ + m₂)) =
      cohomologyMap q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) := by
    have hf_eq : f = (emCup m₁ m₂).comp ((ContinuousMap.prodMap p₁ p₂).comp q_W) := by ext _; rfl
    rw [hf_eq, cohomologyMap_comp, LinearMap.comp_apply,
        cohomologyMap_emCup ι m₁ m₂ hm₁_pos hm₂_pos, cupProduct_natural, cupProduct_natural]
    have h1 : cohomologyMap ((ContinuousMap.prodMap p₁ p₂).comp q_W) m₁
        (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) = cohomologyMap q_W m₁ u₁ := by
      dsimp only [u₁]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      congr 1
    have h2 : cohomologyMap ((ContinuousMap.prodMap p₁ p₂).comp q_W) m₂
        (cohomologyMap ContinuousMap.snd m₂ (ι.ι m₂)) = cohomologyMap q_W m₂ u₂ := by
      dsimp only [u₂]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← LinearMap.comp_apply, ← cohomologyMap_comp]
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
  have hf_sq : ∀ r : Fin (d.J + 1),
      S.sq (2 ^ r.1) (m₁ + m₂) (cohomologyMap f (m₁ + m₂) (ι.ι (m₁ + m₂))) = 0 := by
    intro r
    rw [hf_cohom, hS.natural, hcup_dom r.1 (Nat.lt_succ_iff.mp r.2), map_zero]
  obtain ⟨g, hg_proj⟩ := lift_map_to_twoStage hS td₁₂ f hf_sq
  let A_W : Set W := q_W ⁻¹' ((p₁ ⁻¹' {emBasepoint m₁}) ×ˢ Set.univ)
  have hg_maps : Set.MapsTo g A_W (p₁₂ ⁻¹' {emBasepoint (m₁ + m₂)}) := fun w hw => by
    have hp : p₁₂ (g w) = emCup m₁ m₂ (p₁ (q_W w).1, p₂ (q_W w).2) :=
      ContinuousMap.congr_fun hg_proj w
    change p₁₂ (g w) = emBasepoint (m₁ + m₂)
    rw [hp, hw.1, emCup_zero_left]
  have hq1_maps : Set.MapsTo (ContinuousMap.fst.comp q_W) A_W (p₁ ⁻¹' {emBasepoint m₁}) :=
    fun _ hw => hw.1
  let g_F : C(↥A_W, Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁₂.kMap (emBasepoint (m₁ + m₂)))) :=
    (hofibFiberHomeoLoop td₁₂.kMap (emBasepoint (m₁ + m₂)) :
      C(↥(p₁₂ ⁻¹' {emBasepoint (m₁ + m₂)}), _)).comp (restrictPairMap g hg_maps)
  let q_F : C(↥A_W, Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁.kMap (emBasepoint m₁))) :=
    (hofibFiberHomeoLoop td₁.kMap (emBasepoint m₁) :
      C(↥(p₁ ⁻¹' {emBasepoint m₁}), _)).comp (restrictPairMap (ContinuousMap.fst.comp q_W) hq1_maps)
  let u₂_W : SingCohomology W m₂ := cohomologyMap ((p₂.comp ContinuousMap.snd).comp q_W) m₂ (ι.ι m₂)
  have hcorr := exists_fiber_correction_k2 S α σ hS hα hσ ι d m₁ m₂ hm₁_pos hm₂_pos hm₁₂_pos
    td₁ td₂ td₁₂ g hg_proj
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
    have hle : r.1 ≤ 2 := Nat.lt_succ_iff.mp r.2
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle
    have := d.hNk; omega
  let c₁' : SingCohomology W ((m₁ + m₂) + 4) :=
    cohomologyMap g ((m₁ + m₂) + 4) td₁₂.φ -
      (∑ r : Fin (d.J + 1), coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (w r) :
        SingCohomology W ((m₁ + m₂) + 4))
  let c₁ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + 4) :=
    (counitEquiv (E₁ × E₂) ((m₁ + m₂) + 4)).symm c₁'
  have hc₁_pull : cohomologyMap q_W ((m₁ + m₂) + 4) c₁ = c₁' :=
    (counitEquiv (E₁ × E₂) ((m₁ + m₂) + 4)).apply_symm_apply c₁'
  refine ⟨c₁, ?_, ?_⟩
  · apply mem_indet_of_counit hα
    rw [map_sub, hc₁_pull]
    have hnat := op.natural q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) hcup_dom
    have hcomp := (U.genOp z 5 hN 2 hcut hz hrel).compat (m₁ + m₂) hm₁₂_pos g
    have hg_proj' : (homotopyFiberProj (prodSqMap U.sqMap (m₁ + m₂) hm₁₂_pos 2)
        ((prodSqMap U.sqMap (m₁ + m₂) hm₁₂_pos 2) (emBasepoint (m₁ + m₂)))).comp g = f := hg_proj
    rw [hg_proj', hf_cohom] at hcomp
    have hsum_indet : (∑ r : Fin (d.J + 1),
        coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (w r)) ∈
        indeterminacy S α d.z d.N d.hN (m₁ + m₂) :=
      Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨r.1, hr_bound r, w r, rfl⟩
    change cohomologyMap q_W ((m₁ + m₂) + 4) (op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) - c₁' ∈ _
    have h1 : (cohomologyMap q_W ((m₁ + m₂) + 4) (op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) :
          SingCohomology W ((m₁ + m₂) + 4)) - c₁' =
        ((op.val (m₁ + m₂) (cohomologyMap q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) :
            SingCohomology W ((m₁ + m₂) + 4)) -
          cohomologyMap g ((m₁ + m₂) + 4) td₁₂.φ) -
        ((op.val (m₁ + m₂) (cohomologyMap q_W (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) :
            SingCohomology W ((m₁ + m₂) + 4)) -
          cohomologyMap q_W ((m₁ + m₂) + 4) (op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂))) +
        (∑ r : Fin (d.J + 1), coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (w r) :
          SingCohomology W ((m₁ + m₂) + 4)) := by
      dsimp only [c₁']; abel
    rw [h1]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hcomp hnat) hsum_indet
  · let F₁ := Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁.kMap (emBasepoint m₁))
    let inc : C(F₁ × E₂, E₁ × E₂) := ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)
    have hu1_zero : cohomologyMap inc m₁ u₁ = 0 := by
      dsimp only [u₁, inc]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hconst : (p₁.comp ContinuousMap.fst).comp (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) =
          ContinuousMap.const (F₁ × E₂) (emBasepoint m₁) := by ext _; rfl
      rw [hconst]
      exact cohomologyMap_const_eq_zero (emBasepoint m₁) m₁ hm₁_pos (ι.ι m₁)
    rw [map_add, cohomologyMap_cast, cohomologyMap_cast, cupProduct_natural,
        cupProduct_natural, hu1_zero, LinearMap.map_zero, LinearMap.zero_apply, map_zero, add_zero]
    apply (counit_cohomology_bijective (F₁ × E₂) ((m₁ + m₂) + 4)).1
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
    have hL_pull : cohomologyMap q_FE ((m₁ + m₂) + 4)
        (cohomologyMap inc ((m₁ + m₂) + 4) c₁) =
        cohomologyMap j_A ((m₁ + m₂) + 4)
          (cohomologyMap (subtypeIncl A_W) ((m₁ + m₂) + 4) c₁') := by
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
    have hc1'_sub : cohomologyMap (subtypeIncl A_W) ((m₁ + m₂) + 4) c₁' =
        cohomologyCast (by omega : (m₁ + 4) + m₂ = (m₁ + m₂) + 4)
          (cupProduct (m₁ + 4) m₂
            (cohomologyMap q_F (m₁ + 4) (cohomologyMap i₁ (m₁ + 4) td₁.φ))
            (cohomologyMap (subtypeIncl A_W) m₂ u₂_W)) := by
      have hφ12 : cohomologyMap (homotopyFiberIncl td₁₂.kMap (emBasepoint (m₁ + m₂))) ((m₁ + m₂) + 4) td₁₂.φ =
          ∑ r : Fin (d.J + 1), coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r)
            (loopClass S σ ι (m₁ + m₂) d.J hm₁₂_pos (td₁₂.kMap (emBasepoint (m₁ + m₂))) r) := td₁₂.hφ_fiber
      have hφ1 : cohomologyMap i₁ (m₁ + 4) td₁.φ =
          ∑ r : Fin (d.J + 1), coefActLow S α d.z d.N d.hN m₁ r.1 (hr_bound r)
            (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) r) := td₁.hφ_fiber
      dsimp only [c₁']
      rw [map_sub, map_sum, ← LinearMap.comp_apply, ← cohomologyMap_comp, hg_sub,
          cohomologyMap_comp, LinearMap.comp_apply, hφ12, map_sum]
      have hcoef_nat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
          (r : Fin (d.J + 1)) (x : SingCohomology Y (m₁ + m₂ + 2 ^ r.1 - 1)),
          cohomologyMap f ((m₁ + m₂) + 4) (coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) x) =
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (cohomologyMap f (m₁ + m₂ + 2 ^ r.1 - 1) x) :=
        fun f r x => cohomologyMap_coefActLow hα f (m₁ + m₂) r.1 (hr_bound r) x
      have hcoef_sub : ∀ {X : Type} [TopologicalSpace X] (r : Fin (d.J + 1))
          (a b : SingCohomology X (m₁ + m₂ + 2 ^ r.1 - 1)),
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) (a - b) =
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) a -
          coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 (hr_bound r) b := by
        intro X _ r a b; unfold coefActLow; rw [map_sub, map_sub]
      simp_rw [hcoef_nat, hw, hcoef_sub]
      rw [Finset.sum_sub_distrib]
      have hcancel : (∑ x : Fin (d.J + 1),
          coefActLow S α d.z d.N d.hN (m₁ + m₂) x.1 (hr_bound x)
            (cohomologyMap g_F (m₁ + m₂ + 2 ^ x.1 - 1)
              (loopClass S σ ι (m₁ + m₂) d.J hm₁₂_pos (td₁₂.kMap (emBasepoint (m₁ + m₂))) x))) -
          (∑ x : Fin (d.J + 1),
            coefActLow S α d.z d.N d.hN (m₁ + m₂) x.1 (hr_bound x)
              (cohomologyMap g_F (m₁ + m₂ + 2 ^ x.1 - 1)
                (loopClass S σ ι (m₁ + m₂) d.J hm₁₂_pos (td₁₂.kMap (emBasepoint (m₁ + m₂))) x)) -
           ∑ x : Fin (d.J + 1),
            coefActLow S α d.z d.N d.hN (m₁ + m₂) x.1 (hr_bound x)
              (cohomologyCast
                (by have := Nat.two_pow_pos x.1; omega : (m₁ + 2 ^ x.1 - 1) + m₂ = (m₁ + m₂) + 2 ^ x.1 - 1)
                (cupProduct (m₁ + 2 ^ x.1 - 1) m₂
                  (cohomologyMap q_F (m₁ + 2 ^ x.1 - 1)
                    (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) x))
                  (cohomologyMap (subtypeIncl A_W) m₂ u₂_W)))) =
          ∑ x : Fin (d.J + 1),
            coefActLow S α d.z d.N d.hN (m₁ + m₂) x.1 (hr_bound x)
              (cohomologyCast
                (by have := Nat.two_pow_pos x.1; omega : (m₁ + 2 ^ x.1 - 1) + m₂ = (m₁ + m₂) + 2 ^ x.1 - 1)
                (cupProduct (m₁ + 2 ^ x.1 - 1) m₂
                  (cohomologyMap q_F (m₁ + 2 ^ x.1 - 1)
                    (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) x))
                  (cohomologyMap (subtypeIncl A_W) m₂ u₂_W))) := sub_sub_cancel _ _
      rw [hcancel]
      rw [hφ1, map_sum, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold coefActLow
      have hmap_cast : ∀ {a : ℕ} (h : a = m₁ + (d.N - 1)) (x : SingCohomology _ a),
          cohomologyMap q_F (m₁ + 4) (cohomologyCast h x) =
            cohomologyCast (show a = m₁ + 4 from h) (cohomologyMap q_F a x) := by
        intro a h x; exact cohomologyMap_cast q_F (show a = m₁ + 4 from h) x
      rw [act_cohomologyCast, cohomologyCast_comp, hmap_cast, ← hα.act_natural]
      have hdeg_le : d.N - 2 ^ r.1 ≤ 2 ^ d.J := by
        have hr : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
        have hN : d.N = 5 := by simp [d.hNk]
        have h2J : 2 ^ d.J = 4 := by simp [d.hJk]
        omega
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
      rfl
    rw [hc1'_sub, cohomologyMap_cast, cupProduct_natural, cohomologyMap_cast, cupProduct_natural]
    have hqF_jA : q_F.comp j_A = ContinuousMap.fst.comp q_FE := by
      ext x; apply Subtype.ext; ext t j
      have h : q_W (j_W x) = inc (q_FE x) := ContinuousMap.congr_fun hj_comm x
      change (q_W (j_W x)).1.1.2 t j = (q_FE x).1.1 t j
      rw [h]; rfl
    have hphi1 : cohomologyMap j_A (m₁ + 4)
        (cohomologyMap q_F (m₁ + 4) (cohomologyMap i₁ (m₁ + 4) td₁.φ)) =
        cohomologyMap q_FE (m₁ + 4) (cohomologyMap inc (m₁ + 4) φ₁) := by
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
          (p₂.comp ContinuousMap.snd).comp (inc.comp q_FE) := by rw [← hj_comm]; ext _; rfl
      rw [hmap]
    rw [hphi1, hu2_eq]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.FiberLift
