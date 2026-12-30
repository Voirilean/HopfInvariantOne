import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.RelCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux

/-!
# Fiber Transgression Correction for `CartanProdFiberLift`

Proves via path-space transgression and relative cup products that on the fiber preimage
`A_W = q_W⁻¹(F₁ × E₂)`, the difference `g_F^*(loopClass₁₂ r) - q_F^*(loopClass₁ r) ⌣ u₂|_A`
extends to a global class `w_r` on `W = |Sing(E₁ × E₂)|`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.FiberTrans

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
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision (restrictPairMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.RelCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux

noncomputable section

set_option maxHeartbeats 800000 in
/-- Existence of global classes `w_r` on `W = |Sing(E₁ × E₂)|` whose restriction to
`A_W = q_W⁻¹(F₁ × E₂)` matches `g_F^*(loopClass₁₂ r) - q_F^*(loopClass₁ r) ⌣ u₂|_A`. -/
theorem exists_fiber_correction
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
    (u : UniversalCosetOp S α σ ι k hk d)
    (m₁ m₂ : ℕ) (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂) (hm₁₂_pos : 1 ≤ m₁ + m₂)
    (g : C(GeomReal (singSimpSet
        (HomotopyFiber (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁)) ×
         HomotopyFiber (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂)))),
      HomotopyFiber (u.univ (m₁ + m₂) hm₁₂_pos).kMap
        ((u.univ (m₁ + m₂) hm₁₂_pos).kMap (emBasepoint (m₁ + m₂)))))
    (hg_proj : (homotopyFiberProj _ _).comp g =
      ((emCup m₁ m₂).comp (ContinuousMap.prodMap (ContinuousMap.id _)
        (homotopyFiberProj (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))))).comp
      ((ContinuousMap.prodMap
        (homotopyFiberProj (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁)))
        (ContinuousMap.id _)).comp (geomRealCounit _))) :
    let td₁ := u.univ m₁ hm₁_pos
    let td₂ := u.univ m₂ hm₂_pos
    let td₁₂ := u.univ (m₁ + m₂) hm₁₂_pos
    let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
    let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
    let p₁ := homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))
    let p₂ := homotopyFiberProj td₂.kMap (td₂.kMap (emBasepoint m₂))
    let p₁₂ := homotopyFiberProj td₁₂.kMap (td₁₂.kMap (emBasepoint (m₁ + m₂)))
    let W := GeomReal (singSimpSet (E₁ × E₂))
    let q_W := geomRealCounit (E₁ × E₂)
    let A_W : Set W := q_W ⁻¹' ((p₁ ⁻¹' {emBasepoint m₁}) ×ˢ Set.univ)
    let hg_maps : Set.MapsTo g A_W (p₁₂ ⁻¹' {emBasepoint (m₁ + m₂)}) := fun w hw => by
      have hp : p₁₂ (g w) = emCup m₁ m₂ (p₁ (q_W w).1, p₂ (q_W w).2) :=
        ContinuousMap.congr_fun hg_proj w
      have hw1 : p₁ (q_W w).1 = emBasepoint m₁ := hw.1
      change p₁₂ (g w) = emBasepoint (m₁ + m₂)
      rw [hp, hw1, emCup_zero_left]
    let hq1_maps : Set.MapsTo (ContinuousMap.fst.comp q_W) A_W (p₁ ⁻¹' {emBasepoint m₁}) :=
      fun _ hw => hw.1
    let g_F : C(↥A_W, Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁₂.kMap (emBasepoint (m₁ + m₂)))) :=
      (hofibFiberHomeoLoop td₁₂.kMap (emBasepoint (m₁ + m₂)) :
        C(↥(p₁₂ ⁻¹' {emBasepoint (m₁ + m₂)}), _)).comp (restrictPairMap g hg_maps)
    let q_F : C(↥A_W, Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁.kMap (emBasepoint m₁))) :=
      (hofibFiberHomeoLoop td₁.kMap (emBasepoint m₁) :
        C(↥(p₁ ⁻¹' {emBasepoint m₁}), _)).comp (restrictPairMap (ContinuousMap.fst.comp q_W) hq1_maps)
    let u₂_W : SingCohomology W m₂ :=
      cohomologyMap ((p₂.comp ContinuousMap.snd).comp q_W) m₂ (ι.ι m₂)
    ∀ r : Fin (d.J + 1),
      ∃ w : SingCohomology W ((m₁ + m₂) + 2 ^ r.1 - 1),
        cohomologyMap (subtypeIncl A_W) ((m₁ + m₂) + 2 ^ r.1 - 1) w =
          cohomologyMap g_F ((m₁ + m₂) + 2 ^ r.1 - 1)
            (loopClass S σ ι (m₁ + m₂) d.J hm₁₂_pos (td₁₂.kMap (emBasepoint (m₁ + m₂))) r) -
          cohomologyCast
            (by have := Nat.two_pow_pos r.1; omega : (m₁ + 2 ^ r.1 - 1) + m₂ = (m₁ + m₂) + 2 ^ r.1 - 1)
            (cupProduct (m₁ + 2 ^ r.1 - 1) m₂
              (cohomologyMap q_F (m₁ + 2 ^ r.1 - 1)
                (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) r))
              (cohomologyMap (subtypeIncl A_W) m₂ u₂_W)) := by
  intro td₁ td₂ td₁₂ E₁ E₂ p₁ p₂ p₁₂ W q_W A_W hg_maps hq1_maps g_F q_F u₂_W r
  let q₁ : ℕ := m₁ + 2 ^ r.1 - 1
  let q₁₂ : ℕ := (m₁ + m₂) + 2 ^ r.1 - 1
  obtain ⟨z_rel, hz_rel, hδ_L⟩ :=
    connectingMap_pull_loopClass S σ hS hσ ι hm₁₂_pos td₁₂.kMap (emBasepoint (m₁ + m₂)) g hg_maps r
  obtain ⟨w_rel, hw_rel, hδ_R1⟩ :=
    connectingMap_pull_loopClass S σ hS hσ ι hm₁_pos td₁.kMap (emBasepoint m₁)
      (ContinuousMap.fst.comp q_W) hq1_maps r
  let B_prod := emSpace m₁ × E₂
  let B_sub : Set B_prod := ({emBasepoint m₁} : Set (emSpace m₁)) ×ˢ Set.univ
  let b : C(B_prod, emSpace (m₁ + m₂)) :=
    (emCup m₁ m₂).comp (ContinuousMap.prodMap (ContinuousMap.id _) p₂)
  let π_W : C(W, B_prod) := (ContinuousMap.prodMap p₁ (ContinuousMap.id E₂)).comp q_W
  have hπ_maps : Set.MapsTo π_W A_W B_sub := fun _ hw => ⟨hw.1, trivial⟩
  have hb_maps : Set.MapsTo (td₁₂.kMap.comp b) B_sub {td₁₂.kMap (emBasepoint (m₁ + m₂))} := by
    intro x hx
    change td₁₂.kMap (emCup m₁ m₂ (x.1, p₂ x.2)) = td₁₂.kMap (emBasepoint (m₁ + m₂))
    rw [Set.mem_singleton_iff.mp hx.1, emCup_zero_left]
  have hfst_maps : Set.MapsTo (td₁.kMap.comp ContinuousMap.fst) B_sub {td₁.kMap (emBasepoint m₁)} := by
    intro x hx
    change td₁.kMap x.1 = td₁.kMap (emBasepoint m₁)
    rw [Set.mem_singleton_iff.mp hx.1]
  let lhs_B : RelSingCohomology B_prod B_sub (q₁₂ + 1) :=
    relCohomologyMap (td₁₂.kMap.comp b) hb_maps (q₁₂ + 1) z_rel
  let u₂_B : SingCohomology B_prod m₂ :=
    cohomologyMap (p₂.comp ContinuousMap.snd) m₂ (ι.ι m₂)
  let rhs_B : RelSingCohomology B_prod B_sub (q₁₂ + 1) :=
    relCohomologyCast (by have := Nat.two_pow_pos r.1; omega : (q₁ + 1) + m₂ = q₁₂ + 1)
      (relCupLeft B_prod B_sub (q₁ + 1) m₂
        (relCohomologyMap (td₁.kMap.comp ContinuousMap.fst) hfst_maps (q₁ + 1) w_rel) u₂_B)
  have hB_eq : lhs_B = rhs_B := by
    let retr : C(B_prod, ↥B_sub) :=
      ⟨fun x => ⟨(emBasepoint m₁, x.2), ⟨rfl, trivial⟩⟩,
        (continuous_const.prod_mk continuous_snd).subtype_mk _⟩
    have hretr : retr.comp (subtypeIncl B_sub) = ContinuousMap.id ↥B_sub := by
      apply ContinuousMap.ext
      intro ⟨⟨x₁, x₂⟩, hx₁, _⟩
      exact Subtype.ext (Prod.ext (Set.mem_singleton_iff.mp hx₁).symm rfl)
    apply relToAbsMap_injective_of_retract retr hretr (q₁₂ + 1)
    rw [relToAbsMap_relCohomologyCast, relToAbsMap_relCupLeft,
        ← relToAbsMap_relCohomologyMap, ← relToAbsMap_relCohomologyMap, hz_rel, hw_rel]
    have hL_abs : cohomologyMap (td₁₂.kMap.comp b) (q₁₂ + 1)
        (cohomologyCast (by have := Nat.two_pow_pos r.1; omega : (m₁ + m₂) + 2 ^ r.1 = q₁₂ + 1)
          (cohomologyMap (emProdProj (m₁ + m₂) d.J r) ((m₁ + m₂) + 2 ^ r.1) (ι.ι ((m₁ + m₂) + 2 ^ r.1)))) =
        cohomologyCast (by have := Nat.two_pow_pos r.1; omega : (m₁ + m₂) + 2 ^ r.1 = q₁₂ + 1)
          (S.sq (2 ^ r.1) (m₁ + m₂)
            (cupProduct m₁ m₂ (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) u₂_B)) := by
      rw [cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hassoc : (emProdProj (m₁ + m₂) d.J r).comp (td₁₂.kMap.comp b) =
          ((emProdProj (m₁ + m₂) d.J r).comp td₁₂.kMap).comp b := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, td₁₂.hkMap r, ← hS.natural]
      have hb_ι : cohomologyMap b (m₁ + m₂) (ι.ι (m₁ + m₂)) =
          cupProduct m₁ m₂ (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) u₂_B := by
        dsimp only [b, u₂_B]
        rw [cohomologyMap_comp, LinearMap.comp_apply,
            cohomologyMap_emCup ι m₁ m₂ hm₁_pos hm₂_pos,
            cupProduct_natural]
        have h1 : ContinuousMap.fst.comp (ContinuousMap.prodMap (ContinuousMap.id (emSpace m₁)) p₂) =
            ContinuousMap.fst := by ext _; rfl
        have h2 : ContinuousMap.snd.comp (ContinuousMap.prodMap (ContinuousMap.id (emSpace m₁)) p₂) =
            p₂.comp ContinuousMap.snd := by ext _; rfl
        have h1' : cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id (emSpace m₁)) p₂) m₁
            (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) =
            cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁) := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1]
        have h2' : cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id (emSpace m₁)) p₂) m₂
            (cohomologyMap ContinuousMap.snd m₂ (ι.ι m₂)) =
            cohomologyMap (p₂.comp ContinuousMap.snd) m₂ (ι.ι m₂) := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h2]
        rw [h1', h2']
      rw [hb_ι]
    have hsq_u2 : ∀ j : ℕ, 0 < j → j ≤ 2 ^ d.J → S.sq j m₂ u₂_B = 0 := by
      refine sq_eq_zero_of_pow_two_zero hα fun s hs => ?_
      dsimp only [u₂_B]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, sq_proj_fund_eq_zero hS td₂ s hs, map_zero]
    have hcart : S.sq (2 ^ r.1) (m₁ + m₂)
        (cupProduct m₁ m₂ (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) u₂_B) =
        cohomologyCast (by omega : (m₁ + 2 ^ r.1) + m₂ = (m₁ + m₂) + 2 ^ r.1)
          (cupProduct (m₁ + 2 ^ r.1) m₂
            (S.sq (2 ^ r.1) m₁ (cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁))) u₂_B) := by
      have hpow : 2 ^ r.1 ≤ 2 ^ d.J := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp r.2)
      have hact := act_cupProduct_of_sq_zero hS hα
        (x := cohomologyMap ContinuousMap.fst m₁ (ι.ι m₁)) (y := u₂_B)
        (fun j hj1 hj2 => hsq_u2 j hj1 (le_trans hj2 hpow))
        ⟨sq (2 ^ r.1), sq_mem_degreePiece _⟩
      simpa only [hα.act_sq] using hact
    have hR_abs : cohomologyMap (td₁.kMap.comp (ContinuousMap.fst : C(B_prod, emSpace m₁))) (q₁ + 1)
        (cohomologyCast (by have := Nat.two_pow_pos r.1; omega : m₁ + 2 ^ r.1 = q₁ + 1)
          (cohomologyMap (emProdProj m₁ d.J r) (m₁ + 2 ^ r.1) (ι.ι (m₁ + 2 ^ r.1)))) =
        cohomologyCast (by have := Nat.two_pow_pos r.1; omega : m₁ + 2 ^ r.1 = q₁ + 1)
          (S.sq (2 ^ r.1) m₁ (cohomologyMap (ContinuousMap.fst : C(B_prod, emSpace m₁)) m₁ (ι.ι m₁))) := by
      rw [cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hassoc : (emProdProj m₁ d.J r).comp (td₁.kMap.comp (ContinuousMap.fst : C(B_prod, emSpace m₁))) =
          ((emProdProj m₁ d.J r).comp td₁.kMap).comp (ContinuousMap.fst : C(B_prod, emSpace m₁)) := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, td₁.hkMap r, ← hS.natural]
    rw [hL_abs, hcart, hR_abs]
    have hcast_cup : ∀ {a b c : ℕ} (h : a = b) (x : SingCohomology B_prod a) (y : SingCohomology B_prod c),
        cupProduct b c (cohomologyCast h x) y =
          cohomologyCast (by omega : a + c = b + c) (cupProduct a c x y) := by
      intro a b c h x y; subst h; rfl
    rw [hcast_cup, cohomologyCast_comp, cohomologyCast_comp]
  have hδ_eq : connectingMap W A_W q₁₂
      (cohomologyMap g_F q₁₂ (loopClass S σ ι (m₁ + m₂) d.J hm₁₂_pos (td₁₂.kMap (emBasepoint (m₁ + m₂))) r) -
        cohomologyCast (by have := Nat.two_pow_pos r.1; omega : q₁ + m₂ = q₁₂)
          (cupProduct q₁ m₂
            (cohomologyMap q_F q₁ (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) r))
            (cohomologyMap (subtypeIncl A_W) m₂ u₂_W))) = 0 := by
    rw [map_sub, sub_eq_zero, hδ_L, connectingMap_cohomologyCast,
        connectingMap_cupProduct_right W A_W q₁ m₂, hδ_R1]
    have hL_pull : relCohomologyMap (td₁₂.kMap.comp (p₁₂.comp g))
        (fun w hw => Set.mem_singleton_iff.mpr (congrArg td₁₂.kMap (Set.mem_singleton_iff.mp (hg_maps hw)))) (q₁₂ + 1) z_rel =
        relCohomologyMap π_W hπ_maps (q₁₂ + 1) lhs_B := by
      dsimp only [lhs_B]
      have hcomp := LinearMap.congr_fun
        (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
          (td₁₂.kMap.comp b) hb_maps π_W hπ_maps (q₁₂ + 1)) z_rel
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp]
      have hfeq : td₁₂.kMap.comp (p₁₂.comp g) = (td₁₂.kMap.comp b).comp π_W := by
        rw [hg_proj]; ext _; rfl
      exact LinearMap.congr_fun (relCohomologyMap_congr hfeq _ _ (q₁₂ + 1)) z_rel
    have hR_pull : relCohomologyCast (by have := Nat.two_pow_pos r.1; omega : (q₁ + m₂) + 1 = q₁₂ + 1)
          (relCohomologyCast (by omega : (q₁ + 1) + m₂ = (q₁ + m₂) + 1)
            (relCupLeft W A_W (q₁ + 1) m₂
              (relCohomologyMap (td₁.kMap.comp (p₁.comp (ContinuousMap.fst.comp q_W)))
                (fun w hw => Set.mem_singleton_iff.mpr (congrArg td₁.kMap (Set.mem_singleton_iff.mp (hq1_maps hw)))) (q₁ + 1) w_rel)
              u₂_W)) =
        relCohomologyMap π_W hπ_maps (q₁₂ + 1) rhs_B := by
      dsimp only [rhs_B]
      rw [RelCup.relCohomologyMap_relCohomologyCast, relCohomologyMap_relCupLeft]
      have hcast2 : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : RelSingCohomology W A_W a),
          relCohomologyCast h2 (relCohomologyCast h1 z) = relCohomologyCast (h1.trans h2) z := by
        intro a b c h1 h2 z; subst h1; subst h2; rfl
      rw [hcast2]
      congr 1
      have h1 : relCohomologyMap (td₁.kMap.comp (p₁.comp (ContinuousMap.fst.comp q_W)))
          (fun w hw => Set.mem_singleton_iff.mpr (congrArg td₁.kMap (Set.mem_singleton_iff.mp (hq1_maps hw)))) (q₁ + 1) w_rel =
          relCohomologyMap π_W hπ_maps (q₁ + 1)
            (relCohomologyMap (td₁.kMap.comp ContinuousMap.fst) hfst_maps (q₁ + 1) w_rel) := by
        have hcomp := LinearMap.congr_fun
          (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
            (td₁.kMap.comp ContinuousMap.fst) hfst_maps π_W hπ_maps (q₁ + 1)) w_rel
        simp only [LinearMap.comp_apply] at hcomp
        rw [← hcomp]
        have hfeq : td₁.kMap.comp (p₁.comp (ContinuousMap.fst.comp q_W)) =
            (td₁.kMap.comp ContinuousMap.fst).comp π_W := by ext _; rfl
        exact LinearMap.congr_fun (relCohomologyMap_congr hfeq _ _ (q₁ + 1)) w_rel
      have h2 : u₂_W = cohomologyMap π_W m₂ u₂_B := by
        dsimp only [u₂_W, u₂_B, π_W]
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        congr 1
      rw [h1, h2]
    rw [hL_pull, hR_pull, hB_eq]
  have hmem : _ ∈ LinearMap.ker (connectingMap W A_W q₁₂) := hδ_eq
  rw [← range_pullback_eq_ker_connectingMap] at hmem
  exact hmem

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.FiberTrans
