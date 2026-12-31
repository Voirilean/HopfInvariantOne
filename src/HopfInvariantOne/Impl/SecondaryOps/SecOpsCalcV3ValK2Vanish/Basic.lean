import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.FiberLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Kunneth

/-!
# Proof of `M10M_SYS_VAL_K2VANISH` (`UniversalCosetVanishK2`)

Proves Adams (1960), Theorem 4.5.1 for `k = 2` and `k' ≥ 3`:
for any `UniversalCosetSystem`, minimal cycle `z` of degree `5` cut off at `J = 2` with
`z 2 = Sq^1`, and `k' ≥ 3`,
`(U.genOp z 5 hN 2 hcut hz hrel).op.val (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) = 0`.

Setting `s = 2 ^ (k' - 1) ≥ 4` and `m = 2 * s = 2 ^ k' ≥ 8 > 5`, we write
`y^{2^{k'}} = u ⌣ u` with `u = y^s` of degree `m`. Pulling back the universal product Cartan
formula on `E_m × E_m` along the diagonal two-stage lift `(g, g)` yields
`Φ(u ⌣ u) = Φ(u) ⌣ u + u ⌣ Φ(u) = Φ(u) ⌣ u + Φ(u) ⌣ u = 0` in `ℤ₂`-cohomology.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.FiberLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Kunneth

noncomputable section

private lemma op_val_cast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {z : ℕ →₀ SteenrodAlgebra} {N : ℕ}
    {hN : FreeHomogDeg z N} {J : ℕ} (op : CosetSecondaryOp S α σ z N hN J)
    {X : Type} [TopologicalSpace X] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x : SingCohomology X m₁) :
    op.val m₂ (cohomologyCast hm x) =
      cohomologyCast (congrArg (· + (N - 1)) hm) (op.val m₁ x) := by
  subst hm; rfl

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {a b : ℕ} (h : a = b) :
    cupPowEven y b = cohomologyCast (by omega : 2 * a = 2 * b) (cupPowEven y a) := by
  subst h; rfl

private lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {a₁ a₂ b : ℕ}
    (h : a₁ = a₂) (x : SingCohomology X a₁) (y : SingCohomology X b) :
    cupProduct a₂ b (cohomologyCast h x) y =
      cohomologyCast (by omega : a₁ + b = a₂ + b) (cupProduct a₁ b x y) := by
  subst h; rfl

private lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {a b₁ b₂ : ℕ}
    (h : b₁ = b₂) (x : SingCohomology X a) (y : SingCohomology X b₁) :
    cupProduct a b₂ x (cohomologyCast h y) =
      cohomologyCast (by omega : a + b₁ = a + b₂) (cupProduct a b₁ x y) := by
  subst h; rfl

private lemma cupPowEven_add {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    ∀ a b : ℕ, cupPowEven y (a + b) =
      cohomologyCast (by omega : 2 * a + 2 * b = 2 * (a + b))
        (cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b))
  | 0, b => by
    dsimp only [cupPowEven]
    rw [cupProduct_cast_left, cohomologyCast_comp, (cupProduct_one X (2 * b) _).1,
        cohomologyCast_comp]
    exact cupPowEven_cast y (Nat.zero_add b).symm
  | a + 1, b => by
    have ih := cupPowEven_add y a b
    have hL : cupPowEven y (a + 1 + b) =
        cohomologyCast (by omega : 2 + (2 * a + 2 * b) = 2 * (a + 1 + b))
          (cupProduct 2 (2 * a + 2 * b) y
            (cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b))) := by
      rw [cupPowEven_cast y (by omega : a + b + 1 = a + 1 + b)]
      dsimp only [cupPowEven]
      rw [cohomologyCast_comp, ih, cupProduct_cast_right, cohomologyCast_comp]
    have hR : cohomologyCast (by omega : 2 * (a + 1) + 2 * b = 2 * (a + 1 + b))
        (cupProduct (2 * (a + 1)) (2 * b) (cupPowEven y (a + 1)) (cupPowEven y b)) =
        cohomologyCast (by omega : 2 + (2 * a + 2 * b) = 2 * (a + 1 + b))
          (cupProduct 2 (2 * a + 2 * b) y
            (cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b))) := by
      dsimp only [cupPowEven]
      rw [cupProduct_cast_left, cohomologyCast_comp, cupProduct_assoc, cohomologyCast_comp]
    rw [hL, hR]

set_option maxHeartbeats 3200000 in
/-- Diagonal universal product Cartan formula for `k = 2` at `m > 5`. -/
private lemma universalDiagCartanK2
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (U : UniversalCosetSystem S α σ ι)
    (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5)
    (hcut : ∀ r : ℕ, 2 < r → z r = 0) (hz : IsMinimalCycle z)
    (hrel : RelHolds S α z 5 hN) (hstd : z 2 = Specs.SteenrodAlgebra.sq 1)
    (m : ℕ) (hm : 5 < m) :
    let d := stdCycleK2 z hN hcut hz hrel hstd
    let op := (U.genOp z 5 hN 2 hcut hz hrel).op
    let td := tdK2 U z hN hcut hz hrel hstd m (by omega)
    let E := HomotopyFiber td.kMap (td.kMap (emBasepoint m))
    let u₁ : SingCohomology (E × E) m :=
      cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m (ι.ι m)
    let u₂ : SingCohomology (E × E) m :=
      cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m (ι.ι m)
    let φ₁ : SingCohomology (E × E) (m + 4) := cohomologyMap ContinuousMap.fst (m + 4) td.φ
    let φ₂ : SingCohomology (E × E) (m + 4) := cohomologyMap ContinuousMap.snd (m + 4) td.φ
    InDomain S 2 (m + m) (cupProduct m m u₁ u₂) ∧
    (op.val (m + m) (cupProduct m m u₁ u₂) -
      (cohomologyCast (by omega : (m + 4) + m = (m + m) + 4) (cupProduct (m + 4) m φ₁ u₂) +
       cohomologyCast (by omega : m + (m + 4) = (m + m) + 4) (cupProduct m (m + 4) u₁ φ₂)) ∈
      indeterminacy S α z 5 hN (m + m)) := by
  intro d op td E u₁ u₂ φ₁ φ₂
  have hsq_u1 : ∀ r : ℕ, r ≤ 2 → S.sq (2 ^ r) m u₁ = 0 := fun r hr => by
    dsimp only [u₁]
    rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, sq_proj_fund_eq_zero hS td r hr, map_zero]
  have hsq_u2 : ∀ j : ℕ, 0 < j → j ≤ 2 ^ 2 → S.sq j m u₂ = 0 :=
    sq_eq_zero_of_pow_two_zero hα fun r hr => by
      dsimp only [u₂]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, sq_proj_fund_eq_zero hS td r hr, map_zero]
  have hdom : InDomain S 2 (m + m) (cupProduct m m u₁ u₂) := fun r hr => by
    have hpow : 2 ^ r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hr
    have hact := act_cupProduct_of_sq_zero hS hα (x := u₁) (y := u₂)
      (fun j hj1 hj2 => hsq_u2 j hj1 (le_trans hj2 hpow)) ⟨sq (2 ^ r), sq_mem_degreePiece _⟩
    rw [hα.act_sq, hα.act_sq] at hact
    rw [hact, hsq_u1 r hr, LinearMap.map_zero, LinearMap.zero_apply, map_zero]
  refine ⟨hdom, ?_⟩
  obtain ⟨c₁, hc₁_indet, hc₁_fib⟩ :=
    cartanProdFiberLiftK2 S α σ hS hα hσ ι U z hN hcut hz hrel hstd m m (by omega) (by omega)
  let rhs : SingCohomology (E × E) ((m + m) + 4) :=
    cohomologyCast (by omega : (m + 4) + m = (m + m) + 4) (cupProduct (m + 4) m φ₁ u₂) +
    cohomologyCast (by omega : m + (m + 4) = (m + m) + 4) (cupProduct m (m + 4) u₁ φ₂)
  let c₂ : SingCohomology (E × E) ((m + m) + 4) := cohomologyMap (swapProd E E) ((m + m) + 4) c₁
  have hcomp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(Y, Z)) (g : C(X, Y)) (n : ℕ) (x : SingCohomology Z n),
      cohomologyMap g n (cohomologyMap f n x) = cohomologyMap (f.comp g) n x := fun f g n x => by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hfst : (ContinuousMap.fst : C(E × E, E)).comp (swapProd E E) = ContinuousMap.snd := by ext _; rfl
  have hsnd : (ContinuousMap.snd : C(E × E, E)).comp (swapProd E E) = ContinuousMap.fst := by ext _; rfl
  have hp1 : ((homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp ContinuousMap.fst).comp
      (swapProd E E) = (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp ContinuousMap.snd := by ext _; rfl
  have hp2 : ((homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp ContinuousMap.snd).comp
      (swapProd E E) = (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp ContinuousMap.fst := by ext _; rfl
  have hφ1 : cohomologyMap (swapProd E E) (m + 4) φ₁ = φ₂ := by
    dsimp only [φ₁, φ₂]; rw [hcomp, hfst]
  have hφ2 : cohomologyMap (swapProd E E) (m + 4) φ₂ = φ₁ := by
    dsimp only [φ₁, φ₂]; rw [hcomp, hsnd]
  have hu1 : cohomologyMap (swapProd E E) m u₁ = u₂ := by
    dsimp only [u₁, u₂]; rw [hcomp, hp1]
  have hu2 : cohomologyMap (swapProd E E) m u₂ = u₁ := by
    dsimp only [u₁, u₂]; rw [hcomp, hp2]
  have hrhs_swap : cohomologyMap (swapProd E E) ((m + m) + 4) rhs = rhs := by
    dsimp only [rhs]
    rw [map_add, cohomologyMap_cast, cohomologyMap_cast, cupProduct_natural, cupProduct_natural,
        hφ1, hu2, hu1, hφ2,
        cupProduct_comm (E × E) (m + 4) m φ₂ u₁,
        cupProduct_comm (E × E) m (m + 4) u₂ φ₁,
        cohomologyCast_comp, cohomologyCast_comp]
    exact add_comm _ _
  have hc₂_indet : op.val (m + m) (cupProduct m m u₁ u₂) - c₂ ∈ indeterminacy S α z 5 hN (m + m) := by
    have hswap_cup : cohomologyMap (swapProd E E) (m + m) (cupProduct m m u₁ u₂) = cupProduct m m u₁ u₂ := by
      rw [cupProduct_natural, hu1, hu2, cupProduct_comm (E × E) m m u₂ u₁]
      rfl
    have h1 := indet_natural hα hN (swapProd E E) (m + m) hc₁_indet
    rw [map_sub] at h1
    have hnat := op.natural (swapProd E E) (m + m) (cupProduct m m u₁ u₂) hdom
    rw [hswap_cup] at hnat
    have heq : op.val (m + m) (cupProduct m m u₁ u₂) - c₂ =
        (op.val (m + m) (cupProduct m m u₁ u₂) -
          cohomologyMap (swapProd E E) ((m + m) + 4) (op.val (m + m) (cupProduct m m u₁ u₂))) +
        (cohomologyMap (swapProd E E) ((m + m) + 4) (op.val (m + m) (cupProduct m m u₁ u₂)) - c₂) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [heq]; exact Submodule.add_mem _ hnat h1
  let i := homotopyFiberIncl td.kMap (emBasepoint m)
  have hD₁ : cohomologyMap (ContinuousMap.prodMap i (ContinuousMap.id E)) ((m + m) + 4) (c₁ - rhs) = 0 := by
    rw [map_sub, sub_eq_zero]; exact hc₁_fib
  have hD₂ : cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E) i) ((m + m) + 4) (c₂ - rhs) = 0 := by
    rw [map_sub, sub_eq_zero, ← hrhs_swap]
    dsimp only [c₂]
    have hcomm : (swapProd E E).comp (ContinuousMap.prodMap (ContinuousMap.id E) i) =
        (ContinuousMap.prodMap i (ContinuousMap.id E)).comp (swapProd E _) := by ext _ <;> rfl
    rw [hcomp, hcomp, hcomm, ← hcomp, ← hcomp, hc₁_fib]
  have hdiff : (c₁ - rhs) - (c₂ - rhs) ∈ indeterminacy S α z 5 hN (m + m) := by
    have heq : (c₁ - rhs) - (c₂ - rhs) =
        (op.val (m + m) (cupProduct m m u₁ u₂) - c₂) - (op.val (m + m) (cupProduct m m u₁ u₂) - c₁) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    rw [heq]; exact Submodule.sub_mem _ hc₂_indet hc₁_indet
  have hkill : (c₁ - rhs) ∈ indeterminacy S α z 5 hN (m + m) :=
    cartanProdKunnethKillK2 S α σ hS hα ι d m m hm hm td td (c₁ - rhs) (c₂ - rhs) hD₁ hD₂ hdiff
  have hfinal : op.val (m + m) (cupProduct m m u₁ u₂) - rhs =
      (op.val (m + m) (cupProduct m m u₁ u₂) - c₁) + (c₁ - rhs) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hfinal]; exact Submodule.add_mem (indeterminacy S α z 5 hN (m + m)) hc₁_indet hkill

set_option maxHeartbeats 1600000 in
/-- Main theorem for `M10M_SYS_VAL_K2VANISH`: universal `Φ_{0,2}` vanishes on `y^{2^{k'}}` in
`ℂP^∞` for all `k' ≥ 3`. -/
theorem universalCosetVanishK2 : UniversalCosetVanishK2 := by
  intro S α σ hS hα hσ ι U z hN hcut hz hrel hstd k' hk' CP hCP
  let d := stdCycleK2 z hN hcut hz hrel hstd
  let op := (U.genOp z 5 hN 2 hcut hz hrel).op
  let t : ℕ := 2 ^ (k' - 3)
  have hs_eq : 2 ^ (k' - 1) = 2 ^ 2 * t := by
    dsimp only [t]; rw [← Nat.pow_add]; congr 1; omega
  have h2k'_eq : 2 ^ k' = 2 ^ 2 * (2 * t) := by
    dsimp only [t]
    calc 2 ^ k' = 2 ^ (2 + (1 + (k' - 3))) := by congr 1; omega
      _ = 2 ^ 2 * (2 ^ 1 * 2 ^ (k' - 3)) := by rw [Nat.pow_add, Nat.pow_add]
      _ = 2 ^ 2 * (2 * 2 ^ (k' - 3)) := by norm_num
  let m : ℕ := 2 * (2 ^ 2 * t)
  have hm_gt : 5 < m := by
    have ht : 1 ≤ t := Nat.two_pow_pos _
    dsimp only [m]; omega
  have hm_sum : m + m = 2 * 2 ^ k' := by dsimp only [m]; rw [h2k'_eq]; ring
  have ⟨hdom_u, hbot_u⟩ := cpDomainAndIndetBotK2 hα z hN CP hCP t
  have ⟨hdom_sq, hbot_sq⟩ := cpDomainAndIndetBotK2 hα z hN CP hCP (2 * t)
  have hdom_2k' : InDomain S 2 (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) := by
    rw [h2k'_eq]; exact hdom_sq
  have hbot_2k' : indeterminacy S α z 5 hN (X := CP.space) (2 * 2 ^ k') = ⊥ := by
    rw [h2k'_eq]; exact hbot_sq
  let X' := GeomReal (singSimpSet CP.space)
  let ε := geomRealCounit CP.space
  have hε_bij := counit_cohomology_bijective CP.space
  have hbot_X' : ∀ (n : ℕ), indeterminacy S α z 5 hN (X := CP.space) n = ⊥ →
      indeterminacy S α z 5 hN (X := X') n = ⊥ := fun n hbot => by
    rw [Submodule.eq_bot_iff]; intro y hy
    have hy' : cohomologyMap ε (n + (5 - 1)) ((counitEquiv CP.space (n + (5 - 1))).symm y) = y :=
      (counitEquiv CP.space (n + (5 - 1))).apply_symm_apply y
    have hmem : (counitEquiv CP.space (n + (5 - 1))).symm y ∈ indeterminacy S α z 5 hN n :=
      mem_indet_of_counit hα (by rw [hy']; exact hy)
    rw [hbot, Submodule.mem_bot] at hmem
    rw [← hy', hmem, map_zero]
  have hbot_u_X' := hbot_X' m hbot_u
  have hbot_2k'_X' := hbot_X' (2 * 2 ^ k') hbot_2k'
  have hbot_mm_X' : indeterminacy S α z 5 hN (X := X') (m + m) = ⊥ := by
    rw [hm_sum]; exact hbot_2k'_X'
  let td := tdK2 U z hN hcut hz hrel hstd m (by omega)
  let E := HomotopyFiber td.kMap (td.kMap (emBasepoint m))
  let u := cupPowEven CP.y (2 ^ 2 * t)
  obtain ⟨g₁, hg₁⟩ := twoStageLiftK2 hS (by omega) td u hdom_u
  let g : C(X', E × E) := ⟨fun x => (g₁ x, g₁ x), g₁.continuous.prod_mk g₁.continuous⟩
  have hφ₁ : cohomologyMap g₁ (m + 4) td.φ = cohomologyMap ε (m + 4) (op.val m u) := by
    have hc := (U.genOp z 5 hN 2 hcut hz hrel).compat m (by omega) g₁
    have hg₁' : cohomologyMap ((homotopyFiberProj (prodSqMap U.sqMap m (by omega) 2)
        ((prodSqMap U.sqMap m (by omega) 2) (emBasepoint m))).comp g₁) m (ι.ι m) =
        cohomologyMap ε m u := hg₁
    rw [hg₁', hbot_u_X', Submodule.mem_bot, sub_eq_zero] at hc
    have hn := op.natural ε m u hdom_u
    rw [hbot_u_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hc.symm.trans hn
  obtain ⟨hprod_dom, hprod_cartan⟩ :=
    universalDiagCartanK2 S α σ hS hα hσ ι U z hN hcut hz hrel hstd m hm_gt
  let u₁ : SingCohomology (E × E) m :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m (ι.ι m)
  let u₂ : SingCohomology (E × E) m :=
    cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m (ι.ι m)
  let φ₁ : SingCohomology (E × E) (m + 4) := cohomologyMap ContinuousMap.fst (m + 4) td.φ
  let φ₂ : SingCohomology (E × E) (m + 4) := cohomologyMap ContinuousMap.snd (m + 4) td.φ
  have hgu₁ : cohomologyMap g m u₁ = cohomologyMap ε m u := by
    dsimp only [u₁]; rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ContinuousMap.comp_assoc]; exact hg₁
  have hgu₂ : cohomologyMap g m u₂ = cohomologyMap ε m u := by
    dsimp only [u₂]; rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ContinuousMap.comp_assoc]; exact hg₁
  have hgφ₁ : cohomologyMap g (m + 4) φ₁ = cohomologyMap ε (m + 4) (op.val m u) := by
    dsimp only [φ₁]; rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; exact hφ₁
  have hgφ₂ : cohomologyMap g (m + 4) φ₂ = cohomologyMap ε (m + 4) (op.val m u) := by
    dsimp only [φ₂]; rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; exact hφ₁
  have hpull : cohomologyMap g ((m + m) + 4) (op.val (m + m) (cupProduct m m u₁ u₂)) =
      cohomologyMap g ((m + m) + 4)
        (cohomologyCast (by omega : (m + 4) + m = (m + m) + 4) (cupProduct (m + 4) m φ₁ u₂) +
         cohomologyCast (by omega : m + (m + 4) = (m + m) + 4) (cupProduct m (m + 4) u₁ φ₂)) := by
    have hmem := indet_natural hα hN g (m + m) hprod_cartan
    rw [hbot_mm_X', Submodule.mem_bot, map_sub, sub_eq_zero] at hmem
    exact hmem
  have hnat_g : op.val (m + m) (cohomologyMap g (m + m) (cupProduct m m u₁ u₂)) =
      cohomologyMap g ((m + m) + 4) (op.val (m + m) (cupProduct m m u₁ u₂)) := by
    have hn := op.natural g (m + m) (cupProduct m m u₁ u₂) hprod_dom
    rw [hbot_mm_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hn
  have hgcup : cohomologyMap g (m + m) (cupProduct m m u₁ u₂) =
      cohomologyMap ε (m + m) (cupProduct m m u u) := by
    rw [cupProduct_natural, hgu₁, hgu₂, ← cupProduct_natural]
  have hcup_pow : cupPowEven CP.y (2 ^ k') = cohomologyCast hm_sum (cupProduct m m u u) := by
    rw [cupPowEven_cast CP.y (by rw [h2k'_eq]; ring : 2 ^ 2 * t + 2 ^ 2 * t = 2 ^ k'),
      cupPowEven_add CP.y (2 ^ 2 * t) (2 ^ 2 * t), cohomologyCast_comp]
  apply (hε_bij (2 * 2 ^ k' + 4)).1
  rw [map_zero]
  have hnat_ε : cohomologyMap ε (2 * 2 ^ k' + 4) (op.val (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k'))) =
      op.val (2 * 2 ^ k') (cohomologyMap ε (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k'))) := by
    have hn := op.natural ε (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) hdom_2k'
    rw [hbot_2k'_X', Submodule.mem_bot, sub_eq_zero] at hn
    exact hn.symm
  have hadd_self : ∀ {n : ℕ} (a : SingCohomology X' n), a + a = 0 := fun a => by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [← one_smul (ZMod 2) a, ← add_smul, h11, zero_smul]
  rw [hnat_ε, hcup_pow, cohomologyMap_cast, op_val_cast op hm_sum, ← hgcup, hnat_g, hpull,
      map_add, cohomologyMap_cast, cohomologyMap_cast, cupProduct_natural, cupProduct_natural,
      hgφ₁, hgu₂, hgu₁, hgφ₂,
      cupProduct_comm X' m (m + 4) (cohomologyMap ε m u) (cohomologyMap ε (m + 4) (op.val m u)),
      cohomologyCast_comp, hadd_self, map_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Basic
