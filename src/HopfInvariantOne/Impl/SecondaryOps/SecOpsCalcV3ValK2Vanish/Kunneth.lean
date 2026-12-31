import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Ker
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero

/-!
# Künneth Killing of Universal Product Error Terms for `k = 2`

Adapts `CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic.cartanProdKunnethKill` to `k = 2`
(`m₁, m₂ > 5`), reusing `Kunneth.Helpers` and `Factor.Basic.prodFiberKerFactor.2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Kunneth

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Ker

noncomputable section

private lemma sphereSectionK2
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (ι : EMFundClasses) (d : StdCycle S α 2) (m : ℕ) (hm : 1 ≤ m)
    (td : TwoStageUniversalData S α σ ι d m hm) :
    ∃ s : C(Sphere m, HomotopyFiber td.kMap (td.kMap (emBasepoint m))),
      cohomologyMap ((homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp s) m (ι.ι m) ≠ 0 := by
  let f := HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap m hm
  let H : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (Sphere m) (td.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (td.kMap.comp f)) := fun r =>
    Classical.choice
      ((isNConnected_emSpace (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)).2
        m hm (by have := Nat.two_pow_pos r.1; omega)
        (ContinuousMap.const (Sphere m) (td.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (td.kMap.comp f)))
  let pathOf : C(Sphere m, C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))) :=
    { toFun := fun x =>
        { toFun := fun t r => H r (t, x)
          continuous_toFun :=
            continuous_pi fun r => (H r).continuous.comp (continuous_id.prod_mk continuous_const) }
      continuous_toFun :=
        ContinuousMap.continuous_of_continuous_uncurry _
          (continuous_pi fun r => (H r).continuous.comp (continuous_snd.prod_mk continuous_fst)) }
  let s : C(Sphere m, HomotopyFiber td.kMap (td.kMap (emBasepoint m))) :=
    { toFun := fun x =>
        ⟨(f x, pathOf x), funext fun r => (H r).map_zero_left x, funext fun r => (H r).map_one_left x⟩
      continuous_toFun := (f.continuous.prod_mk pathOf.continuous).subtype_mk _ }
  refine ⟨s, ?_⟩
  have hps : (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp s = f := by ext x; rfl
  rw [hps]
  exact cohomologyMap_emFundSphereMap_ne_zero m hm (ι.ι m) (ι.hι m)

private lemma fiberKerFactorK2
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (ι : EMFundClasses) (d : StdCycle S α 2)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (td₁ : TwoStageUniversalData S α σ ι d m₁ hm₁)
    (td₂ : TwoStageUniversalData S α σ ι d m₂ hm₂)
    (n : ℕ)
    (z : SingCohomology
      (HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁)) ×
       HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))) n)
    (hz : cohomologyMap (ContinuousMap.prodMap (homotopyFiberIncl td₁.kMap (emBasepoint m₁))
        (ContinuousMap.id _)) n z = 0) :
    z ∈ Submodule.span (ZMod 2)
      { w | ∃ (p q : ℕ) (hpq : p + q = n)
          (a : SingCohomology (HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))) p)
          (b : SingCohomology (HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))) q),
          cohomologyMap (homotopyFiberIncl td₁.kMap (emBasepoint m₁)) p a = 0 ∧
          w = cohomologyCast hpq (crossProd p q a b) } := by
  haveI : PathConnectedSpace ((r : Fin (d.J + 1)) → emSpace (m₁ + 2 ^ r.1)) := by
    refine ⟨⟨fun r => emBasepoint (m₁ + 2 ^ r.1)⟩, fun x y => ?_⟩
    let γ : ∀ r : Fin (d.J + 1), Path (x r) (y r) :=
      fun r => ((emSpacePathConn (m₁ + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)).joined
        (x r) (y r)).somePath
    exact ⟨⟨⟨fun t r => γ r t, continuous_pi fun r => (γ r).continuous⟩,
      funext fun r => (γ r).source, funext fun r => (γ r).target⟩⟩
  have h_fin_simp : ∀ q : ℕ, Finite ((emSimpSet m₁).obj q) := fun q => instFiniteEMCocycle m₁ q
  have h_loop_fin : ∀ q ≤ n,
      Finite (SingCohomology (Specs.SecOpsCosetModelSplit.LoopSpace
        ((r : Fin (d.J + 1)) → emSpace (m₁ + 2 ^ r.1)) (td₁.kMap (emBasepoint m₁))) q) :=
    fun q _ => loopEMProdFiniteCohom d.J (fun r => m₁ + 2 ^ r.1)
      (fun r => by change 2 ≤ m₁ + 2 ^ r.1; have := Nat.two_pow_pos r.1; omega)
      (td₁.kMap (emBasepoint m₁)) q
  have h_E1_fin : ∀ p ≤ n,
      Finite (SingCohomology (HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))) p) :=
    fun p hp => hofibSimpFiniteCohom (emSimpSet m₁) h_fin_simp td₁.kMap (td₁.kMap (emBasepoint m₁)) n
      h_loop_fin p hp
  exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Helpers.mem_kerCrossProdSpan_of_finite
    (homotopyFiberIncl td₁.kMap (emBasepoint m₁)) n h_E1_fin z hz

set_option maxHeartbeats 1600000 in
private lemma decomp_left_ker_k2
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (ι : EMFundClasses) (d : StdCycle S α 2)
    (m₁ m₂ : ℕ) (hm₁ : 5 < m₁) (hm₂ : 5 < m₂)
    (td₁ : TwoStageUniversalData S α σ ι d m₁ (by omega))
    (td₂ : TwoStageUniversalData S α σ ι d m₂ (by omega))
    (hker₁ :
      let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
      let p₁ := homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))
      let i₁ := homotopyFiberIncl td₁.kMap (emBasepoint m₁)
      (∀ x : SingCohomology E₁ 0, x ∈ Submodule.span (ZMod 2) {cohomologyOne E₁}) ∧
      (∀ q : ℕ, 1 ≤ q → q < m₁ → Subsingleton (SingCohomology E₁ q)) ∧
      (∀ x : SingCohomology E₁ m₁, cohomologyMap i₁ m₁ x = 0 →
        x ∈ Submodule.span (ZMod 2) {cohomologyMap p₁ m₁ (ι.ι m₁)}) ∧
      (∀ q : ℕ, m₁ < q → q ≤ m₁ + 4 →
        ∀ x : SingCohomology E₁ q, cohomologyMap i₁ q x = 0 → x = 0))
    (hker₂ :
      let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
      (∀ x : SingCohomology E₂ 0, x ∈ Submodule.span (ZMod 2) {cohomologyOne E₂}) ∧
      (∀ q : ℕ, 1 ≤ q → q < m₂ → Subsingleton (SingCohomology E₂ q)))
    {D : SingCohomology
      (HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁)) ×
       HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂)))
      ((m₁ + m₂) + (d.N - 1))}
    (hmem : D ∈ Submodule.span (ZMod 2)
      { w | ∃ (p q : ℕ) (hpq : p + q = (m₁ + m₂) + (d.N - 1))
          (a : SingCohomology (HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))) p)
          (b : SingCohomology (HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))) q),
          cohomologyMap (homotopyFiberIncl td₁.kMap (emBasepoint m₁)) p a = 0 ∧
          w = cohomologyCast hpq (crossProd p q a b) }) :
    let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
    let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
    let u₁₀ : SingCohomology E₁ m₁ :=
      cohomologyMap (homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))) m₁ (ι.ι m₁)
    ∃ (b₁ : SingCohomology E₂ (m₂ + (d.N - 1)))
      (a₁ : SingCohomology E₁ ((m₁ + m₂) + (d.N - 1))),
      D = cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
            (crossProd m₁ (m₂ + (d.N - 1)) u₁₀ b₁) +
          cohomologyCast (Nat.add_zero _)
            (crossProd ((m₁ + m₂) + (d.N - 1)) 0 a₁ (cohomologyOne E₂)) := by
  intro E₁ E₂ u₁₀
  have hN : d.N - 1 = 4 := by have := d.hNk; omega
  let pt₁ : Specs.SecOpsCosetModelSplit.LoopSpace _ (td₁.kMap (emBasepoint m₁)) :=
    ⟨ContinuousMap.const unitInterval (td₁.kMap (emBasepoint m₁)), rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z _ =>
      ∃ (b₁ : SingCohomology E₂ (m₂ + (d.N - 1)))
        (a₁ : SingCohomology E₁ ((m₁ + m₂) + (d.N - 1))),
        z = cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
              (crossProd m₁ (m₂ + (d.N - 1)) u₁₀ b₁) +
            cohomologyCast (Nat.add_zero _)
              (crossProd ((m₁ + m₂) + (d.N - 1)) 0 a₁ (cohomologyOne E₂)))
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨p, q, hpq, a, b, hia, rfl⟩
    by_cases hp0 : p = 0
    · subst hp0
      have ha0 := ker_zero_of_span_one pt₁ _ a (hker₁.1 a) hia
      exact ⟨0, 0, by simp [ha0, crossProd_zero_left, crossProd_zero_right]⟩
    · by_cases hplt : p < m₁
      · haveI : Subsingleton (SingCohomology E₁ p) := hker₁.2.1 p (by omega) hplt
        exact ⟨0, 0, by simp [Subsingleton.elim a 0, crossProd_zero_left, crossProd_zero_right]⟩
      · by_cases hpeq : p = m₁
        · subst hpeq; have hqeq : q = m₂ + (d.N - 1) := by omega
          subst hqeq
          rcases Submodule.mem_span_singleton.mp (hker₁.2.2.1 a hia) with ⟨c, rfl⟩
          exact ⟨c • b, 0, by rw [crossProd_zero_left, map_zero, add_zero, crossProd_smul_left, crossProd_smul_right]⟩
        · by_cases hple : p ≤ m₁ + 4
          · have ha0 := hker₁.2.2.2 p (by omega) hple a hia
            exact ⟨0, 0, by simp [ha0, crossProd_zero_left, crossProd_zero_right]⟩
          · by_cases hq0 : q = 0
            · subst hq0; have hpeq' : p = (m₁ + m₂) + (d.N - 1) := by omega
              subst hpeq'
              rcases Submodule.mem_span_singleton.mp (hker₂.1 b) with ⟨c, rfl⟩
              exact ⟨0, c • a, by rw [crossProd_zero_right, map_zero, zero_add, crossProd_smul_left, crossProd_smul_right]⟩
            · haveI : Subsingleton (SingCohomology E₂ q) := hker₂.2 q (by omega) (by omega)
              exact ⟨0, 0, by simp [Subsingleton.elim b 0, crossProd_zero_left, crossProd_zero_right]⟩
  · exact ⟨0, 0, by simp [crossProd_zero_left, crossProd_zero_right]⟩
  · rintro _ _ _ _ ⟨b₁, a₁, rfl⟩ ⟨b₂, a₂, rfl⟩
    exact ⟨b₁ + b₂, a₁ + a₂, by simp only [crossProd_add_left, crossProd_add_right, map_add]; abel⟩
  · rintro c _ _ ⟨b₁, a₁, rfl⟩
    exact ⟨c • b₁, c • a₁, by simp only [crossProd_smul_left, crossProd_smul_right, map_smul, smul_add]⟩
set_option maxHeartbeats 1600000 in
theorem cartanProdKunnethKillK2
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (d : StdCycle S α 2)
    (m₁ m₂ : ℕ) (hm₁ : 5 < m₁) (hm₂ : 5 < m₂)
    (td₁ : TwoStageUniversalData S α σ ι d m₁ (by omega))
    (td₂ : TwoStageUniversalData S α σ ι d m₂ (by omega))
    (D₁ D₂ : SingCohomology
      (HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁)) ×
       HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂)))
      ((m₁ + m₂) + (d.N - 1)))
    (hD₁ : cohomologyMap (ContinuousMap.prodMap (homotopyFiberIncl td₁.kMap (emBasepoint m₁))
        (ContinuousMap.id _)) ((m₁ + m₂) + (d.N - 1)) D₁ = 0)
    (hD₂ : cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id _)
        (homotopyFiberIncl td₂.kMap (emBasepoint m₂))) ((m₁ + m₂) + (d.N - 1)) D₂ = 0)
    (hdiff : D₁ - D₂ ∈ indeterminacy S α d.z d.N d.hN (m₁ + m₂)) :
    D₁ ∈ indeterminacy S α d.z d.N d.hN (m₁ + m₂) := by
  let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
  let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
  let i₁ := homotopyFiberIncl td₁.kMap (emBasepoint m₁)
  let i₂ := homotopyFiberIncl td₂.kMap (emBasepoint m₂)
  have hker₁ := universalFiberKerZeroK2 S α σ hS hα ι d m₁ hm₁ td₁
  have hker₂ := universalFiberKerZeroK2 S α σ hS hα ι d m₂ hm₂ td₂
  have hD₁_mem := fiberKerFactorK2 ι d m₁ m₂ (by omega) (by omega) td₁ td₂ _ D₁ hD₁
  obtain ⟨b₁, a₁, hD₁_eq⟩ := decomp_left_ker_k2 ι d m₁ m₂ hm₁ hm₂ td₁ td₂
    hker₁ ⟨hker₂.1, hker₂.2.1⟩ hD₁_mem
  have hD₂_swap_ker :
      cohomologyMap (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) ((m₂ + m₁) + (d.N - 1))
        (cohomologyCast (by omega : (m₁ + m₂) + (d.N - 1) = (m₂ + m₁) + (d.N - 1))
          (cohomologyMap (swapProd E₂ E₁) ((m₁ + m₂) + (d.N - 1)) D₂)) = 0 := by
    rw [cohomologyMap_cast, ← cohomologyMap_comp]
    have hcomm : (swapProd E₂ E₁).comp (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) =
        (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂).comp (swapProd _ E₁) := by ext p <;> rfl
    rw [hcomm, cohomologyMap_comp, hD₂, map_zero, map_zero]
  have hD₂_swap_mem := fiberKerFactorK2 ι d m₂ m₁ (by omega) (by omega) td₂ td₁ _ _ hD₂_swap_ker
  obtain ⟨a₂, b₂', hD₂_swap_eq⟩ := decomp_left_ker_k2 ι d m₂ m₁ hm₂ hm₁ td₂ td₁
    hker₂ ⟨hker₁.1, hker₁.2.1⟩ hD₂_swap_mem
  let u₁₀ : SingCohomology E₁ m₁ := cohomologyMap (homotopyFiberProj _ _) m₁ (ι.ι m₁)
  let u₂₀ : SingCohomology E₂ m₂ := cohomologyMap (homotopyFiberProj _ _) m₂ (ι.ι m₂)
  let b₂ : SingCohomology E₂ ((m₁ + m₂) + (d.N - 1)) :=
    cohomologyCast (by omega : (m₂ + m₁) + (d.N - 1) = (m₁ + m₂) + (d.N - 1)) b₂'
  have hD₂_eq :
      D₂ = cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
            (crossProd (m₁ + (d.N - 1)) m₂ a₂ u₂₀) +
          cohomologyCast (Nat.zero_add _)
            (crossProd 0 ((m₁ + m₂) + (d.N - 1)) (cohomologyOne E₁) b₂) := by
    have hsw : (swapProd E₂ E₁).comp (swapProd E₁ E₂) = ContinuousMap.id (E₁ × E₂) := by ext p <;> rfl
    have h1 := congrArg (cohomologyMap (swapProd E₁ E₂) ((m₂ + m₁) + (d.N - 1))) hD₂_swap_eq
    rw [cohomologyMap_cast, ← cohomologyMap_comp, hsw, cohomologyMap_id] at h1
    have h2 := congrArg (cohomologyCast (by omega : (m₂ + m₁) + (d.N - 1) = (m₁ + m₂) + (d.N - 1))) h1
    rw [cohomologyCast_trans, cohomologyCast_rfl] at h2
    rw [h2, map_add, map_add, cohomologyMap_cast, cohomologyMap_cast,
      crossProd_swapProd, crossProd_swapProd, cohomologyCast_trans, cohomologyCast_trans,
      cohomologyCast_trans, cohomologyCast_trans]
    congr 1; unfold b₂
    simp only [crossProd, cohomologyMap_cast, cupProduct_cast_right, cohomologyCast_trans]; rfl
  let e₂₀ : E₂ := ⟨(emBasepoint m₂, ContinuousMap.const unitInterval (td₂.kMap (emBasepoint m₂))), rfl, rfl⟩
  let slice₁ : C(E₁, E₁ × E₂) := ⟨fun x => (x, e₂₀), continuous_id.prod_mk continuous_const⟩
  have hslice_cross : ∀ (p q : ℕ) (x : SingCohomology E₁ p) (y : SingCohomology E₂ q),
      cohomologyMap slice₁ (p + q) (crossProd p q x y) =
        cupProduct p q x (cohomologyMap (ContinuousMap.const E₁ e₂₀) q y) := by
    intro p q x y
    simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
    have h1 : (ContinuousMap.fst : C(E₁ × E₂, E₁)).comp slice₁ = ContinuousMap.id E₁ := by ext e; rfl
    have h2 : (ContinuousMap.snd : C(E₁ × E₂, E₂)).comp slice₁ = ContinuousMap.const E₁ e₂₀ := by ext e; rfl
    rw [h1, h2, cohomologyMap_id]
  have ha₁_indet : a₁ ∈ indeterminacy S α d.z d.N d.hN (m₁ + m₂) := by
    have h := indet_natural hα d.hN slice₁ (m₁ + m₂) hdiff
    have heq : cohomologyMap slice₁ ((m₁ + m₂) + (d.N - 1)) (D₁ - D₂) = a₁ := by
      rw [sub_eq_add_coho, hD₁_eq, hD₂_eq, map_add, map_add, map_add,
        cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
        hslice_cross, hslice_cross, hslice_cross, hslice_cross,
        cohomologyMap_const_eq_zero e₂₀ (m₂ + (d.N - 1)) (by omega),
        cohomologyMap_const_eq_zero e₂₀ m₂ (by omega),
        cohomologyMap_const_eq_zero e₂₀ ((m₁ + m₂) + (d.N - 1)) (by omega), cohomologyMap_one]
      simp only [map_zero, zero_add, add_zero, (cupProduct_one E₁ _ a₁).2]
      exact cohomologyCast_rfl _
    rw [← heq]; exact h
  have ha₁_cross_indet : cohomologyCast (Nat.add_zero _)
      (crossProd ((m₁ + m₂) + (d.N - 1)) 0 a₁ (cohomologyOne E₂)) ∈
      indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂) := by
    have heq : cohomologyCast (Nat.add_zero _)
        (crossProd ((m₁ + m₂) + (d.N - 1)) 0 a₁ (cohomologyOne E₂)) =
        cohomologyMap (ContinuousMap.fst : C(E₁ × E₂, E₁)) ((m₁ + m₂) + (d.N - 1)) a₁ := by
      unfold crossProd
      rw [cohomologyMap_one, (cupProduct_one (E₁ × E₂) _ _).2]; exact cohomologyCast_rfl _
    rw [heq]; exact indet_natural hα d.hN (ContinuousMap.fst : C(E₁ × E₂, E₁)) (m₁ + m₂) ha₁_indet
  obtain ⟨s₁, hs₁⟩ := sphereSectionK2 ι d m₁ (by omega) td₁
  have hg_ne : cohomologyMap s₁ m₁ u₁₀ ≠ 0 := by simpa [u₁₀, cohomologyMap_comp] using hs₁
  have hsph_fact := prodFiberKerFactor.2 (Y := E₂) m₁ (by omega) _ hg_ne
  let g : SingCohomology (Sphere m₁) m₁ := cohomologyMap s₁ m₁ u₁₀
  let f_sph : C(Sphere m₁ × E₂, E₁ × E₂) := ContinuousMap.prodMap s₁ (ContinuousMap.id E₂)
  have hsph_indet := indet_natural hα d.hN f_sph (m₁ + m₂) hdiff
  have hN_pos : 1 ≤ d.N - 1 := by have := d.hNk; omega
  have hsph_eq : cohomologyMap f_sph ((m₁ + m₂) + (d.N - 1)) (D₁ - D₂) =
      cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
        (crossProd m₁ (m₂ + (d.N - 1)) g b₁) +
      cohomologyCast (Nat.zero_add _)
        (crossProd 0 ((m₁ + m₂) + (d.N - 1)) (cohomologyOne (Sphere m₁)) b₂) := by
    rw [sub_eq_add_coho, hD₁_eq, hD₂_eq, map_add, map_add, map_add,
      cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
      crossProd_natural, crossProd_natural, crossProd_natural, crossProd_natural,
      cohomologyMap_id, cohomologyMap_id, cohomologyMap_id, cohomologyMap_id, cohomologyMap_one]
    haveI : Subsingleton (SingCohomology (Sphere m₁) ((m₁ + m₂) + (d.N - 1))) :=
      (sphere_cohomology m₁ (by omega) _).2 (by omega) (by omega)
    haveI : Subsingleton (SingCohomology (Sphere m₁) (m₁ + (d.N - 1))) :=
      (sphere_cohomology m₁ (by omega) _).2 (by omega) (by omega)
    rw [Subsingleton.elim (cohomologyMap s₁ _ a₁) 0, Subsingleton.elim (cohomologyMap s₁ _ a₂) 0,
      crossProd_zero_left, crossProd_zero_left, map_zero, map_zero, add_zero, zero_add]
  obtain ⟨y₀, y₁, hy₁_indet, hdecomp_eq⟩ :=
    indet_sphere_prod_decomp hS hα d.hN m₁ m₂ (by omega) g hsph_fact.1 hsph_indet
  rw [hsph_eq] at hdecomp_eq
  have hb₁_indet : b₁ ∈ indeterminacy S α d.z d.N d.hN m₂ := by
    have hzero_comb :
        cohomologyCast (Nat.zero_add _)
          (crossProd 0 ((m₁ + m₂) + (d.N - 1)) (cohomologyOne (Sphere m₁)) (b₂ + y₀)) +
        cohomologyCast (by omega : m₁ + ((m₁ + m₂) + (d.N - 1) - m₁) = (m₁ + m₂) + (d.N - 1))
          (crossProd m₁ ((m₁ + m₂) + (d.N - 1) - m₁) g
            (cohomologyCast (by omega : m₂ + (d.N - 1) = (m₁ + m₂) + (d.N - 1) - m₁) (b₁ + y₁))) = 0 := by
      have hcast_g :
          cohomologyCast (by omega : m₁ + ((m₁ + m₂) + (d.N - 1) - m₁) = (m₁ + m₂) + (d.N - 1))
            (crossProd m₁ ((m₁ + m₂) + (d.N - 1) - m₁) g
              (cohomologyCast (by omega : m₂ + (d.N - 1) = (m₁ + m₂) + (d.N - 1) - m₁) (b₁ + y₁))) =
          cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
            (crossProd m₁ (m₂ + (d.N - 1)) g (b₁ + y₁)) := by
        simp only [crossProd, cohomologyMap_cast, cupProduct_cast_right, cohomologyCast_trans]
      rw [hcast_g]
      have hsum :
          (cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
              (crossProd m₁ (m₂ + (d.N - 1)) g b₁) +
            cohomologyCast (Nat.zero_add _)
              (crossProd 0 ((m₁ + m₂) + (d.N - 1)) (cohomologyOne (Sphere m₁)) b₂)) +
          (cohomologyCast (Nat.zero_add _)
              (crossProd 0 ((m₁ + m₂) + (d.N - 1)) (cohomologyOne (Sphere m₁)) y₀) +
            cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
              (crossProd m₁ (m₂ + (d.N - 1)) g y₁)) = 0 := by
        rw [hdecomp_eq, add_self_eq_zero_coho]
      rw [← hsum]; simp only [crossProd_add_right, map_add]; abel
    have hdiff_b₁ := hsph_fact.2 ((m₁ + m₂) + (d.N - 1)) (by omega) (b₂ + y₀) _ hzero_comb
    have h0 : b₁ + y₁ = 0 := (cohomologyCast _).injective (by rw [hdiff_b₁, map_zero])
    exact (eq_of_add_eq_zero_coho h0) ▸ hy₁_indet
  have hu₁₀_sq : ∀ j : ℕ, 0 < j → j ≤ d.N - 1 → S.sq j m₁ u₁₀ = 0 := by
    have hN4 : d.N - 1 = 2 ^ d.J := by rw [d.hJk]; have := d.hNk; omega
    rw [hN4]
    exact sq_eq_zero_of_pow_two_zero hα fun r hr => sq_proj_fund_eq_zero hS td₁ r hr
  rw [hD₁_eq]
  exact Submodule.add_mem _ (crossProd_mem_indet_of_sq_zero hS hα d.hN m₁ m₂ u₁₀ hu₁₀_sq hb₁_indet)
    ha₁_cross_indet

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Kunneth
