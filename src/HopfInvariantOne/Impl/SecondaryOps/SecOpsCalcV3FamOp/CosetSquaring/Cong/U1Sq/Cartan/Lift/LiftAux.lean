import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.RelCup

/-!
# Auxiliary Lift and Transgression Lemmas for `CartanProdFiberLift`

Provides `lift_map_to_twoStage`, `sq_proj_fund_eq_zero`, and `connectingMap_pull_loopClass`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux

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
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision (connectingMap_natural restrictPairMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.RelCup

noncomputable section

private lemma nullhomotopic_of_cohomology_zero (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι_q : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q)
    (h : C(GeomReal S, emSpace q))
    (hh : cohomologyMap h q ι_q = 0)
    (b₀ : emSpace q) :
    ContinuousMap.Homotopic (ContinuousMap.const (GeomReal S) b₀) h := by
  have hskel := skelCompressAndExtendEM S q hq
  obtain ⟨h₁, hhom₁, hsk₁⟩ := hskel.1 h
  have hh₁ : cohomologyMap h₁ q ι_q = 0 := by
    obtain ⟨H₁⟩ := hhom₁
    rw [← HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H₁ q, hh]
  obtain ⟨h₂, hhom₂, hsk₂⟩ :=
    killDimQObstructionEM sphereNullhomotopicInEM S q hq ι_q hι_q h₁ hsk₁ hh₁
  have hhom₃ : ContinuousMap.Homotopic h₂ (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    hskel.2 h₂ hsk₂
  have hhom_base : ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    hhom₁.trans (hhom₂.trans hhom₃)
  haveI : PathConnectedSpace (emSpace q) := emSpacePathConn q hq
  let γ : Path b₀ (emBasepoint q) := PathConnectedSpace.somePath b₀ (emBasepoint q)
  have hhom_pt :
      ContinuousMap.Homotopic (ContinuousMap.const (GeomReal S) b₀)
        (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    ⟨{ toFun := fun p => γ p.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ => γ.source
       map_one_left := fun _ => γ.target }⟩
  exact hhom_pt.trans hhom_base.symm

lemma lift_map_to_twoStage {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k} {m : ℕ} {hm : 1 ≤ m}
    (td : TwoStageUniversalData S α σ ι d m hm)
    {X : Type} [TopologicalSpace X]
    (f : C(GeomReal (singSimpSet X), emSpace m))
    (hf : ∀ r : Fin (d.J + 1), S.sq (2 ^ r.1) m (cohomologyMap f m (ι.ι m)) = 0) :
    ∃ g : C(GeomReal (singSimpSet X), HomotopyFiber td.kMap (td.kMap (emBasepoint m))),
      (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp g = f := by
  have hcoord_null : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (td.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (td.kMap.comp f)) := by
    intro r
    have hq : 1 ≤ m + 2 ^ r.1 := by have := Nat.two_pow_pos r.1; omega
    have hzero :
        cohomologyMap ((emProdProj m d.J r).comp (td.kMap.comp f))
          (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = 0 := by
      have hassoc : (emProdProj m d.J r).comp (td.kMap.comp f) =
          ((emProdProj m d.J r).comp td.kMap).comp f := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, td.hkMap r, ← hS.natural, hf r]
    exact nullhomotopic_of_cohomology_zero (singSimpSet X) (m + 2 ^ r.1) hq
      (ι.ι (m + 2 ^ r.1)) (ι.hι (m + 2 ^ r.1))
      ((emProdProj m d.J r).comp (td.kMap.comp f)) hzero (td.kMap (emBasepoint m) r)
  let H_r : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (td.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (td.kMap.comp f)) :=
    fun r => Classical.choice (hcoord_null r)
  let pathOf : GeomReal (singSimpSet X) →
      C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) :=
    fun y =>
      { toFun := fun t r => H_r r (t, y)
        continuous_toFun := continuous_pi fun r =>
          (H_r r).continuous.comp (continuous_id.prod_mk continuous_const) }
  have hpath_cont : Continuous pathOf := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun r =>
      (H_r r).continuous.comp (continuous_snd.prod_mk continuous_fst)
  exact ⟨{ toFun := fun y =>
             ⟨(f y, pathOf y),
               ⟨funext fun r => (H_r r).map_zero_left y,
                funext fun r => (H_r r).map_one_left y⟩⟩
           continuous_toFun := (f.continuous.prod_mk hpath_cont).subtype_mk _ },
         by ext _; rfl⟩

lemma sq_proj_fund_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k} {m : ℕ} {hm : 1 ≤ m}
    (td : TwoStageUniversalData S α σ ι d m hm) (r : ℕ) (hr : r ≤ d.J) :
    S.sq (2 ^ r) m (cohomologyMap (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) m (ι.ι m)) = 0 := by
  let r' : Fin (d.J + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  rw [hS.natural, ← td.hkMap r', ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hassoc : ((emProdProj m d.J r').comp td.kMap).comp
      (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))) =
      (emProdProj m d.J r').comp (td.kMap.comp (homotopyFiberProj td.kMap (td.kMap (emBasepoint m)))) := by
    ext _; rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
  have hq : 1 ≤ m + 2 ^ r := by have := Nat.two_pow_pos r; omega
  exact cohomologyMap_eq_zero_of_nullhomotopic hq _
    ⟨td.kMap (emBasepoint m), kMap_comp_proj_nullhomotopic td.kMap (td.kMap (emBasepoint m))⟩

lemma relCohomologyMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relCohomologyMap f hf n = relCohomologyMap g hg n := by
  subst h; rfl

lemma relCohomologyMap_relCohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {a b : ℕ} (h : a = b)
    (z : RelSingCohomology Y B a) :
    relCohomologyMap f hf b (relCohomologyCast h z) =
      relCohomologyCast h (relCohomologyMap f hf a z) := by
  subst h; rfl

lemma connectingMap_cohomologyCast {X : Type} [TopologicalSpace X] (A : Set X)
    {a b : ℕ} (h : a = b) (z : SingCohomology A a) :
    connectingMap X A b (cohomologyCast h z) =
      relCohomologyCast (congrArg (· + 1) h) (connectingMap X A a z) := by
  subst h; rfl

lemma connectingMap_pull_loopClass
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) {B : Type} [TopologicalSpace B] {m J : ℕ} (hm : 1 ≤ m)
    (kMap : C(B, ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1))) (x₀ : B)
    {X : Type} [TopologicalSpace X] {A : Set X}
    (g : C(X, HomotopyFiber kMap (kMap x₀)))
    (hg : Set.MapsTo g A ((homotopyFiberProj kMap (kMap x₀)) ⁻¹' {x₀}))
    (r : Fin (J + 1)) :
    let K := ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)
    let b₀ : K := kMap x₀
    let q : ℕ := m + 2 ^ r.1 - 1
    let g_F : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace K b₀) :=
      (hofibFiberHomeoLoop kMap x₀ : C(↥((homotopyFiberProj kMap b₀) ⁻¹' {x₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)).comp
        (restrictPairMap g hg)
    ∃ z_rel : RelSingCohomology K ({b₀} : Set K) (q + 1),
      relToAbsMap K ({b₀} : Set K) (q + 1) z_rel =
        cohomologyCast (by have := Nat.two_pow_pos r.1; omega : m + 2 ^ r.1 = q + 1)
          (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) ∧
      connectingMap X A q (cohomologyMap g_F q (loopClass S σ ι m J hm b₀ r)) =
        relCohomologyMap (kMap.comp ((homotopyFiberProj kMap b₀).comp g))
          (fun a ha => by
            change kMap ((homotopyFiberProj kMap b₀) (g a)) = kMap x₀
            exact congrArg kMap (hg ha))
          (q + 1) z_rel := by
  intro K b₀ q g_F
  have hq : 1 ≤ q := by have := Nat.two_pow_pos r.1; omega
  let p := homotopyFiberProj kMap b₀
  let P := HomotopyFiber (ContinuousMap.id K) b₀
  let p_P := homotopyFiberProj (ContinuousMap.id K) b₀
  let z : SingCohomology K (q + 1) :=
    cohomologyCast (by have := Nat.two_pow_pos r.1; omega : m + 2 ^ r.1 = q + 1)
      (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))
  obtain ⟨z_rel, hz_rel⟩ := (relToAbsMap_singleton_bijective K b₀ q hq).2 z
  refine ⟨z_rel, hz_rel, ?_⟩
  let pr2 : C(HomotopyFiber kMap b₀, P) :=
    ⟨fun e => ⟨(kMap e.1.1, e.1.2), e.2.1, e.2.2⟩,
      ((kMap.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hpr2_maps : Set.MapsTo (pr2.comp g) A (p_P ⁻¹' {b₀}) := by
    intro a ha; change kMap (p (g a)) = kMap x₀; exact congrArg kMap (hg ha)
  have hmaster := congrArg (relCohomologyMap (pr2.comp g) hpr2_maps (q + 1))
    (connectingMap_pathSpace_eq_ev1 S σ hS hσ b₀ hq z_rel)
  rw [connectingMap_natural (pr2.comp g) hpr2_maps q] at hmaster
  have hy_eq : (σ.susp q hq).symm (cohomologyMap (evalLoop K b₀) (q + 1) (relToAbsMap K ({b₀} : Set K) (q + 1) z_rel)) =
      loopClass S σ ι m J hm b₀ r := by
    rw [hz_rel]; dsimp only [z, loopClass]
    rw [cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hloop_comp : (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)).comp
      (restrictPairMap (pr2.comp g) hpr2_maps) = g_F := by
    ext a; rfl
  have hcomm : p_P.comp (pr2.comp g) = kMap.comp (p.comp g) := by ext a; rfl
  have hL := LinearMap.congr_fun
    (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
      p_P (Set.mapsTo_preimage p_P {b₀}) (pr2.comp g) hpr2_maps (q + 1)) z_rel
  simp only [LinearMap.comp_apply] at hL
  have hR := LinearMap.congr_fun
    (cohomologyMap_comp (f := restrictPairMap (pr2.comp g) hpr2_maps)
      (g := (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀))) q)
    (loopClass S σ ι m J hm b₀ r)
  simp only [LinearMap.comp_apply] at hR
  rw [hy_eq, ← hR, hloop_comp] at hmaster
  rw [← hmaster, ← hL]
  exact LinearMap.congr_fun (relCohomologyMap_congr hcomm _ _ (q + 1)) z_rel

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.LiftAux
