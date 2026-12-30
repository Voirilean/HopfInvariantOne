import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetExistSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.FundClasses
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.TowerUnique
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTower.Basic

/-!
# Assembly of `UniversalCosetOpExists` from `StableAdditiveTower` and CW-Approximation Lifting

Combines:
- `emFundClasses` (`CosetExist.FundClasses`),
- `homotopyFiberLift` (`M10M_SQFAM_COSET_EXIST_LIFT`),
- `stableAdditiveTowerExists` (`M10M_SQFAM_COSET_EXIST_TOWER`),
- `tower_lift_unique` (`CosetExist.TowerUnique`),
- and the CW-approximation / indeterminacy lemmas in `CosetBaseK3.PsiExist.Op.Build.Aux`

to prove `UniversalCosetOpExists` (`M10M_SQFAM_COSET_EXIST`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.FundClasses
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.TowerUnique
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTower.Basic

noncomputable section

private lemma inDomain_of_lift {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    (hS : SteenrodSquaresAxioms S) (T : StableAdditiveTower S α σ ι d)
    (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m)))) :
    InDomain S d.J m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) := by
  intro r hr
  let r' : Fin (d.J + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  rw [hS.natural, ← (T.univ m hm).hkMap r', ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hassoc : ((emProdProj m d.J r').comp (T.univ m hm).kMap).comp
      ((homotopyFiberProj _ _).comp g) =
      ((emProdProj m d.J r').comp ((T.univ m hm).kMap.comp (homotopyFiberProj _ _))).comp g := by
    ext _; rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
  let pr := homotopyFiberProj (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))
  have hnull : ContinuousMap.Homotopic
      ((emProdProj m d.J r').comp ((T.univ m hm).kMap.comp pr))
      (ContinuousMap.const _ ((T.univ m hm).kMap (emBasepoint m) r')) := by
    obtain ⟨H⟩ := kMap_comp_proj_nullhomotopic (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))
    exact ⟨{
      toFun := fun p => emProdProj m d.J r' (H p)
      continuous_toFun := (emProdProj m d.J r').continuous.comp H.continuous
      map_zero_left := fun x => congrArg (emProdProj m d.J r') (H.map_zero_left x)
      map_one_left := fun x => congrArg (emProdProj m d.J r') (H.map_one_left x) }⟩
  have h0 : cohomologyMap
      ((emProdProj m d.J r').comp ((T.univ m hm).kMap.comp pr))
      (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = 0 :=
    cohomologyMap_eq_zero_of_nullhomotopic (by have := Nat.two_pow_pos r; omega) _ ⟨_, hnull⟩
  rw [h0, map_zero]

private def opVal {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    (T : StableAdditiveTower S α σ ι d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    SingCohomology X (m + (d.N - 1)) :=
  if h : 1 ≤ m ∧ InDomain S d.J m u then
    let g := Classical.choose
      (homotopyFiberLift S α σ hS hα hσ ι k d m h.1 (T.univ m h.1) u h.2)
    (counitEquiv X (m + (d.N - 1))).symm (cohomologyMap g (m + (d.N - 1)) (T.univ m h.1).φ)
  else 0

private lemma counit_opVal_sub_lift {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    (T : StableAdditiveTower S α σ ι d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m) (u : SingCohomology X m)
    (hu : InDomain S d.J m u)
    (g : C(GeomReal (singSimpSet X),
      HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))))
    (hg : cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
      cohomologyMap (geomRealCounit X) m u) :
    cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m u) -
      cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α d.z d.N d.hN m := by
  have hcond : 1 ≤ m ∧ InDomain S d.J m u := ⟨hm, hu⟩
  simp only [opVal, dif_pos hcond]
  change counitEquiv X (m + (d.N - 1)) _ - _ ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact tower_lift_unique hα T m hm
    (Classical.choose (homotopyFiberLift S α σ hS hα hσ ι k d m hm (T.univ m hm) u hu)) g
    ((Classical.choose_spec
      (homotopyFiberLift S α σ hS hα hσ ι k d m hm (T.univ m hm) u hu)).trans hg.symm)

theorem universalCosetOpExists : UniversalCosetOpExists := by
  intro S α σ hS hα hσ
  refine ⟨emFundClasses, ?_⟩
  intro k hk d
  obtain ⟨T⟩ := stableAdditiveTowerExists S α σ hS hα hσ emFundClasses k hk d
  let lift := fun (m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X]
      (u : SingCohomology X m) (hu : InDomain S d.J m u) =>
    homotopyFiberLift S α σ hS hα hσ emFundClasses k d m hm (T.univ m hm) u hu
  let uniq := fun (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m)))) =>
    tower_lift_unique hα T m hm g₁ g₂
  have hcompat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g : C(Y, HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m)))),
      opVal hS hα hσ T m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (emFundClasses.ι m)) -
        cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ ∈
        indeterminacy S α d.z d.N d.hN m := by
    intro m hm Y _ g
    let u := cohomologyMap ((homotopyFiberProj _ _).comp g) m (emFundClasses.ι m)
    have hu : InDomain S d.J m u := inDomain_of_lift hS T m hm g
    let g' := g.comp (geomRealCounit Y)
    have hg' : cohomologyMap ((homotopyFiberProj _ _).comp g') m (emFundClasses.ι m) =
        cohomologyMap (geomRealCounit Y) m u := by
      have hassoc : (homotopyFiberProj _ _).comp g' =
          ((homotopyFiberProj _ _).comp g).comp (geomRealCounit Y) := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
    apply mem_indet_of_counit hα
    rw [map_sub]
    have hcomp : cohomologyMap (geomRealCounit Y) (m + (d.N - 1))
        (cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ) =
        cohomologyMap g' (m + (d.N - 1)) (T.univ m hm).φ := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    rw [hcomp]
    exact counit_opVal_sub_lift hS hα hσ T m hm u hu g' hg'
  have hnat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (m : ℕ) (u : SingCohomology Y m), InDomain S d.J m u →
      opVal hS hα hσ T m (cohomologyMap f m u) -
        cohomologyMap f (m + (d.N - 1)) (opVal hS hα hσ T m u) ∈
        indeterminacy S α d.z d.N d.hN m := by
    intro X Y _ _ f m u hu
    by_cases hm : 1 ≤ m
    · have hfu : InDomain S d.J m (cohomologyMap f m u) := fun r hr => by
        rw [hS.natural, hu r hr, map_zero]
      obtain ⟨g, hg⟩ := lift m hm u hu
      have hsubY := counit_opVal_sub_lift hS hα hσ T m hm u hu g hg
      let gf := g.comp (geomRealMap (singSimpMap f))
      have hgf : cohomologyMap ((homotopyFiberProj _ _).comp gf) m (emFundClasses.ι m) =
          cohomologyMap (geomRealCounit X) m (cohomologyMap f m u) := by
        have h1 : (homotopyFiberProj _ _).comp gf =
            ((homotopyFiberProj _ _).comp g).comp (geomRealMap (singSimpMap f)) := by ext _; rfl
        rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hg, ← LinearMap.comp_apply,
          ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply]
      have hsubX := counit_opVal_sub_lift hS hα hσ T m hm (cohomologyMap f m u) hfu gf hgf
      have hpull := cohomologyMap_mem_indet hα (geomRealMap (singSimpMap f)) hsubY
      have hpull1 : cohomologyMap (geomRealMap (singSimpMap f)) (m + (d.N - 1))
          (cohomologyMap (geomRealCounit Y) (m + (d.N - 1)) (opVal hS hα hσ T m u)) =
          cohomologyMap (geomRealCounit X) (m + (d.N - 1))
            (cohomologyMap f (m + (d.N - 1)) (opVal hS hα hσ T m u)) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
          cohomologyMap_comp, LinearMap.comp_apply]
      have hpull2 : cohomologyMap (geomRealMap (singSimpMap f)) (m + (d.N - 1))
          (cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ) =
          cohomologyMap gf (m + (d.N - 1)) (T.univ m hm).φ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      rw [map_sub, hpull1, hpull2] at hpull
      apply mem_indet_of_counit hα
      rw [map_sub]
      have hdiff := Submodule.sub_mem _ hsubX hpull
      simpa only [sub_sub_sub_cancel_right] using hdiff
    · have h0 : ¬ (1 ≤ m ∧ InDomain S d.J m u) := fun h => hm h.1
      have h0' : ¬ (1 ≤ m ∧ InDomain S d.J m (cohomologyMap f m u)) := fun h => hm h.1
      simp only [opVal, dif_neg h0, dif_neg h0', map_zero, sub_self, Submodule.zero_mem]
  refine ⟨⟨{
    val := fun m u => opVal hS hα hσ T m u
    additive_mod := by
      intro X _ m u v hu hv
      by_cases hm : 1 ≤ m
      · have huv : InDomain S d.J m (u + v) := fun r hr => by
          rw [map_add, hu r hr, hv r hr, add_zero]
        obtain ⟨g₁, hg₁⟩ := lift m hm u hu
        obtain ⟨g₂, hg₂⟩ := lift m hm v hv
        obtain ⟨g₃, hg₃, hadd⟩ := T.add_exists m hm g₁ g₂
        have hg₃' : cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (emFundClasses.ι m) =
            cohomologyMap (geomRealCounit X) m (u + v) := by
          rw [hg₃, hg₁, hg₂, map_add]
        have h1 := counit_opVal_sub_lift hS hα hσ T m hm u hu g₁ hg₁
        have h2 := counit_opVal_sub_lift hS hα hσ T m hm v hv g₂ hg₂
        have h3 := counit_opVal_sub_lift hS hα hσ T m hm (u + v) huv g₃ hg₃'
        apply mem_indet_of_counit hα
        rw [map_sub, map_add]
        have hcomb := Submodule.sub_mem _ (Submodule.add_mem _ h3 hadd) (Submodule.add_mem _ h1 h2)
        have heq :
            (cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m (u + v)) -
              cohomologyMap g₃ (m + (d.N - 1)) (T.univ m hm).φ +
            (cohomologyMap g₃ (m + (d.N - 1)) (T.univ m hm).φ -
              (cohomologyMap g₁ (m + (d.N - 1)) (T.univ m hm).φ +
                cohomologyMap g₂ (m + (d.N - 1)) (T.univ m hm).φ))) -
            ((cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m u) -
              cohomologyMap g₁ (m + (d.N - 1)) (T.univ m hm).φ) +
            (cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m v) -
              cohomologyMap g₂ (m + (d.N - 1)) (T.univ m hm).φ)) =
            cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m (u + v)) -
              (cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m u) +
                cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m v)) := by abel
        rwa [heq] at hcomb
      · have h1 : ¬ (1 ≤ m ∧ InDomain S d.J m u) := fun h => hm h.1
        have h2 : ¬ (1 ≤ m ∧ InDomain S d.J m v) := fun h => hm h.1
        have h3 : ¬ (1 ≤ m ∧ InDomain S d.J m (u + v)) := fun h => hm h.1
        simp only [opVal, dif_neg h1, dif_neg h2, dif_neg h3, add_zero, sub_self, Submodule.zero_mem]
    natural := fun f m u hu => hnat f m u hu
    stable := by
      intro X _ m hm u hu
      obtain ⟨g, hg⟩ := lift m hm u hu
      obtain ⟨s, hs_base, hs_phi⟩ := T.susp_map m hm
      let g' := s.comp (suspMap g)
      have hdom_susp : InDomain S d.J (m + 1) (σ.susp m hm u) := fun r hr => by
        rw [← hσ.props.susp_sq (2 ^ r) m hm u, hu r hr, map_zero, map_zero]
      have hbase_g' :
          cohomologyMap ((homotopyFiberProj _ _).comp g') (m + 1) (emFundClasses.ι (m + 1)) =
          cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u) := by
        have h1 : (homotopyFiberProj _ _).comp g' =
            ((homotopyFiberProj _ _).comp s).comp (suspMap g) := by ext _; rfl
        rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hs_base,
          ← hσ.natural g m hm, ← LinearMap.comp_apply, ← cohomologyMap_comp, hg,
          hσ.natural (geomRealCounit X) m hm]
      have hc1 := hcompat (m + 1) (by omega) g'
      rw [hbase_g'] at hc1
      have hc2 := hnat (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u) hdom_susp
      have hc3 := cohomologyMap_mem_indet hα (suspMap g) hs_phi
      rw [map_sub, ← LinearMap.comp_apply, ← cohomologyMap_comp, cohomologyMap_cast,
        ← hσ.natural g (m + (d.N - 1)) (by omega)] at hc3
      have hsub_u := counit_opVal_sub_lift hS hα hσ T m hm u hu g hg
      have hsub_susp := susp_mem_indet hα hσ.props hm hsub_u
      rw [map_sub, map_sub, hσ.natural (geomRealCounit X) (m + (d.N - 1)) (by omega),
        ← cohomologyMap_cast (suspMap (geomRealCounit X))] at hsub_susp
      have hcomb := Submodule.sub_mem _ (Submodule.add_mem _ hsub_susp hc2)
        (Submodule.add_mem _ hc3 hc1)
      have heq :
          (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (d.N - 1))
              (cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
                (σ.susp (m + (d.N - 1)) (by omega) (opVal hS hα hσ T m u))) -
            cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
              (σ.susp (m + (d.N - 1)) (by omega)
                (cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ)) +
          (opVal hS hα hσ T (m + 1)
              (cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u)) -
            cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (d.N - 1))
              (opVal hS hα hσ T (m + 1) (σ.susp m hm u)))) -
          ((cohomologyMap g' ((m + 1) + (d.N - 1)) (T.univ (m + 1) (by omega)).φ -
            cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
              (σ.susp (m + (d.N - 1)) (by omega)
                (cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ))) +
          (opVal hS hα hσ T (m + 1)
              (cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u)) -
            cohomologyMap g' ((m + 1) + (d.N - 1)) (T.univ (m + 1) (by omega)).φ)) =
          cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (d.N - 1))
            (cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
              (σ.susp (m + (d.N - 1)) (by omega) (opVal hS hα hσ T m u)) -
            opVal hS hα hσ T (m + 1) (σ.susp m hm u)) := by
        rw [map_sub]; abel
      rw [heq] at hcomb
      have hinj : Function.Injective
          (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (d.N - 1))) := by
        have hdeg : (m + 1) + (d.N - 1) = (m + (d.N - 1)) + 1 := by omega
        rw [hdeg]
        exact (suspMap_counit_bijective hσ X (m + (d.N - 1)) (by omega)).1
      have hsurj : ∀ (r : ℕ), 2 ^ r ≤ d.N →
          Function.Surjective (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + 2 ^ r - 1)) := by
        intro r _
        have hdeg : (m + 1) + 2 ^ r - 1 = (m + 2 ^ r - 1) + 1 := by
          have := Nat.two_pow_pos r; omega
        rw [hdeg]
        exact (suspMap_counit_bijective hσ X (m + 2 ^ r - 1)
          (by have := Nat.two_pow_pos r; omega)).2
      exact mem_indet_of_bijective hα (suspMap (geomRealCounit X)) (m + 1) hinj hsurj hcomb
    peterson_stein := by
      intro X _ A m u hu hA
      by_cases hm : 1 ≤ m
      · obtain ⟨g, hg⟩ := lift m hm u hu
        have hsubX := counit_opVal_sub_lift hS hα hσ T m hm u hu g hg
        let j := geomRealMap (singSimpMap (subtypeIncl A))
        let e₀ : HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m)) :=
          ⟨(emBasepoint m, ContinuousMap.const _ ((T.univ m hm).kMap (emBasepoint m))), rfl, rfl⟩
        let g₀ : C(GeomReal (singSimpSet A),
            HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))) :=
          ContinuousMap.const _ e₀
        have hbase_gj :
            cohomologyMap ((homotopyFiberProj _ _).comp (g.comp j)) m (emFundClasses.ι m) = 0 := by
          have h1 : (homotopyFiberProj _ _).comp (g.comp j) =
              ((homotopyFiberProj _ _).comp g).comp j := by ext _; rfl
          rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hg, ← LinearMap.comp_apply,
            ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply,
            hA, map_zero]
        have hbase_g0 :
            cohomologyMap ((homotopyFiberProj _ _).comp g₀) m (emFundClasses.ι m) = 0 :=
          cohomologyMap_const_eq_zero (emBasepoint m) m hm (emFundClasses.ι m)
        have huniq := uniq m hm (g.comp j) g₀ (hbase_gj.trans hbase_g0.symm)
        have hg0_zero : cohomologyMap g₀ (m + (d.N - 1)) (T.univ m hm).φ = 0 :=
          cohomologyMap_const_eq_zero e₀ (m + (d.N - 1)) (by omega) (T.univ m hm).φ
        rw [hg0_zero, sub_zero] at huniq
        have hpull := cohomologyMap_mem_indet hα j hsubX
        have hpull1 : cohomologyMap j (m + (d.N - 1))
            (cohomologyMap (geomRealCounit X) (m + (d.N - 1)) (opVal hS hα hσ T m u)) =
            cohomologyMap (geomRealCounit A) (m + (d.N - 1))
              (cohomologyMap (subtypeIncl A) (m + (d.N - 1)) (opVal hS hα hσ T m u)) := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
            cohomologyMap_comp, LinearMap.comp_apply]
        have hpull2 : cohomologyMap j (m + (d.N - 1))
            (cohomologyMap g (m + (d.N - 1)) (T.univ m hm).φ) =
            cohomologyMap (g.comp j) (m + (d.N - 1)) (T.univ m hm).φ := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        rw [map_sub, hpull1, hpull2] at hpull
        apply mem_indet_of_counit hα
        have hadd := Submodule.add_mem _ hpull huniq
        simpa only [sub_add_cancel] using hadd
      · have h0 : ¬ (1 ≤ m ∧ InDomain S d.J m u) := fun h => hm h.1
        simp only [opVal, dif_neg h0, map_zero, Submodule.zero_mem]
  }, T.univ, hcompat⟩⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.Basic
