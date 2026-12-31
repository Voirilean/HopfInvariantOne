import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.FundClasses
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenTower
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenLift

/-!
# Universal Two-Stage Postnikov Coset Secondary Operation System (`M10M_SYS_VAL_UNIV`)

Proves `UniversalCosetSystemExists` (Adams 1960, §§3.3–3.6, Theorem 3.6.1) for all minimal cycles
`(z, N, hN, J, hcut, hz, hrel)` over a single shared coordinate classifying family
`sqMap m hm r : C(emSpace m, emSpace (m + 2^r))` realizing `Sq^{2^r}(ι_m)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.FundClasses
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenTower
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenLift

noncomputable section

private lemma sharedSqMap_exists (S : SteenrodSquareOperations) (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    ∃ f : C(emSpace m, emSpace (m + 2 ^ r)),
      cohomologyMap f (m + 2 ^ r) (emFundClasses.ι (m + 2 ^ r)) =
        S.sq (2 ^ r) m (emFundClasses.ι m) := by
  obtain ⟨ψ, hψ⟩ := rep_on_geomReal (emSimpSet m) (m + 2 ^ r)
    (by have := Nat.two_pow_pos r; omega) (S.sq (2 ^ r) m (emFundClasses.ι m))
  exact ⟨geomRealMap ψ, hψ⟩

private def sharedSqMap (S : SteenrodSquareOperations) (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    C(emSpace m, emSpace (m + 2 ^ r)) :=
  (sharedSqMap_exists S m hm r).choose

private lemma hsharedSqMap (S : SteenrodSquareOperations) (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    cohomologyMap (sharedSqMap S m hm r) (m + 2 ^ r) (emFundClasses.ι (m + 2 ^ r)) =
      S.sq (2 ^ r) m (emFundClasses.ι m) :=
  (sharedSqMap_exists S m hm r).choose_spec

/-- Every minimal cycle of internal degree `N ≤ 1` is identically zero. -/
private lemma minimalCycle_zero_of_le_one {z : ℕ →₀ SteenrodAlgebra} {N : ℕ}
    (hN : FreeHomogDeg z N) (hz : IsMinimalCycle z) (hN1 : N ≤ 1) (r : ℕ) :
    z r = 0 := by
  cases r with
  | zero =>
    by_cases h0 : N = 0
    · exact (hN 0).1 (by omega)
    · have h1 : N = 1 := by omega
      have hmem : z 0 ∈ steenrodDegreePiece 0 := by
        have h := (hN 0).2
        rw [h1] at h
        simpa using h
      rw [eq_aug_smul_one_of_mem_degreePiece_zero hmem, hz.2 0, zero_smul]
  | succ r' =>
    have hpow : 2 ≤ 2 ^ (r' + 1) := by
      have := Nat.two_pow_pos r'
      rw [Nat.pow_succ]; omega
    exact (hN (r' + 1)).1 (by omega)

/-- Trivial universal coset operation for minimal cycles of internal degree `N ≤ 1` (`z = 0`). -/
private def zeroGenUniversalCosetOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (hα : SteenrodActionProps S α)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
    (hz : IsMinimalCycle z) (hN1 : N ≤ 1) :
    GenUniversalCosetOp S α σ emFundClasses sqMap z N hN J where
  op := {
    val := fun _ _ => 0
    additive_mod := fun _ _ _ _ => by simp
    natural := fun _ _ _ _ => by simp
    stable := fun _ _ _ _ => by simp
    peterson_stein := fun _ _ _ _ _ => by simp
  }
  univ := fun m hm => {
    φ := 0
    hφ_fiber := by
      rw [map_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hr
      · unfold coefActLow
        have hzr : (⟨z r.1, (hN r.1).2⟩ : ↥(steenrodDegreePiece (N - 2 ^ r.1))) = 0 :=
          Subtype.ext (minimalCycle_zero_of_le_one hN hz hN1 r.1)
        rw [hzr, act_zero_elem hα, map_zero]
      · rfl
  }
  compat := fun _ _ _ _ _ => by simp

private lemma inDomain_of_lift {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m))
    (J m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (prodSqMap sqMap m hm J) ((prodSqMap sqMap m hm J) (emBasepoint m)))) :
    InDomain S J m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) := by
  intro r hr
  let r' : Fin (J + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hk : cohomologyMap ((emProdProj m J r').comp (prodSqMap sqMap m hm J)) (m + 2 ^ r)
      (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m) := by
    have hcomp : (emProdProj m J r').comp (prodSqMap sqMap m hm J) = sqMap m hm r := by
      ext _; rfl
    rw [hcomp]; exact hsqMap m hm r
  rw [hS.natural, ← hk, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hassoc : ((emProdProj m J r').comp (prodSqMap sqMap m hm J)).comp
      ((homotopyFiberProj _ _).comp g) =
      ((emProdProj m J r').comp ((prodSqMap sqMap m hm J).comp (homotopyFiberProj _ _))).comp g := by
    ext _; rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
  let pr := homotopyFiberProj (prodSqMap sqMap m hm J) ((prodSqMap sqMap m hm J) (emBasepoint m))
  have hnull : ContinuousMap.Homotopic
      ((emProdProj m J r').comp ((prodSqMap sqMap m hm J).comp pr))
      (ContinuousMap.const _ ((prodSqMap sqMap m hm J) (emBasepoint m) r')) := by
    obtain ⟨H⟩ := kMap_comp_proj_nullhomotopic (prodSqMap sqMap m hm J)
      ((prodSqMap sqMap m hm J) (emBasepoint m))
    exact ⟨{
      toFun := fun p => emProdProj m J r' (H p)
      continuous_toFun := (emProdProj m J r').continuous.comp H.continuous
      map_zero_left := fun x => congrArg (emProdProj m J r') (H.map_zero_left x)
      map_one_left := fun x => congrArg (emProdProj m J r') (H.map_one_left x) }⟩
  have h0 : cohomologyMap
      ((emProdProj m J r').comp ((prodSqMap sqMap m hm J).comp pr))
      (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = 0 :=
    cohomologyMap_eq_zero_of_nullhomotopic (by have := Nat.two_pow_pos r; omega) _ ⟨_, hnull⟩
  rw [h0, map_zero]

private def opVal {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m))
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenStableAdditiveTower S α σ ι sqMap z N hN J)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    SingCohomology X (m + (N - 1)) :=
  if h : 1 ≤ m ∧ InDomain S J m u then
    let g := Classical.choose (genHomotopyFiberLift hS ι sqMap hsqMap J m h.1 u h.2)
    (counitEquiv X (m + (N - 1))).symm (cohomologyMap g (m + (N - 1)) (T.univ m h.1).φ)
  else 0

private lemma counit_opVal_sub_lift {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m))
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenStableAdditiveTower S α σ ι sqMap z N hN J)
    {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m) (u : SingCohomology X m)
    (hu : InDomain S J m u)
    (g : C(GeomReal (singSimpSet X),
      HomotopyFiber (prodSqMap sqMap m hm J) ((prodSqMap sqMap m hm J) (emBasepoint m))))
    (hg : cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
      cohomologyMap (geomRealCounit X) m u) :
    cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m u) -
      cohomologyMap g (m + (N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α z N hN m := by
  have hcond : 1 ≤ m ∧ InDomain S J m u := ⟨hm, hu⟩
  simp only [opVal, dif_pos hcond]
  change counitEquiv X (m + (N - 1)) _ - _ ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact genTowerLiftUnique hα T m hm
    (Classical.choose (genHomotopyFiberLift hS ι sqMap hsqMap J m hm u hu)) g
    ((Classical.choose_spec (genHomotopyFiberLift hS ι sqMap hsqMap J m hm u hu)).trans hg.symm)

private def posGenUniversalCosetOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (hS : SteenrodSquaresAxioms S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (emFundClasses.ι (m + 2 ^ r)) =
        S.sq (2 ^ r) m (emFundClasses.ι m))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hN2 : 2 ≤ N)
    (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hrel : RelHolds S α z N hN) :
    GenUniversalCosetOp S α σ emFundClasses sqMap z N hN J := by
  let T : GenStableAdditiveTower S α σ emFundClasses sqMap z N hN J :=
    Classical.choice (genStableAdditiveTowerExists S α σ hS hα hσ emFundClasses sqMap hsqMap
      z N hN hN2 J hcut hrel)
  let lift := fun (m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X]
      (u : SingCohomology X m) (hu : InDomain S J m u) =>
    genHomotopyFiberLift hS emFundClasses sqMap hsqMap J m hm u hu
  have hcompat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g : C(Y, HomotopyFiber (prodSqMap sqMap m hm J) ((prodSqMap sqMap m hm J) (emBasepoint m)))),
      opVal hS hsqMap T m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (emFundClasses.ι m)) -
        cohomologyMap g (m + (N - 1)) (T.univ m hm).φ ∈
        indeterminacy S α z N hN m := by
    intro m hm Y _ g
    let u := cohomologyMap ((homotopyFiberProj _ _).comp g) m (emFundClasses.ι m)
    have hu : InDomain S J m u := inDomain_of_lift hS hsqMap J m hm g
    let g' := g.comp (geomRealCounit Y)
    have hg' : cohomologyMap ((homotopyFiberProj _ _).comp g') m (emFundClasses.ι m) =
        cohomologyMap (geomRealCounit Y) m u := by
      have hassoc : (homotopyFiberProj _ _).comp g' =
          ((homotopyFiberProj _ _).comp g).comp (geomRealCounit Y) := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
    apply mem_indet_of_counit hα
    rw [map_sub]
    have hcomp : cohomologyMap (geomRealCounit Y) (m + (N - 1))
        (cohomologyMap g (m + (N - 1)) (T.univ m hm).φ) =
        cohomologyMap g' (m + (N - 1)) (T.univ m hm).φ := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    rw [hcomp]
    exact counit_opVal_sub_lift hS hα hsqMap T m hm u hu g' hg'
  have hnat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (m : ℕ) (u : SingCohomology Y m), InDomain S J m u →
      opVal hS hsqMap T m (cohomologyMap f m u) -
        cohomologyMap f (m + (N - 1)) (opVal hS hsqMap T m u) ∈
        indeterminacy S α z N hN m := by
    intro X Y _ _ f m u hu
    by_cases hm : 1 ≤ m
    · have hfu : InDomain S J m (cohomologyMap f m u) := fun r hr => by
        rw [hS.natural, hu r hr, map_zero]
      obtain ⟨g, hg⟩ := lift m hm u hu
      have hsubY := counit_opVal_sub_lift hS hα hsqMap T m hm u hu g hg
      let gf := g.comp (geomRealMap (singSimpMap f))
      have hgf : cohomologyMap ((homotopyFiberProj _ _).comp gf) m (emFundClasses.ι m) =
          cohomologyMap (geomRealCounit X) m (cohomologyMap f m u) := by
        have h1 : (homotopyFiberProj _ _).comp gf =
            ((homotopyFiberProj _ _).comp g).comp (geomRealMap (singSimpMap f)) := by ext _; rfl
        rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hg, ← LinearMap.comp_apply,
          ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply]
      have hsubX := counit_opVal_sub_lift hS hα hsqMap T m hm (cohomologyMap f m u) hfu gf hgf
      have hpull := cohomologyMap_mem_indet hα (geomRealMap (singSimpMap f)) hsubY
      have hpull1 : cohomologyMap (geomRealMap (singSimpMap f)) (m + (N - 1))
          (cohomologyMap (geomRealCounit Y) (m + (N - 1)) (opVal hS hsqMap T m u)) =
          cohomologyMap (geomRealCounit X) (m + (N - 1))
            (cohomologyMap f (m + (N - 1)) (opVal hS hsqMap T m u)) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
          cohomologyMap_comp, LinearMap.comp_apply]
      have hpull2 : cohomologyMap (geomRealMap (singSimpMap f)) (m + (N - 1))
          (cohomologyMap g (m + (N - 1)) (T.univ m hm).φ) =
          cohomologyMap gf (m + (N - 1)) (T.univ m hm).φ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      rw [map_sub, hpull1, hpull2] at hpull
      apply mem_indet_of_counit hα
      rw [map_sub]
      have hdiff := Submodule.sub_mem _ hsubX hpull
      simpa only [sub_sub_sub_cancel_right] using hdiff
    · have h0 : ¬ (1 ≤ m ∧ InDomain S J m u) := fun h => hm h.1
      have h0' : ¬ (1 ≤ m ∧ InDomain S J m (cohomologyMap f m u)) := fun h => hm h.1
      simp only [opVal, dif_neg h0, dif_neg h0', map_zero, sub_self, Submodule.zero_mem]
  exact ⟨{
    val := fun m u => opVal hS hsqMap T m u
    additive_mod := by
      intro X _ m u v hu hv
      by_cases hm : 1 ≤ m
      · have huv : InDomain S J m (u + v) := fun r hr => by
          rw [map_add, hu r hr, hv r hr, add_zero]
        obtain ⟨g₁, hg₁⟩ := lift m hm u hu
        obtain ⟨g₂, hg₂⟩ := lift m hm v hv
        obtain ⟨g₃, hg₃, hadd⟩ := T.add_exists m hm g₁ g₂
        have hg₃' : cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (emFundClasses.ι m) =
            cohomologyMap (geomRealCounit X) m (u + v) := by
          rw [hg₃, hg₁, hg₂, map_add]
        have h1 := counit_opVal_sub_lift hS hα hsqMap T m hm u hu g₁ hg₁
        have h2 := counit_opVal_sub_lift hS hα hsqMap T m hm v hv g₂ hg₂
        have h3 := counit_opVal_sub_lift hS hα hsqMap T m hm (u + v) huv g₃ hg₃'
        apply mem_indet_of_counit hα
        rw [map_sub, map_add]
        have hcomb := Submodule.sub_mem _ (Submodule.add_mem _ h3 hadd) (Submodule.add_mem _ h1 h2)
        have heq :
            (cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m (u + v)) -
              cohomologyMap g₃ (m + (N - 1)) (T.univ m hm).φ +
            (cohomologyMap g₃ (m + (N - 1)) (T.univ m hm).φ -
              (cohomologyMap g₁ (m + (N - 1)) (T.univ m hm).φ +
                cohomologyMap g₂ (m + (N - 1)) (T.univ m hm).φ))) -
            ((cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m u) -
              cohomologyMap g₁ (m + (N - 1)) (T.univ m hm).φ) +
            (cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m v) -
              cohomologyMap g₂ (m + (N - 1)) (T.univ m hm).φ)) =
            cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m (u + v)) -
              (cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m u) +
                cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m v)) := by abel
        rwa [heq] at hcomb
      · have h1 : ¬ (1 ≤ m ∧ InDomain S J m u) := fun h => hm h.1
        have h2 : ¬ (1 ≤ m ∧ InDomain S J m v) := fun h => hm h.1
        have h3 : ¬ (1 ≤ m ∧ InDomain S J m (u + v)) := fun h => hm h.1
        simp only [opVal, dif_neg h1, dif_neg h2, dif_neg h3, add_zero, sub_self, Submodule.zero_mem]
    natural := fun f m u hu => hnat f m u hu
    stable := by
      intro X _ m hm u hu
      obtain ⟨g, hg⟩ := lift m hm u hu
      obtain ⟨s, hs_base, hs_phi⟩ := T.susp_map m hm
      let g' := s.comp (suspMap g)
      have hdom_susp : InDomain S J (m + 1) (σ.susp m hm u) := fun r hr => by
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
        ← hσ.natural g (m + (N - 1)) (by omega)] at hc3
      have hsub_u := counit_opVal_sub_lift hS hα hsqMap T m hm u hu g hg
      have hsub_susp := susp_mem_indet hα hσ.props hm hsub_u
      rw [map_sub, map_sub, hσ.natural (geomRealCounit X) (m + (N - 1)) (by omega),
        ← cohomologyMap_cast (suspMap (geomRealCounit X))] at hsub_susp
      have hcomb := Submodule.sub_mem _ (Submodule.add_mem _ hsub_susp hc2)
        (Submodule.add_mem _ hc3 hc1)
      have heq :
          (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (N - 1))
              (cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
                (σ.susp (m + (N - 1)) (by omega) (opVal hS hsqMap T m u))) -
            cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
              (σ.susp (m + (N - 1)) (by omega)
                (cohomologyMap g (m + (N - 1)) (T.univ m hm).φ)) +
          (opVal hS hsqMap T (m + 1)
              (cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u)) -
            cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (N - 1))
              (opVal hS hsqMap T (m + 1) (σ.susp m hm u)))) -
          ((cohomologyMap g' ((m + 1) + (N - 1)) (T.univ (m + 1) (by omega)).φ -
            cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
              (σ.susp (m + (N - 1)) (by omega)
                (cohomologyMap g (m + (N - 1)) (T.univ m hm).φ))) +
          (opVal hS hsqMap T (m + 1)
              (cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u)) -
            cohomologyMap g' ((m + 1) + (N - 1)) (T.univ (m + 1) (by omega)).φ)) =
          cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (N - 1))
            (cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
              (σ.susp (m + (N - 1)) (by omega) (opVal hS hsqMap T m u)) -
            opVal hS hsqMap T (m + 1) (σ.susp m hm u)) := by
        rw [map_sub]; abel
      rw [heq] at hcomb
      have hinj : Function.Injective
          (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + (N - 1))) := by
        have hdeg : (m + 1) + (N - 1) = (m + (N - 1)) + 1 := by omega
        rw [hdeg]
        exact (suspMap_counit_bijective hσ X (m + (N - 1)) (by omega)).1
      have hsurj : ∀ (r : ℕ), 2 ^ r ≤ N →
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
        have hsubX := counit_opVal_sub_lift hS hα hsqMap T m hm u hu g hg
        let j := geomRealMap (singSimpMap (subtypeIncl A))
        let e₀ : HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m)) :=
          ⟨(emBasepoint m, ContinuousMap.const _ ((prodSqMap sqMap m hm J) (emBasepoint m))), rfl, rfl⟩
        let g₀ : C(GeomReal (singSimpSet A),
            HomotopyFiber (prodSqMap sqMap m hm J) ((prodSqMap sqMap m hm J) (emBasepoint m))) :=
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
        have huniq := genTowerLiftUnique hα T m hm (g.comp j) g₀ (hbase_gj.trans hbase_g0.symm)
        have hg0_zero : cohomologyMap g₀ (m + (N - 1)) (T.univ m hm).φ = 0 :=
          cohomologyMap_const_eq_zero e₀ (m + (N - 1)) (by omega) (T.univ m hm).φ
        rw [hg0_zero, sub_zero] at huniq
        have hpull := cohomologyMap_mem_indet hα j hsubX
        have hpull1 : cohomologyMap j (m + (N - 1))
            (cohomologyMap (geomRealCounit X) (m + (N - 1)) (opVal hS hsqMap T m u)) =
            cohomologyMap (geomRealCounit A) (m + (N - 1))
              (cohomologyMap (subtypeIncl A) (m + (N - 1)) (opVal hS hsqMap T m u)) := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
            cohomologyMap_comp, LinearMap.comp_apply]
        have hpull2 : cohomologyMap j (m + (N - 1))
            (cohomologyMap g (m + (N - 1)) (T.univ m hm).φ) =
            cohomologyMap (g.comp j) (m + (N - 1)) (T.univ m hm).φ := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        rw [map_sub, hpull1, hpull2] at hpull
        apply mem_indet_of_counit hα
        have hadd := Submodule.add_mem _ hpull huniq
        simpa only [sub_add_cancel] using hadd
      · have h0 : ¬ (1 ≤ m ∧ InDomain S J m u) := fun h => hm h.1
        simp only [opVal, dif_neg h0, map_zero, Submodule.zero_mem]
  }, T.univ, hcompat⟩

/-- Main target theorem (`M10M_SYS_VAL_UNIV`): existence of fundamental classes `ι` and a
`UniversalCosetSystem S α σ ι` over a single shared coordinate classifying family `sqMap`. -/
theorem universalCosetSystemExists : UniversalCosetSystemExists := by
  intro S α σ hS hα hσ
  refine ⟨emFundClasses, ⟨{
    sqMap := sharedSqMap S
    hsqMap := hsharedSqMap S
    genOp := fun z N hN J hcut hz hrel =>
      if hN2 : 2 ≤ N then
        posGenUniversalCosetOp S α σ hS hα hσ (sharedSqMap S) (hsharedSqMap S)
          z N hN hN2 J hcut hrel
      else
        zeroGenUniversalCosetOp S α σ hα (sharedSqMap S) z N hN J hz (by omega)
  }⟩⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.Basic
