import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Assembly of `UniversalPsiOp` from `UniversalPsiTower`

Defines `psiVal` via `UniversalPsiTower.lift_exists` and the CW-approximation counit
`geomRealCounit X : |Sing(X)| → X`, and proves `additive_mod`, `natural`, `stable`, and `compat`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Build.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

private lemma cohomologyMap_mem_indetPsi {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m : ℕ} {y : SingCohomology Y (m + 4)} (hy : y ∈ indeterminacyPsi S m) :
    cohomologyMap f (m + 4) y ∈ indeterminacyPsi S m := by
  have hle : indeterminacyPsi S m ≤
      (indeterminacyPsi S m).comap (cohomologyMap f (m + 4)) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem i ?_
    refine ⟨cohomologyMap f (m + psiDeg i - 1) w, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cohomologyMap_cast, hS.natural]
  exact hle hy

private lemma susp_mem_indetPsi {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionProps S σ) {X : Type} [TopologicalSpace X]
    {m : ℕ} (hm : 1 ≤ m) {y : SingCohomology X (m + 4)} (hy : y ∈ indeterminacyPsi S m) :
    cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4) (σ.susp (m + 4) (by omega) y) ∈
      indeterminacyPsi S (m + 1) := by
  let φ : SingCohomology X (m + 4) →ₗ[ZMod 2] SingCohomology (Suspension X) ((m + 1) + 4) :=
    (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)).toLinearMap.comp
      (σ.susp (m + 4) (by omega)).toLinearMap
  have hle : indeterminacyPsi S m ≤ (indeterminacyPsi S (m + 1)).comap φ := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem i ?_
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    have hr1 : 1 ≤ m + psiDeg i - 1 := by omega
    have hdeg : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1 := by omega
    refine ⟨cohomologyCast hdeg (σ.susp (m + psiDeg i - 1) hr1 w), ?_⟩
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hs := hσ.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) hr1 w
    have hsq_cast : ∀ {a b : ℕ} (hab : a = b) (x : SingCohomology (Suspension X) a),
        S.sq (psiCoefDeg i) b (cohomologyCast hab x) =
          cohomologyCast (congrArg (· + psiCoefDeg i) hab) (S.sq (psiCoefDeg i) a x) := by
      intro a b hab x; subst hab; rfl
    rw [hsq_cast hdeg, cohomologyCast_comp, ← hs, cohomologyCast_comp,
      susp_cohomologyCast σ (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4) (by omega),
      cohomologyCast_comp]
  exact hle hy

private lemma mem_indetPsi_of_bijective {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ)
    (hinj : Function.Injective (cohomologyMap f (m + 4)))
    (hsurj : ∀ i : Fin 3, Function.Surjective (cohomologyMap f (m + psiDeg i - 1)))
    {y : SingCohomology Y (m + 4)}
    (hy : cohomologyMap f (m + 4) y ∈ indeterminacyPsi S m) :
    y ∈ indeterminacyPsi S m := by
  have hle : indeterminacyPsi S m ≤
      Submodule.map (cohomologyMap f (m + 4)) (indeterminacyPsi S m) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := hsurj i w
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    refine ⟨cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
      (S.sq (psiCoefDeg i) (m + psiDeg i - 1) v),
      Submodule.mem_iSup_of_mem i ⟨v, rfl⟩, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cohomologyMap_cast, hS.natural]
  obtain ⟨y', hy', heq⟩ := hle hy
  rwa [← hinj heq]

private lemma mem_indetPsi_of_counit {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X] {m : ℕ}
    {y : SingCohomology X (m + 4)}
    (hy : cohomologyMap (geomRealCounit X) (m + 4) y ∈ indeterminacyPsi S m) :
    y ∈ indeterminacyPsi S m :=
  mem_indetPsi_of_bijective hS (geomRealCounit X) m
    (counit_cohomology_bijective X _).1
    (fun _ => (counit_cohomology_bijective X _).2) hy

private lemma inDomainPsi_of_lift {S : SteenrodSquareOperations}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (hS : SteenrodSquaresAxioms S) (T : UniversalPsiTower S σ ι)
    (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m)))) :
    InDomainPsi S m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) := by
  intro i
  rw [hS.natural, ← (T.univ m hm).hkMap i, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hassoc : ((emPsiProdProj m i).comp (T.univ m hm).kMap).comp
      ((homotopyFiberProj _ _).comp g) =
      ((emPsiProdProj m i).comp ((T.univ m hm).kMap.comp (homotopyFiberProj _ _))).comp g := by
    ext _; rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
  let pr := homotopyFiberProj (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))
  have hnull : ContinuousMap.Homotopic
      ((emPsiProdProj m i).comp ((T.univ m hm).kMap.comp pr))
      (ContinuousMap.const _ ((T.univ m hm).kMap (emBasepoint m) i)) := by
    obtain ⟨H⟩ := kMap_comp_proj_nullhomotopic (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))
    exact ⟨{
      toFun := fun p => emPsiProdProj m i (H p)
      continuous_toFun := (emPsiProdProj m i).continuous.comp H.continuous
      map_zero_left := fun x => congrArg (emPsiProdProj m i) (H.map_zero_left x)
      map_one_left := fun x => congrArg (emPsiProdProj m i) (H.map_one_left x) }⟩
  have hpos := psiDeg_pos i
  have h0 : cohomologyMap
      ((emPsiProdProj m i).comp ((T.univ m hm).kMap.comp pr))
      (m + psiDeg i) (ι.ι (m + psiDeg i)) = 0 :=
    cohomologyMap_eq_zero_of_nullhomotopic (by omega) _ ⟨_, hnull⟩
  rw [h0, map_zero]

private def psiVal {S : SteenrodSquareOperations}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (T : UniversalPsiTower S σ ι)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    SingCohomology X (m + 4) :=
  if h : 1 ≤ m ∧ InDomainPsi S m u then
    let g := Classical.choose (T.lift_exists m h.1 u h.2)
    (counitEquiv X (m + 4)).symm (cohomologyMap g (m + 4) (T.univ m h.1).φ)
  else 0

private lemma counit_psiVal_sub_lift {S : SteenrodSquareOperations}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (T : UniversalPsiTower S σ ι)
    {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m) (u : SingCohomology X m)
    (hu : InDomainPsi S m u)
    (g : C(GeomReal (singSimpSet X),
      HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))))
    (hg : cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
      cohomologyMap (geomRealCounit X) m u) :
    cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m u) -
      cohomologyMap g (m + 4) (T.univ m hm).φ ∈
      indeterminacyPsi S m := by
  have hcond : 1 ≤ m ∧ InDomainPsi S m u := ⟨hm, hu⟩
  simp only [psiVal, dif_pos hcond]
  change counitEquiv X (m + 4) _ - _ ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact T.lift_unique_mod m hm (Classical.choose (T.lift_exists m hm u hu)) g
    ((Classical.choose_spec (T.lift_exists m hm u hu)).trans hg.symm)

theorem universalPsiOpOfTower : UniversalPsiOpOfTower := by
  intro S σ hS hσ ι T
  have hcompat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g : C(Y, HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m)))),
      psiVal T m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) -
        cohomologyMap g (m + 4) (T.univ m hm).φ ∈
        indeterminacyPsi S m := by
    intro m hm Y _ g
    let u := cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)
    have hu : InDomainPsi S m u := inDomainPsi_of_lift hS T m hm g
    let g' := g.comp (geomRealCounit Y)
    have hg' : cohomologyMap ((homotopyFiberProj _ _).comp g') m (ι.ι m) =
        cohomologyMap (geomRealCounit Y) m u := by
      have hassoc : (homotopyFiberProj _ _).comp g' =
          ((homotopyFiberProj _ _).comp g).comp (geomRealCounit Y) := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
    apply mem_indetPsi_of_counit hS
    rw [map_sub]
    have hcomp : cohomologyMap (geomRealCounit Y) (m + 4)
        (cohomologyMap g (m + 4) (T.univ m hm).φ) =
        cohomologyMap g' (m + 4) (T.univ m hm).φ := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    rw [hcomp]
    exact counit_psiVal_sub_lift T m hm u hu g' hg'
  have hnat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (m : ℕ) (u : SingCohomology Y m), InDomainPsi S m u →
      psiVal T m (cohomologyMap f m u) - cohomologyMap f (m + 4) (psiVal T m u) ∈
        indeterminacyPsi S m := by
    intro X Y _ _ f m u hu
    by_cases hm : 1 ≤ m
    · have hfu : InDomainPsi S m (cohomologyMap f m u) := fun i => by
        rw [hS.natural, hu i, map_zero]
      obtain ⟨g, hg⟩ := T.lift_exists m hm u hu
      have hsubY := counit_psiVal_sub_lift T m hm u hu g hg
      let gf := g.comp (geomRealMap (singSimpMap f))
      have hgf : cohomologyMap ((homotopyFiberProj _ _).comp gf) m (ι.ι m) =
          cohomologyMap (geomRealCounit X) m (cohomologyMap f m u) := by
        have h1 : (homotopyFiberProj _ _).comp gf =
            ((homotopyFiberProj _ _).comp g).comp (geomRealMap (singSimpMap f)) := by ext _; rfl
        rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hg, ← LinearMap.comp_apply,
          ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply]
      have hsubX := counit_psiVal_sub_lift T m hm (cohomologyMap f m u) hfu gf hgf
      have hpull := cohomologyMap_mem_indetPsi hS (geomRealMap (singSimpMap f)) hsubY
      have hpull1 : cohomologyMap (geomRealMap (singSimpMap f)) (m + 4)
          (cohomologyMap (geomRealCounit Y) (m + 4) (psiVal T m u)) =
          cohomologyMap (geomRealCounit X) (m + 4)
            (cohomologyMap f (m + 4) (psiVal T m u)) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
          cohomologyMap_comp, LinearMap.comp_apply]
      have hpull2 : cohomologyMap (geomRealMap (singSimpMap f)) (m + 4)
          (cohomologyMap g (m + 4) (T.univ m hm).φ) =
          cohomologyMap gf (m + 4) (T.univ m hm).φ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      rw [map_sub, hpull1, hpull2] at hpull
      apply mem_indetPsi_of_counit hS
      rw [map_sub]
      have hdiff := Submodule.sub_mem _ hsubX hpull
      simpa only [sub_sub_sub_cancel_right] using hdiff
    · have h0 : ¬ (1 ≤ m ∧ InDomainPsi S m u) := fun h => hm h.1
      have h0' : ¬ (1 ≤ m ∧ InDomainPsi S m (cohomologyMap f m u)) := fun h => hm h.1
      simp only [psiVal, dif_neg h0, dif_neg h0', map_zero, sub_self, Submodule.zero_mem]
  refine ⟨{
    val := fun m u => psiVal T m u
    additive_mod := by
      intro X _ m u v hu hv
      by_cases hm : 1 ≤ m
      · have huv : InDomainPsi S m (u + v) := fun i => by
          rw [map_add, hu i, hv i, add_zero]
        obtain ⟨g₁, hg₁⟩ := T.lift_exists m hm u hu
        obtain ⟨g₂, hg₂⟩ := T.lift_exists m hm v hv
        obtain ⟨g₃, hg₃, hadd⟩ := T.add_exists m hm g₁ g₂
        have hg₃' : cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
            cohomologyMap (geomRealCounit X) m (u + v) := by
          rw [hg₃, hg₁, hg₂, map_add]
        have h1 := counit_psiVal_sub_lift T m hm u hu g₁ hg₁
        have h2 := counit_psiVal_sub_lift T m hm v hv g₂ hg₂
        have h3 := counit_psiVal_sub_lift T m hm (u + v) huv g₃ hg₃'
        apply mem_indetPsi_of_counit hS
        rw [map_sub, map_add]
        have hcomb := Submodule.sub_mem _ (Submodule.add_mem _ h3 hadd) (Submodule.add_mem _ h1 h2)
        have heq :
            (cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m (u + v)) -
              cohomologyMap g₃ (m + 4) (T.univ m hm).φ +
            (cohomologyMap g₃ (m + 4) (T.univ m hm).φ -
              (cohomologyMap g₁ (m + 4) (T.univ m hm).φ +
                cohomologyMap g₂ (m + 4) (T.univ m hm).φ))) -
            ((cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m u) -
              cohomologyMap g₁ (m + 4) (T.univ m hm).φ) +
            (cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m v) -
              cohomologyMap g₂ (m + 4) (T.univ m hm).φ)) =
            cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m (u + v)) -
              (cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m u) +
                cohomologyMap (geomRealCounit X) (m + 4) (psiVal T m v)) := by abel
        rwa [heq] at hcomb
      · have h1 : ¬ (1 ≤ m ∧ InDomainPsi S m u) := fun h => hm h.1
        have h2 : ¬ (1 ≤ m ∧ InDomainPsi S m v) := fun h => hm h.1
        have h3 : ¬ (1 ≤ m ∧ InDomainPsi S m (u + v)) := fun h => hm h.1
        simp only [psiVal, dif_neg h1, dif_neg h2, dif_neg h3, add_zero, sub_self, Submodule.zero_mem]
    natural := fun f m u hu => hnat f m u hu
    stable := by
      intro X _ m hm u hu
      obtain ⟨g, hg⟩ := T.lift_exists m hm u hu
      obtain ⟨s, hs_base, hs_phi⟩ := T.susp_map m hm
      let g' := s.comp (suspMap g)
      have hdom_susp : InDomainPsi S (m + 1) (σ.susp m hm u) := fun i => by
        rw [← hσ.props.susp_sq (psiDeg i) m hm u, hu i, map_zero, map_zero]
      have hbase_g' : cohomologyMap ((homotopyFiberProj _ _).comp g') (m + 1) (ι.ι (m + 1)) =
          cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u) := by
        have h1 : (homotopyFiberProj _ _).comp g' =
            ((homotopyFiberProj _ _).comp s).comp (suspMap g) := by ext _; rfl
        rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hs_base,
          ← hσ.natural g m hm, ← LinearMap.comp_apply, ← cohomologyMap_comp, hg,
          hσ.natural (geomRealCounit X) m hm]
      have hc1 := hcompat (m + 1) (by omega) g'
      rw [hbase_g'] at hc1
      have hc2 := hnat (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u) hdom_susp
      have hc3 := cohomologyMap_mem_indetPsi hS (suspMap g) hs_phi
      rw [map_sub, ← LinearMap.comp_apply, ← cohomologyMap_comp, cohomologyMap_cast,
        ← hσ.natural g (m + 4) (by omega)] at hc3
      have hsub_u := counit_psiVal_sub_lift T m hm u hu g hg
      have hsub_susp := susp_mem_indetPsi hσ.props hm hsub_u
      rw [map_sub, map_sub, hσ.natural (geomRealCounit X) (m + 4) (by omega),
        ← cohomologyMap_cast (suspMap (geomRealCounit X))] at hsub_susp
      have hcomb := Submodule.sub_mem _ (Submodule.add_mem _ hc3 hc1)
        (Submodule.add_mem _ hsub_susp hc2)
      have heq :
          ((cohomologyMap g' ((m + 1) + 4) (T.univ (m + 1) (by omega)).φ -
            cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
              (σ.susp (m + 4) (by omega) (cohomologyMap g (m + 4) (T.univ m hm).φ))) +
          (psiVal T (m + 1) (cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u)) -
            cohomologyMap g' ((m + 1) + 4) (T.univ (m + 1) (by omega)).φ)) -
          (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + 4)
              (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
                (σ.susp (m + 4) (by omega) (psiVal T m u))) -
            cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
              (σ.susp (m + 4) (by omega) (cohomologyMap g (m + 4) (T.univ m hm).φ)) +
          (psiVal T (m + 1) (cohomologyMap (suspMap (geomRealCounit X)) (m + 1) (σ.susp m hm u)) -
            cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + 4)
              (psiVal T (m + 1) (σ.susp m hm u)))) =
          cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + 4)
            (psiVal T (m + 1) (σ.susp m hm u) -
              cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
                (σ.susp (m + 4) (by omega) (psiVal T m u))) := by
        rw [map_sub]; abel
      rw [heq] at hcomb
      have hinj : Function.Injective
          (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + 4)) := by
        have hdeg : (m + 1) + 4 = (m + 4) + 1 := by omega
        rw [hdeg]
        exact (suspMap_counit_bijective hσ X (m + 4) (by omega)).1
      have hsurj : ∀ i : Fin 3,
          Function.Surjective (cohomologyMap (suspMap (geomRealCounit X)) ((m + 1) + psiDeg i - 1)) := by
        intro i
        have hpos := psiDeg_pos i
        have hdeg : (m + 1) + psiDeg i - 1 = (m + psiDeg i - 1) + 1 := by omega
        rw [hdeg]
        exact (suspMap_counit_bijective hσ X (m + psiDeg i - 1) (by omega)).2
      exact mem_indetPsi_of_bijective hS (suspMap (geomRealCounit X)) (m + 1) hinj hsurj hcomb
    univ := T.univ
    compat := hcompat
  }⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Build.Basic
