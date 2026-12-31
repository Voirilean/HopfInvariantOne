import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Indeterminacy, Naturality, and Suspension Descent for `UniversalCosetSysLin`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

lemma mem_linIndet_of_terms {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (d : SyzygyData S α k) {X : Type} [TopologicalSpace X] (m : ℕ)
    (x : ∀ p : PairIdx k, SingCohomology X (m + (pairDeg p - 1)))
    (hx : ∀ p : PairIdx k, x p ∈ indeterminacy S α (d.Z p) (pairDeg p) (d.hN p) m) :
    (∑ p : PairIdx k,
      cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
        ((α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))) (x p))) ∈
      linIndet S α d m := by
  refine Submodule.sum_mem _ fun p _ => ?_
  unfold linIndet totalIndeterminacy
  exact le_iSup
    (fun q : PairIdx k => Submodule.map
      ((cohomologyCast (by have h1 := d.hN1 q; have h2 := d.hQ q; omega)).toLinearMap ∘ₗ
        (α.act (2 ^ (k + 1) + 1 - pairDeg q) ⟨d.a q, d.ha q⟩ (m + (pairDeg q - 1))))
      (indeterminacy S α (d.Z q) (pairDeg q) (d.hN q) m)) p
    ⟨x p, hx p, rfl⟩

lemma mem_linIndet_of_counit {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {k : ℕ} (d : SyzygyData S α k)
    {X : Type} [TopologicalSpace X] (m : ℕ)
    {y : SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1))}
    (hy : cohomologyMap (geomRealCounit X) (m + ((2 ^ (k + 1) + 1) - 1)) y ∈
      linIndet S α d (X := GeomReal (singSimpSet X)) m) :
    y ∈ linIndet S α d m := by
  let L := cohomologyMap (geomRealCounit X) (m + ((2 ^ (k + 1) + 1) - 1))
  have hle : linIndet S α d (X := GeomReal (singSimpSet X)) m ≤
      Submodule.map L (linIndet S α d m) := by
    unfold linIndet totalIndeterminacy
    refine iSup_le fun p => ?_
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, w, rfl⟩
    obtain ⟨w₀, rfl⟩ := (counit_cohomology_bijective X (m + 2 ^ r - 1)).2 w
    refine ⟨cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
        (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
          (coefActLow S α (d.Z p) (pairDeg p) (d.hN p) m r hr w₀)),
      le_iSup
        (fun q : PairIdx k => Submodule.map
          ((cohomologyCast (by have h1 := d.hN1 q; have h2 := d.hQ q; omega)).toLinearMap ∘ₗ
            (α.act (2 ^ (k + 1) + 1 - pairDeg q) ⟨d.a q, d.ha q⟩ (m + (pairDeg q - 1))))
          (indeterminacy S α (d.Z q) (pairDeg q) (d.hN q) m)) p
        ⟨_, Submodule.subset_span ⟨r, hr, w₀, rfl⟩, rfl⟩, ?_⟩
    dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coefActLow]
    rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_cast, ← hα.act_natural]
  obtain ⟨y₀, hy₀, hLy⟩ := hle hy
  have heq : y₀ = y := (counit_cohomology_bijective X _).1 hLy
  rwa [← heq]

lemma cosetLinSum_natural {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ) (u : SingCohomology Y m)
    (hu : ∀ p : PairIdx k, InDomain S p.1.2.val m u) :
    cosetLinSum S α σ ι U d hrel m (cohomologyMap f m u) -
      cohomologyMap f (m + ((2 ^ (k + 1) + 1) - 1)) (cosetLinSum S α σ ι U d hrel m u) ∈
      linIndet S α d m := by
  have heq :
      cosetLinSum S α σ ι U d hrel m (cohomologyMap f m u) -
        cohomologyMap f (m + ((2 ^ (k + 1) + 1) - 1)) (cosetLinSum S α σ ι U d hrel m u) =
      ∑ p : PairIdx k,
        cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
          (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
            ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val m
              (cohomologyMap f m u) -
            cohomologyMap f (m + (pairDeg p - 1))
              ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val m u))) := by
    unfold cosetLinSum cosetLinTerm
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cohomologyMap_cast, ← hα.act_natural, ← map_sub, ← map_sub]
  rw [heq]
  exact mem_linIndet_of_terms d m _ fun p =>
    (U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.natural
      f m u (hu p)

lemma cosetLinSum_stable {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m) (u : SingCohomology X m)
    (hu : ∀ p : PairIdx k, InDomain S p.1.2.val m u) :
    cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
      (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (by omega) (cosetLinSum S α σ ι U d hrel m u)) -
      cosetLinSum S α σ ι U d hrel (m + 1) (σ.susp m hm u) ∈
      linIndet S α d (m + 1) := by
  have heq :
      cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
        (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (by omega) (cosetLinSum S α σ ι U d hrel m u)) -
        cosetLinSum S α σ ι U d hrel (m + 1) (σ.susp m hm u) =
      ∑ p : PairIdx k,
        cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
          (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ ((m + 1) + (pairDeg p - 1))
            (cohomologyCast (by omega : (m + (pairDeg p - 1)) + 1 = (m + 1) + (pairDeg p - 1))
              (σ.susp (m + (pairDeg p - 1)) (by omega)
                ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val m u)) -
            (U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val (m + 1)
              (σ.susp m hm u))) := by
    unfold cosetLinSum cosetLinTerm
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sub, map_sub]
    congr 1
    rw [susp_cohomologyCast σ (by have h1 := d.hN1 p; have h2 := d.hQ p; omega) (by omega),
      cohomologyCast_comp, act_cohomologyCast α (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩
        (by omega : (m + (pairDeg p - 1)) + 1 = (m + 1) + (pairDeg p - 1)),
      cohomologyCast_comp]
    have hs := susp_act hα hσ (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩
      (m + (pairDeg p - 1)) (by omega)
      ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val m u)
    have hs' := congrArg (cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega :
      ((m + (pairDeg p - 1)) + 1) + (2 ^ (k + 1) + 1 - pairDeg p) =
        (m + 1) + ((2 ^ (k + 1) + 1) - 1))) hs
    rw [cohomologyCast_comp] at hs'
    exact hs'
  rw [heq]
  exact mem_linIndet_of_terms d (m + 1) _ fun p =>
    (U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.stable
      m hm u (hu p)

lemma mem_linIndet_of_susp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {k : ℕ} (d : SyzygyData S α k) {X : Type} [TopologicalSpace X]
    (m : ℕ) (hm : 1 ≤ m) {y : SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1))}
    (hy : cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
      (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (by omega) y) ∈ linIndet S α d (m + 1)) :
    y ∈ linIndet S α d m := by
  let L : SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1)) ≃ₗ[ZMod 2]
      SingCohomology (Suspension X) ((m + 1) + ((2 ^ (k + 1) + 1) - 1)) :=
    (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (by omega)).trans
      (cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1)))
  have hle : linIndet S α d (X := Suspension X) (m + 1) ≤
      Submodule.map L.toLinearMap (linIndet S α d m) := by
    unfold linIndet totalIndeterminacy
    refine iSup_le fun p => ?_
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, w, rfl⟩
    have hr1 : 1 ≤ m + 2 ^ r - 1 := by have := Nat.two_pow_pos r; omega
    have hdeg : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1 := by
      have := Nat.two_pow_pos r; omega
    let v : SingCohomology X (m + 2 ^ r - 1) :=
      (σ.susp (m + 2 ^ r - 1) hr1).symm (cohomologyCast hdeg.symm w)
    have hw : w = cohomologyCast hdeg (σ.susp (m + 2 ^ r - 1) hr1 v) := by
      dsimp [v]; rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]; rfl
    refine ⟨cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
        (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
          (coefActLow S α (d.Z p) (pairDeg p) (d.hN p) m r hr v)),
      le_iSup
        (fun q : PairIdx k => Submodule.map
          ((cohomologyCast (by have h1 := d.hN1 q; have h2 := d.hQ q; omega)).toLinearMap ∘ₗ
            (α.act (2 ^ (k + 1) + 1 - pairDeg q) ⟨d.a q, d.ha q⟩ (m + (pairDeg q - 1))))
          (indeterminacy S α (d.Z q) (pairDeg q) (d.hN q) m)) p
        ⟨_, Submodule.subset_span ⟨r, hr, v, rfl⟩, rfl⟩, ?_⟩
    dsimp only [L, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.comp_apply]
    rw [hw]
    have h1 := susp_cohomologyCast σ (by have h1 := d.hN1 p; have h2 := d.hQ p; omega :
      (m + (pairDeg p - 1)) + (2 ^ (k + 1) + 1 - pairDeg p) = m + ((2 ^ (k + 1) + 1) - 1)) (by omega)
      (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
        (coefActLow S α (d.Z p) (pairDeg p) (d.hN p) m r hr v))
    rw [h1, cohomologyCast_comp]
    have h2 := susp_act hα hσ (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩
      (m + (pairDeg p - 1)) (by omega) (coefActLow S α (d.Z p) (pairDeg p) (d.hN p) m r hr v)
    have h2' := congrArg (cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega :
      ((m + (pairDeg p - 1)) + 1) + (2 ^ (k + 1) + 1 - pairDeg p) =
        (m + 1) + ((2 ^ (k + 1) + 1) - 1))) h2
    rw [cohomologyCast_comp] at h2'
    rw [h2']
    have h3 :
        cohomologyCast (by omega : (m + (pairDeg p - 1)) + 1 = (m + 1) + (pairDeg p - 1))
          (σ.susp (m + (pairDeg p - 1)) (by omega) (coefActLow S α (d.Z p) (pairDeg p) (d.hN p) m r hr v)) =
        coefActLow S α (d.Z p) (pairDeg p) (d.hN p) (m + 1) r hr
          (cohomologyCast hdeg (σ.susp (m + 2 ^ r - 1) hr1 v)) := by
      have hr' : 2 ^ r ≤ pairDeg p := hr
      unfold coefActLow
      rw [susp_cohomologyCast σ (by have := Nat.two_pow_pos r; omega) (by omega),
        cohomologyCast_comp, act_cohomologyCast α (pairDeg p - 2 ^ r) ⟨d.Z p r, (d.hN p r).2⟩ hdeg,
        cohomologyCast_comp]
      have hs := susp_act hα hσ (pairDeg p - 2 ^ r) ⟨d.Z p r, (d.hN p r).2⟩ (m + 2 ^ r - 1) hr1 v
      have hs' := congrArg (cohomologyCast (by have := Nat.two_pow_pos r; omega :
        ((m + 2 ^ r - 1) + 1) + (pairDeg p - 2 ^ r) = (m + 1) + (pairDeg p - 1))) hs
      rw [cohomologyCast_comp] at hs'
      exact hs'
    rw [← h3, act_cohomologyCast α (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩
      (by omega : (m + (pairDeg p - 1)) + 1 = (m + 1) + (pairDeg p - 1)), cohomologyCast_comp]
  obtain ⟨y₀, hy₀, hLy⟩ := hle hy
  have heq : y₀ = y := L.injective hLy
  rwa [← heq]

lemma sysLin_step_down {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1)))
    (m : ℕ) (hm : 1 ≤ m)
    (hnext : ∀ {Y : Type} [TopologicalSpace Y] (v : SingCohomology Y (m + 1)),
      (∀ p : PairIdx k, InDomain S p.1.2.val (m + 1) v) →
      cohomologyCast (by rfl : (m + 1) + 2 ^ (k + 1) = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
          (α.act (2 ^ (k + 1)) ⟨c, hc⟩ (m + 1) v) -
        cosetLinSum S α σ ι U d hrel (m + 1) v ∈ linIndet S α d (m + 1)) :
    ∀ {X : Type} [TopologicalSpace X] (u : SingCohomology X m),
      (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
      cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
          (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
        cosetLinSum S α σ ι U d hrel m u ∈ linIndet S α d m := by
  intro X _ u hu
  have hdom_susp : ∀ p : PairIdx k, InDomain S p.1.2.val (m + 1) (σ.susp m hm u) := fun p r hr => by
    rw [← hσ.susp_sq (2 ^ r) m hm u, hu p r hr, map_zero, map_zero]
  have h1 := hnext (σ.susp m hm u) hdom_susp
  have h2 := cosetLinSum_stable hα hσ U d hrel m hm u hu
  refine mem_linIndet_of_susp hα hσ d m hm ?_
  have hact_susp :
      cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
        (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (le_trans hm (Nat.le_add_right _ _))
          (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u))) =
      cohomologyCast (by rfl : (m + 1) + 2 ^ (k + 1) = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
        (α.act (2 ^ (k + 1)) ⟨c, hc⟩ (m + 1) (σ.susp m hm u)) := by
    rw [susp_cohomologyCast σ (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
      (le_trans hm (Nat.le_add_right _ _)), cohomologyCast_comp]
    exact susp_act hα hσ (2 ^ (k + 1)) ⟨c, hc⟩ m hm u
  have hdiff :
      cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
        (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (le_trans hm (Nat.le_add_right _ _))
          (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
              (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
            cosetLinSum S α σ ι U d hrel m u)) =
      (cohomologyCast (by rfl : (m + 1) + 2 ^ (k + 1) = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
          (α.act (2 ^ (k + 1)) ⟨c, hc⟩ (m + 1) (σ.susp m hm u)) -
        cosetLinSum S α σ ι U d hrel (m + 1) (σ.susp m hm u)) -
      (cohomologyCast (by omega : (m + ((2 ^ (k + 1) + 1) - 1)) + 1 = (m + 1) + ((2 ^ (k + 1) + 1) - 1))
        (σ.susp (m + ((2 ^ (k + 1) + 1) - 1)) (le_trans hm (Nat.le_add_right _ _)) (cosetLinSum S α σ ι U d hrel m u)) -
        cosetLinSum S α σ ι U d hrel (m + 1) (σ.susp m hm u)) := by
    rw [map_sub, map_sub, hact_susp]
    abel
  rw [hdiff]
  exact Submodule.sub_mem _ h1 h2

lemma sysLin_descend {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1))) :
    ∀ (t m : ℕ), 1 ≤ m →
      (∀ {Y : Type} [TopologicalSpace Y] (v : SingCohomology Y (m + t)),
        (∀ p : PairIdx k, InDomain S p.1.2.val (m + t) v) →
        cohomologyCast (by rfl : (m + t) + 2 ^ (k + 1) = (m + t) + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ (m + t) v) -
          cosetLinSum S α σ ι U d hrel (m + t) v ∈ linIndet S α d (m + t)) →
      ∀ {X : Type} [TopologicalSpace X] (u : SingCohomology X m),
        (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
        cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
          cosetLinSum S α σ ι U d hrel m u ∈ linIndet S α d m
  | 0, m, _, htop, _, _, u, hu => htop u hu
  | t + 1, m, hm, htop, _, _, u, hu => by
    refine sysLin_step_down hα hσ U d hrel c hc m hm (fun v hv => ?_) u hu
    have htop' : ∀ {Y : Type} [TopologicalSpace Y] (w : SingCohomology Y ((m + 1) + t)),
        (∀ p : PairIdx k, InDomain S p.1.2.val ((m + 1) + t) w) →
        cohomologyCast (by rfl : ((m + 1) + t) + 2 ^ (k + 1) = ((m + 1) + t) + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ ((m + 1) + t) w) -
          cosetLinSum S α σ ι U d hrel ((m + 1) + t) w ∈ linIndet S α d ((m + 1) + t) := by
      have heq : (m + 1) + t = m + (t + 1) := by omega
      rw [heq]; exact @htop
    exact sysLin_descend hα hσ U d hrel c hc t (m + 1) (by omega)
      (fun {Y} _ w hw => htop' w hw) v hv

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet
