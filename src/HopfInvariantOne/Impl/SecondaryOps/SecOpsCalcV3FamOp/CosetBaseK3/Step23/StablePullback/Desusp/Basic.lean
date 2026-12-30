import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom

/-!
# Pullback and 16-fold desuspension for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK_DESUSP`

Proves `Step23StablePullbackDesusp`: given any CW-approximation lift
`g : |Sing(Σ^{16} ℂP^∞)| → E''` representing `Σ^{16}(y^4)`, pulls back the universal degree-40
relation on `E''` along `g`, identifies the three secondary-operation terms via `compat`,
naturality, and vanishing indeterminacy on `ℂP^∞`, and 16-fold desuspends to `H^{24}(ℂP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.Basic

open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom

noncomputable section

private lemma pullback_univ_coset {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    (op : CosetSecondaryOp S α σ d.z d.N d.hN d.J)
    (U : TwoStageUniversalData S α σ ι d (m + 16) (by omega))
    (hcompat : ∀ {Y : Type} [TopologicalSpace Y]
      (f : C(Y, HomotopyFiber U.kMap (U.kMap (emBasepoint (m + 16))))),
      op.val (m + 16) (cohomologyMap ((homotopyFiberProj _ _).comp f) (m + 16) (ι.ι (m + 16))) -
        cohomologyMap f ((m + 16) + (d.N - 1)) U.φ ∈
        indeterminacy S α d.z d.N d.hN (m + 16))
    {X : Type} [TopologicalSpace X] (hm : 1 ≤ m) (u₀ : SingCohomology X m)
    (hu₀ : InDomain S d.J m u₀) (hbot : indeterminacy S α d.z d.N d.hN (X := X) m = ⊥)
    (f : C(GeomReal (singSimpSet (iterSusp 16 X)),
      HomotopyFiber U.kMap (U.kMap (emBasepoint (m + 16)))))
    (hf : cohomologyMap ((homotopyFiberProj _ _).comp f) (m + 16) (ι.ι (m + 16)) =
      cohomologyMap (geomRealCounit (iterSusp 16 X)) (m + 16) (iterSuspEquiv S σ 16 m hm u₀)) :
    cohomologyMap f ((m + 16) + (d.N - 1)) U.φ =
      cohomologyMap (geomRealCounit (iterSusp 16 X)) ((m + 16) + (d.N - 1))
        (cohomologyCast (by omega : (m + (d.N - 1)) + 16 = (m + 16) + (d.N - 1))
          (iterSuspEquiv S σ 16 (m + (d.N - 1)) (by omega) (op.val m u₀))) := by
  have hbot16 : indeterminacy S α d.z d.N d.hN (X := iterSusp 16 X) (m + 16) = ⊥ :=
    indet_iterSusp_eq_bot hα hσ hm hbot 16
  have hbotG : indeterminacy S α d.z d.N d.hN (X := GeomReal (singSimpSet (iterSusp 16 X)))
      (m + 16) = ⊥ :=
    indet_counit_eq_bot hα hbot16
  have hc := hcompat f
  rw [hf, hbotG] at hc
  have h1 : cohomologyMap f ((m + 16) + (d.N - 1)) U.φ =
      op.val (m + 16) (cohomologyMap (geomRealCounit (iterSusp 16 X)) (m + 16)
        (iterSuspEquiv S σ 16 m hm u₀)) :=
    (sub_eq_zero.mp hc).symm
  have hnat := op.natural (geomRealCounit (iterSusp 16 X)) (m + 16)
    (iterSuspEquiv S σ 16 m hm u₀) (inDomain_iterSusp hσ hm hu₀ 16)
  rw [hbotG] at hnat
  have h2 := sub_eq_zero.mp hnat
  rw [h1, h2, op_iterSusp_eq hα hσ op hm hu₀ hbot 16]

theorem step23StablePullbackDesusp : Step23StablePullbackDesusp := by
  intro S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP k'' maps alg c hc ψ_univ g hg hrel
  have h2N : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have h3N : d₃.N = 9 := by rw [d₃.hNk]; norm_num
  let X16 := iterSusp 16 CP.space
  let pX := geomRealCounit X16
  -- Domain and vanishing indeterminacy on CP.space for (d₂, y^4), (d₂, y^8), (d₃, y^8)
  have hdom2_4 := cp_inDomain_and_indet_bot hα hCP 2 d₂ 1
  have hdom2_8 := cp_inDomain_and_indet_bot hα hCP 2 d₂ 2
  have hdom3_8 := cp_inDomain_and_indet_bot hα hCP 3 d₃ 1
  -- Base pullbacks along f₁ ∘ g, f₂ ∘ g, f₃ ∘ g
  have hbase1 : cohomologyMap ((homotopyFiberProj _ _).comp (maps.f₁.comp g)) 24 (ι.ι 24) =
      cohomologyMap pX 24 (iterSuspEquiv S σ 16 8 (by omega) (cupPowEven CP.y 4)) := by
    have hassoc : (homotopyFiberProj _ _).comp (maps.f₁.comp g) =
        ((homotopyFiberProj _ _).comp maps.f₁).comp g := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, maps.hf₁_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hg]
  have hbase_sq8 : cohomologyMap ((homotopyFiberProj k''.kMap _).comp g) 32 (S.sq 8 24 (ι.ι 24)) =
      cohomologyMap pX 32 (iterSuspEquiv S σ 16 16 (by omega) (cupPowEven CP.y 8)) := by
    change cohomologyMap ((homotopyFiberProj k''.kMap _).comp g) (24 + 8) (S.sq 8 24 (ι.ι 24)) =
      cohomologyMap pX (24 + 8) (iterSuspEquiv S σ 16 16 (by omega) (cupPowEven CP.y 8))
    rw [← hS.natural, hg, hS.natural, ← iterSuspEquiv_sq hσ.props 16 8 8 (by omega),
      sq8_y4 hCP]
    rfl
  have hbase2 : cohomologyMap ((homotopyFiberProj _ _).comp (maps.f₂.comp g)) 32 (ι.ι 32) =
      cohomologyMap pX 32 (iterSuspEquiv S σ 16 16 (by omega) (cupPowEven CP.y 8)) := by
    have hassoc : (homotopyFiberProj _ _).comp (maps.f₂.comp g) =
        ((homotopyFiberProj _ _).comp maps.f₂).comp g := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, maps.hf₂_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hbase_sq8]
  have hbase3 : cohomologyMap ((homotopyFiberProj _ _).comp (maps.f₃.comp g)) 32 (ι.ι 32) =
      cohomologyMap pX 32 (iterSuspEquiv S σ 16 16 (by omega) (cupPowEven CP.y 8)) := by
    have hassoc : (homotopyFiberProj _ _).comp (maps.f₃.comp g) =
        ((homotopyFiberProj _ _).comp maps.f₃).comp g := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, maps.hf₃_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hbase_sq8]
  -- Pullback identifications for φ_{u₂,24}, φ_{u₂,32}, φ_{u₃,32}
  have hphi1 := pullback_univ_coset (m := 8) hα hσ.props u₂.op (u₂.univ 24 (by omega))
    (fun f => u₂.compat 24 (by omega) f) (by omega) (cupPowEven CP.y 4)
    (by simpa using hdom2_4.1) (by simpa using hdom2_4.2) (maps.f₁.comp g) hbase1
  have hphi2 := pullback_univ_coset (m := 16) hα hσ.props u₂.op (u₂.univ 32 (by omega))
    (fun f => u₂.compat 32 (by omega) f) (by omega) (cupPowEven CP.y 8)
    (by simpa using hdom2_8.1) (by simpa using hdom2_8.2) (maps.f₂.comp g) hbase2
  have hphi3 := pullback_univ_coset (m := 16) hα hσ.props u₃.op (u₃.univ 32 (by omega))
    (fun f => u₃.compat 32 (by omega) f) (by omega) (cupPowEven CP.y 8)
    (by simpa using hdom3_8.1) (by simpa using hdom3_8.2) (maps.f₃.comp g) hbase3
  -- Define desuspended auxiliary classes ψ j on CP.space
  let ψ : (j : Fin alg.M) → SingCohomology CP.space (8 + (alg.N j - 1)) := fun j =>
    (iterSuspEquiv S σ 16 (8 + (alg.N j - 1)) (by omega)).symm
      (cohomologyCast (by omega : 24 + (alg.N j - 1) = (8 + (alg.N j - 1)) + 16)
        ((counitEquiv X16 (24 + (alg.N j - 1))).symm
          (cohomologyMap g (24 + (alg.N j - 1)) (ψ_univ j))))
  have hψ : ∀ j : Fin alg.M,
      cohomologyMap g (24 + (alg.N j - 1)) (ψ_univ j) =
        cohomologyMap pX (24 + (alg.N j - 1))
          (cohomologyCast (by omega : (8 + (alg.N j - 1)) + 16 = 24 + (alg.N j - 1))
            (iterSuspEquiv S σ 16 (8 + (alg.N j - 1)) (by omega) (ψ j))) := by
    intro j
    dsimp [ψ]
    rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]
    change _ = counitEquiv X16 (24 + (alg.N j - 1)) _
    rw [show cohomologyCast (rfl : 24 + (alg.N j - 1) = 24 + (alg.N j - 1))
        ((counitEquiv X16 (24 + (alg.N j - 1))).symm (cohomologyMap g _ (ψ_univ j))) =
        (counitEquiv X16 (24 + (alg.N j - 1))).symm (cohomologyMap g _ (ψ_univ j)) by rfl]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  -- Pull back hrel along g and cancel counit^* ∘ iterSuspEquiv 16
  refine ⟨ψ, ?_⟩
  apply (iterSuspEquiv S σ 16 24 (by omega)).injective
  apply (counit_cohomology_bijective X16 40).1
  have hgrel := congrArg (cohomologyMap g 40) hrel
  simp only [map_add, map_sum, cohomologyMap_cast, ← hα.act_natural] at hgrel
  -- Rewrite LHS of hgrel
  have hlhs :
      cohomologyCast (by omega : 32 + (d₃.N - 1) = 40)
        (cohomologyMap g (32 + (d₃.N - 1))
          (cohomologyMap maps.f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ)) =
      cohomologyMap pX 40
        (iterSuspEquiv S σ 16 24 (by omega)
          (cohomologyCast (by have h3 : d₃.N - 1 = 8 := (by rw [d₃.hNk]; simp); omega)
            (u₃.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))))) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hphi3, cohomologyMap_cast,
      cohomologyCast_comp, ← cohomologyMap_cast, iterSuspEquiv_cast σ 16 _ (by omega)]
    rfl
  -- Rewrite term 1 of RHS of hgrel
  have hrhs1 :
      cohomologyCast (by omega : 28 + 12 = 40)
        (α.act 12 ⟨alg.a02, alg.ha02⟩ 28
          (cohomologyCast (by omega : 24 + (d₂.N - 1) = 28)
            (cohomologyMap g (24 + (d₂.N - 1))
              (cohomologyMap maps.f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ)))) =
      cohomologyMap pX 40
        (iterSuspEquiv S σ 16 24 (by omega)
          (cohomologyCast (by omega : 12 + 12 = 24)
            (α.act 12 ⟨alg.a02, alg.ha02⟩ 12
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2))))))) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hphi1, cohomologyMap_cast,
      cohomologyCast_comp, ← cohomologyMap_cast, hα.act_natural, ← cohomologyMap_cast,
      iterSuspEquiv_cast σ 16 (by omega : 12 + 12 = 24) (by omega),
      iterSuspEquiv_act hα hσ.props 16 12 ⟨alg.a02, alg.ha02⟩ 12 (by omega),
      iterSuspEquiv_cast σ 16 (by omega : 2 * 2 ^ 2 + (d₂.N - 1) = 12) (by omega)]
    rfl
  -- Rewrite term 2 of RHS of hgrel
  have hrhs2 :
      cohomologyCast (by omega : 36 + 4 = 40)
        (α.act 4 ⟨alg.a02', alg.ha02'⟩ 36
          (cohomologyCast (by omega : 32 + (d₂.N - 1) = 36)
            (cohomologyMap g (32 + (d₂.N - 1))
              (cohomologyMap maps.f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ)))) =
      cohomologyMap pX 40
        (iterSuspEquiv S σ 16 24 (by omega)
          (cohomologyCast (by omega : 20 + 4 = 24)
            (α.act 4 ⟨alg.a02', alg.ha02'⟩ 20
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))))))) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hphi2, cohomologyMap_cast,
      cohomologyCast_comp, ← cohomologyMap_cast, hα.act_natural, ← cohomologyMap_cast,
      iterSuspEquiv_cast σ 16 (by omega : 20 + 4 = 24) (by omega),
      iterSuspEquiv_act hα hσ.props 16 4 ⟨alg.a02', alg.ha02'⟩ 20 (by omega),
      iterSuspEquiv_cast σ 16 (by omega : 2 * 2 ^ 3 + (d₂.N - 1) = 20) (by omega)]
    rfl
  -- Rewrite term 3 (sum over j) of RHS of hgrel
  have hrhs3 :
      (∑ j : Fin alg.M,
        cohomologyCast
          (by have := alg.hN_range j; omega : (24 + (alg.N j - 1)) + (17 - alg.N j) = 40)
          (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (24 + (alg.N j - 1))
            (cohomologyMap g (24 + (alg.N j - 1)) (ψ_univ j)))) =
      cohomologyMap pX 40
        (iterSuspEquiv S σ 16 24 (by omega)
          (∑ j : Fin alg.M,
            cohomologyCast
              (by have := alg.hN_range j; omega : (8 + (alg.N j - 1)) + (17 - alg.N j) = 24)
              (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (8 + (alg.N j - 1)) (ψ j)))) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hNj := alg.hN_range j
    rw [hψ j, hα.act_natural, ← cohomologyMap_cast,
      iterSuspEquiv_cast σ 16
        (by omega : (8 + (alg.N j - 1)) + (17 - alg.N j) = 24) (by omega),
      act_cohomologyCast α (17 - alg.N j) ⟨alg.b j, alg.hb j⟩
        (by omega : (8 + (alg.N j - 1)) + 16 = 24 + (alg.N j - 1)),
      cohomologyCast_comp,
      ← iterSuspEquiv_act hα hσ.props 16 (17 - alg.N j) ⟨alg.b j, alg.hb j⟩
        (8 + (alg.N j - 1)) (by omega),
      cohomologyCast_comp]
  -- Rewrite term 4 (primary term c · y^4) of RHS of hgrel
  have hrhs4 :
      cohomologyCast (by omega : 24 + 16 = 40)
        (α.act 16 ⟨c, hc⟩ 24
          (cohomologyMap g 24
            (cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 24 (ι.ι 24)))) =
      cohomologyMap pX 40
        (iterSuspEquiv S σ 16 24 (by omega)
          (cohomologyCast (by omega : 8 + 16 = 24) (α.act 16 ⟨c, hc⟩ 8 (cupPowEven CP.y 4)))) := by
    have hcomp :
        cohomologyMap g 24
          (cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 24 (ι.ι 24)) =
        cohomologyMap ((homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))).comp g) 24
          (ι.ι 24) := by
      rw [cohomologyMap_comp]; rfl
    rw [hcomp, hg, hα.act_natural, ← cohomologyMap_cast,
      iterSuspEquiv_cast σ 16 (by omega : 8 + 16 = 24) (by omega),
      iterSuspEquiv_act hα hσ.props 16 16 ⟨c, hc⟩ 8 (by omega)]
    rfl
  rw [hlhs, hrhs1, hrhs2, hrhs3, hrhs4] at hgrel
  simpa only [map_add] using hgrel

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.Basic
