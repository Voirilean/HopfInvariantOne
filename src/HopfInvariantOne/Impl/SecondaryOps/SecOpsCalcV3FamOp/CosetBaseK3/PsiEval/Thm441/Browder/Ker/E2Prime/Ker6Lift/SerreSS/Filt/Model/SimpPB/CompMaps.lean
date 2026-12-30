import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit

/-!
# Strict Comparison Maps from the Simplicial Path-Pullback to the Homotopy Fiber

Constructs the reversed contraction `pathRevContract` of `|pathEM 2|` via `geomRealSimpProd 1`
and the strict comparison maps:
- `simppbToHofib φ hφ0 : C(GeomReal (emPathPullbackSimp φ), HomotopyFiber (geomRealMap φ) (k x₀))`
- `emToLoop φ hφ0 : C(emSpace 2, LoopSpace (emSpace 3) (k x₀))`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.CompMaps

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

noncomputable section

/-- Continuous embedding `I → Δ¹` sending `0 ↦ (0, 1)` (vertex 1) and `1 ↦ (1, 0)` (vertex 0). -/
private def revSegMap : C(unitInterval, StdSimplex 1) where
  toFun t :=
    ⟨Fin.cases (motive := fun _ => NNReal) ⟨(t : ℝ), t.2.1⟩ (fun _ => ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2⟩), by
      change ∑ i : Fin 2, Fin.cases (motive := fun _ => NNReal) ⟨(t : ℝ), t.2.1⟩
        (fun _ => ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2⟩) i = 1
      rw [Fin.sum_univ_two]
      apply NNReal.coe_injective
      change (t : ℝ) + (1 - (t : ℝ)) = 1
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact Continuous.subtype_mk continuous_subtype_val _
    · exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

private lemma pathBasePt_eq_mk (q : ℕ) (w : StdSimplex q) :
    Quot.mk (GeomRealRel (pathEM 2)) ⟨⟨q, zeroEMCochain 2 q⟩, w⟩ = pathBasePt 2 := by
  let c0 : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
  have hzero : zeroEMCochain 2 q = (pathEM 2).map c0 (zeroEMCochain 2 0) :=
    Subtype.ext (funext fun _ => rfl)
  have ht0 : SimplexCategory.toTop.map c0 w = stdSimplex0Pt := by
    apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
    have hsum : ∑ j : Fin 1, ((SimplexCategory.toTop.map c0 w).1 j) = 1 :=
      (SimplexCategory.toTop.map c0 w).2
    rw [Fin.sum_univ_one] at hsum; exact hsum
  rw [hzero]
  exact (Quot.sound (GeomRealRel.glue (S := pathEM 2) c0 (zeroEMCochain 2 0) w)).trans
    (by rw [ht0]; rfl)

/-- Reversed contraction `I × |pathEM 2| → |pathEM 2|` from `pathBasePt 2` at `0` to `id` at `1`. -/
def pathRevContract : C(unitInterval × GeomReal (pathEM 2), GeomReal (pathEM 2)) where
  toFun p := geomRealMap (pathContractSimp 2) (geomRealSimpProd 1 (pathEM 2) (revSegMap p.1, p.2))
  continuous_toFun :=
    (geomRealMap (pathContractSimp 2)).continuous.comp
      ((geomRealSimpProd 1 (pathEM 2)).continuous.comp
        ((revSegMap.continuous.comp continuous_fst).prod_mk continuous_snd))

lemma pathRevContract_one (y : GeomReal (pathEM 2)) : pathRevContract (1, y) = y := by
  let z := geomRealSimpProd 1 (pathEM 2) (revSegMap 1, y)
  have hz1 : geomRealMap (simpProj1 (pathEM 2) stdSimpSet1) z = y :=
    geomRealSimpProd_proj1 1 (pathEM 2) (revSegMap 1) y
  have hz2 : stdSimpReal 1 (geomRealMap (simpProj2 (pathEM 2) stdSimpSet1) z) = revSegMap 1 :=
    geomRealSimpProd_proj2 1 (pathEM 2) (revSegMap 1) y
  obtain ⟨⟨⟨q, ⟨a, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  obtain ⟨r, ι, w, _, hw, hu⟩ := support_decomp u
  have hz' : z = Quot.mk (GeomRealRel (simpProd (pathEM 2) stdSimpSet1))
      ⟨⟨r, ((pathEM 2).map ι a, ι ≫ β)⟩, w⟩ := by
    rw [← hz, ← hu]
    exact (Quot.sound (GeomRealRel.glue (S := simpProd (pathEM 2) stdSimpSet1) ι (a, β) w)).symm
  rw [hz'] at hz1 hz2
  dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at hz2
  have hβ0 : ∀ i : Fin (r + 1), (ι ≫ β).toOrderHom i = (0 : Fin 2) := by
    intro i
    have hi : (ι ≫ β).toOrderHom i = (0 : Fin 2) ∨ (ι ≫ β).toOrderHom i = (1 : Fin 2) := by
      generalize (ι ≫ β).toOrderHom i = v
      fin_cases v <;> simp
    rcases hi with h0 | h1
    · exact h0
    · exfalso
      have hpos : (0 : NNReal) < (SimplexCategory.toTop.map (ι ≫ β) w).1 (1 : Fin 2) := by
        rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism.toTopMap_apply]
        exact lt_of_lt_of_le (hw i) (Finset.single_le_sum (fun _ _ => zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
      have hval : (SimplexCategory.toTop.map (ι ≫ β) w).1 (1 : Fin 2) = (revSegMap 1).1 (1 : Fin 2) :=
        congrArg (fun p : StdSimplex 1 => p.1 (1 : Fin 2)) hz2
      have hrev : (revSegMap 1).1 (1 : Fin 2) = 0 := by
        apply NNReal.coe_injective; change 1 - (1 : ℝ) = 0; ring
      rw [hval, hrev] at hpos
      exact lt_irrefl _ hpos
  have hcontract : (pathContractSimp 2).toFun r ((pathEM 2).map ι a, ι ≫ β) = (pathEM 2).map ι a := by
    apply Subtype.ext; funext α
    change (if ∀ j : Fin 3, (ι ≫ β).toOrderHom (α.toOrderHom j) = (0 : Fin 2)
      then ((pathEM 2).map ι a).1 α else 0) = ((pathEM 2).map ι a).1 α
    split_ifs with h
    · rfl
    · exact absurd (fun j => hβ0 (α.toOrderHom j)) h
  change geomRealMap (pathContractSimp 2) z = y
  rw [hz', ← hz1]
  simp only [geomRealMap, ContinuousMap.coe_mk, simpProj1]
  rw [hcontract]

lemma pathRevContract_zero (y : GeomReal (pathEM 2)) : pathRevContract (0, y) = pathBasePt 2 := by
  let z := geomRealSimpProd 1 (pathEM 2) (revSegMap 0, y)
  have hz2 : stdSimpReal 1 (geomRealMap (simpProj2 (pathEM 2) stdSimpSet1) z) = revSegMap 0 :=
    geomRealSimpProd_proj2 1 (pathEM 2) (revSegMap 0) y
  obtain ⟨⟨⟨q, ⟨a, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  obtain ⟨r, ι, w, _, hw, hu⟩ := support_decomp u
  have hz' : z = Quot.mk (GeomRealRel (simpProd (pathEM 2) stdSimpSet1))
      ⟨⟨r, ((pathEM 2).map ι a, ι ≫ β)⟩, w⟩ := by
    rw [← hz, ← hu]
    exact (Quot.sound (GeomRealRel.glue (S := simpProd (pathEM 2) stdSimpSet1) ι (a, β) w)).symm
  rw [hz'] at hz2
  dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at hz2
  have hβ1 : ∀ i : Fin (r + 1), (ι ≫ β).toOrderHom i = (1 : Fin 2) := by
    intro i
    have hi : (ι ≫ β).toOrderHom i = (0 : Fin 2) ∨ (ι ≫ β).toOrderHom i = (1 : Fin 2) := by
      generalize (ι ≫ β).toOrderHom i = v
      fin_cases v <;> simp
    rcases hi with h0 | h1
    · exfalso
      have hpos : (0 : NNReal) < (SimplexCategory.toTop.map (ι ≫ β) w).1 (0 : Fin 2) := by
        rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism.toTopMap_apply]
        exact lt_of_lt_of_le (hw i) (Finset.single_le_sum (fun _ _ => zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩))
      have hval : (SimplexCategory.toTop.map (ι ≫ β) w).1 (0 : Fin 2) = (revSegMap 0).1 (0 : Fin 2) :=
        congrArg (fun p : StdSimplex 1 => p.1 (0 : Fin 2)) hz2
      have hrev : (revSegMap 0).1 (0 : Fin 2) = 0 := rfl
      rw [hval, hrev] at hpos
      exact lt_irrefl _ hpos
    · exact h1
  have hcontract : (pathContractSimp 2).toFun r ((pathEM 2).map ι a, ι ≫ β) = zeroEMCochain 2 r := by
    apply Subtype.ext; funext α
    have hfalse : ¬ ∀ j : Fin 3, (ι ≫ β).toOrderHom (α.toOrderHom j) = (0 : Fin 2) := by
      intro h
      have h0 := h (0 : Fin 3)
      rw [hβ1] at h0
      exact (by decide : (1 : Fin 2) ≠ (0 : Fin 2)) h0
    change (if ∀ j : Fin 3, (ι ≫ β).toOrderHom (α.toOrderHom j) = (0 : Fin 2) then _ else 0) = 0
    rw [if_neg hfalse]
  change geomRealMap (pathContractSimp 2) z = pathBasePt 2
  rw [hz']
  simp only [geomRealMap, ContinuousMap.coe_mk]
  rw [hcontract]
  exact pathBasePt_eq_mk r w

lemma pathRevContract_basePt (t : unitInterval) : pathRevContract (t, pathBasePt 2) = pathBasePt 2 := by
  let z := geomRealSimpProd 1 (pathEM 2) (revSegMap t, pathBasePt 2)
  have hz1 : geomRealMap (simpProj1 (pathEM 2) stdSimpSet1) z = pathBasePt 2 :=
    geomRealSimpProd_proj1 1 (pathEM 2) (revSegMap t) (pathBasePt 2)
  obtain ⟨⟨⟨q, ⟨a, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  obtain ⟨r, ι, w, _, hw, hu⟩ := support_decomp u
  have hz' : z = Quot.mk (GeomRealRel (simpProd (pathEM 2) stdSimpSet1))
      ⟨⟨r, ((pathEM 2).map ι a, ι ≫ β)⟩, w⟩ := by
    rw [← hz, ← hu]
    exact (Quot.sound (GeomRealRel.glue (S := simpProd (pathEM 2) stdSimpSet1) ι (a, β) w)).symm
  rw [hz'] at hz1
  simp only [geomRealMap, ContinuousMap.coe_mk, simpProj1] at hz1
  have ha0 : (pathEM 2).map ι a = zeroEMCochain 2 r :=
    eq_of_mk_eq_interior hw (hz1.trans (pathBasePt_eq_mk r w).symm)
  have hcontract : (pathContractSimp 2).toFun r ((pathEM 2).map ι a, ι ≫ β) = zeroEMCochain 2 r := by
    rw [ha0]
    apply Subtype.ext; funext α
    change (if ∀ j : Fin 3, _ then (0 : ZMod 2) else 0) = 0
    simp
  change geomRealMap (pathContractSimp 2) z = pathBasePt 2
  rw [hz']
  simp only [geomRealMap, ContinuousMap.coe_mk]
  rw [hcontract]
  exact pathBasePt_eq_mk r w

lemma emBasepoint_eq_emBasePt (n : ℕ) : emBasepoint n = emBasePt n := rfl

lemma geomRealMap_pathProj_basePt :
    geomRealMap (pathProj 2) (pathBasePt 2) = emBasepoint 3 := by
  change Quot.mk (GeomRealRel (emSimpSet 3))
    ⟨⟨0, (pathProj 2).toFun 0 (zeroEMCochain 2 0)⟩, stdSimplex0Pt⟩ = emBasepoint 3
  have h0 : (pathProj 2).toFun 0 (zeroEMCochain 2 0) = zeroEMCocycle 3 0 := by
    apply Subtype.ext; funext γ; simp [pathProj, zeroEMCochain, zeroEMCocycle]
  rw [h0]; rfl

lemma geomRealMap_fiberIncl_basePt :
    geomRealMap (fiberIncl 2) (emBasepoint 2) = pathBasePt 2 := rfl

lemma geomRealMap_phi_basePt (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    geomRealMap φ (emBasepoint 2) = emBasepoint 3 := by
  change Quot.mk (GeomRealRel (emSimpSet 3))
    ⟨⟨0, φ.toFun 0 (zeroEMSimplex 2 0)⟩, stdSimplex0Pt⟩ = emBasepoint 3
  rw [hφ0 0]; rfl

/-- Strict comparison map `|emPathPullbackSimp φ| → HomotopyFiber (geomRealMap φ) (k x₀)`. -/
def simppbToHofib (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    C(GeomReal (emPathPullbackSimp φ),
      HomotopyFiber (geomRealMap φ) (geomRealMap φ (emBasepoint 2))) where
  toFun z :=
    ⟨(geomRealMap (emPathPullbackProj φ) z,
      ⟨fun t => geomRealMap (pathProj 2)
          (pathRevContract (t, geomRealMap (emPathPullbackToPath φ) z)),
       (geomRealMap (pathProj 2)).continuous.comp
         (pathRevContract.continuous.comp (continuous_id.prod_mk continuous_const))⟩),
     by
       change geomRealMap (pathProj 2)
           (pathRevContract (0, geomRealMap (emPathPullbackToPath φ) z)) =
         geomRealMap φ (emBasepoint 2)
       rw [pathRevContract_zero, geomRealMap_pathProj_basePt, geomRealMap_phi_basePt φ hφ0],
     by
       change geomRealMap (pathProj 2)
           (pathRevContract (1, geomRealMap (emPathPullbackToPath φ) z)) =
         geomRealMap φ (geomRealMap (emPathPullbackProj φ) z)
       rw [pathRevContract_one]
       refine Quot.inductionOn z fun ⟨⟨q, p⟩, w⟩ => ?_
       simp only [geomRealMap, ContinuousMap.coe_mk, emPathPullbackToPath, emPathPullbackProj]
       have hp : (pathProj 2).toFun q p.1.2 = φ.toFun q p.1.1 := p.2.symm
       rw [hp]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk (geomRealMap (emPathPullbackProj φ)).continuous ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry
      (fun z : GeomReal (emPathPullbackSimp φ) =>
        ⟨fun t => geomRealMap (pathProj 2)
            (pathRevContract (t, geomRealMap (emPathPullbackToPath φ) z)),
         (geomRealMap (pathProj 2)).continuous.comp
           (pathRevContract.continuous.comp (continuous_id.prod_mk continuous_const))⟩) ?_
    exact (geomRealMap (pathProj 2)).continuous.comp
      (pathRevContract.continuous.comp
        (continuous_snd.prod_mk ((geomRealMap (emPathPullbackToPath φ)).continuous.comp continuous_fst)))

/-- Strict comparison map `emSpace 2 → LoopSpace (emSpace 3) (k x₀)`. -/
def emToLoop (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    C(emSpace 2, LoopSpace (emSpace 3) (geomRealMap φ (emBasepoint 2))) where
  toFun x :=
    ⟨⟨fun t => geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (fiberIncl 2) x)),
      (geomRealMap (pathProj 2)).continuous.comp
        (pathRevContract.continuous.comp (continuous_id.prod_mk continuous_const))⟩,
     by
       change geomRealMap (pathProj 2) (pathRevContract (0, geomRealMap (fiberIncl 2) x)) = _
       rw [pathRevContract_zero, geomRealMap_pathProj_basePt, geomRealMap_phi_basePt φ hφ0],
     by
       change geomRealMap (pathProj 2) (pathRevContract (1, geomRealMap (fiberIncl 2) x)) = _
       rw [pathRevContract_one, geomRealMap_phi_basePt φ hφ0, emBasepoint_eq_emBasePt]
       exact (mem_range_fiberIncl_iff 2 (geomRealMap (fiberIncl 2) x)).mp ⟨x, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry
      (fun x : emSpace 2 =>
        ⟨fun t => geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (fiberIncl 2) x)),
         (geomRealMap (pathProj 2)).continuous.comp
           (pathRevContract.continuous.comp (continuous_id.prod_mk continuous_const))⟩) ?_
    exact (geomRealMap (pathProj 2)).continuous.comp
      (pathRevContract.continuous.comp
        (continuous_snd.prod_mk ((geomRealMap (fiberIncl 2)).continuous.comp continuous_fst)))

lemma homotopyFiberProj_comp_simppbToHofib (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    (homotopyFiberProj (geomRealMap φ) (geomRealMap φ (emBasepoint 2))).comp (simppbToHofib φ hφ0) =
      geomRealMap (emPathPullbackProj φ) := by
  ext z; rfl

lemma homotopyFiberIncl_comp_emToLoop (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    (homotopyFiberIncl (geomRealMap φ) (emBasepoint 2)).comp (emToLoop φ hφ0) =
      (simppbToHofib φ hφ0).comp (geomRealMap (emPathPullbackFiberIncl φ hφ0)) := by
  ext x
  apply Subtype.ext
  apply Prod.ext
  · change emBasepoint 2 =
      geomRealMap (emPathPullbackProj φ) (geomRealMap (emPathPullbackFiberIncl φ hφ0) x)
    refine Quot.inductionOn x fun ⟨⟨q, c⟩, w⟩ => ?_
    simp only [geomRealMap, ContinuousMap.coe_mk, emPathPullbackProj, emPathPullbackFiberIncl]
    let c0 : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
    have ht0 : SimplexCategory.toTop.map c0 w = stdSimplex0Pt := by
      apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
      have hsum : ∑ j : Fin 1, ((SimplexCategory.toTop.map c0 w).1 j) = 1 :=
        (SimplexCategory.toTop.map c0 w).2
      rw [Fin.sum_univ_one] at hsum; exact hsum
    exact ((Quot.sound (GeomRealRel.glue (S := emSimpSet 2) c0 (zeroEMSimplex 2 0) w)).trans
      (by rw [ht0]; rfl)).symm
  · ext t
    change geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (fiberIncl 2) x)) =
      geomRealMap (pathProj 2)
        (pathRevContract (t, geomRealMap (emPathPullbackToPath φ)
          (geomRealMap (emPathPullbackFiberIncl φ hφ0) x)))
    have hto : geomRealMap (emPathPullbackToPath φ)
        (geomRealMap (emPathPullbackFiberIncl φ hφ0) x) = geomRealMap (fiberIncl 2) x :=
      Quot.inductionOn x fun ⟨⟨q, c⟩, w⟩ => by
        simp only [geomRealMap, ContinuousMap.coe_mk, emPathPullbackToPath, emPathPullbackFiberIncl]
        rfl
    rw [hto]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.CompMaps
