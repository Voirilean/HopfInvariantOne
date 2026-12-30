import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic

/-!
# Simplicial Suspension Model and Homotopy Uniqueness on `Σ (emSpace m)`

Constructs a simplicial set `suspSimpSet S` whose geometric realization is canonically
homeomorphic to `Suspension (GeomReal S)`, and deduces that any two maps
`f, g : Suspension (emSpace m) → emSpace q` (`q ≥ 1`) agreeing on `ι_q` are homotopic.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspSimp

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic

/-- Simplices of the unreduced simplicial suspension of `S`. -/
inductive SuspSimplex (S : SimpSet) (d : ℕ) : Type
  | pole0 : SuspSimplex S d
  | pole1 : SuspSimplex S d
  | mid (x : S.obj d) (α : (stdSimpSet 1).obj d)
      (h0 : α.toOrderHom 0 = 0) (h1 : α.toOrderHom (Fin.last d) = 1) : SuspSimplex S d

/-- Quotient projection `(S × Δ¹)_d → (suspSimpSet S)_d`. -/
def qSimpFun (S : SimpSet) {d : ℕ} (x : S.obj d) (α : (stdSimpSet 1).obj d) :
    SuspSimplex S d :=
  if h0 : α.toOrderHom 0 = 0 then
    if h1 : α.toOrderHom (Fin.last d) = 1 then SuspSimplex.mid x α h0 h1
    else SuspSimplex.pole0
  else SuspSimplex.pole1

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma orderHom_const_zero {d : ℕ} (α : (stdSimpSet 1).obj d)
    (hlast : α.toOrderHom (Fin.last d) ≠ 1) (i : Fin (d + 1)) :
    α.toOrderHom i = 0 := by
  have hle : α.toOrderHom i ≤ α.toOrderHom (Fin.last d) := α.toOrderHom.monotone (Fin.le_last i)
  rcases fin2_eq_zero_or_one (α.toOrderHom (Fin.last d)) with h0 | h1
  · rw [h0] at hle; exact le_antisymm hle (Fin.zero_le _)
  · exact absurd h1 hlast

private lemma orderHom_const_one {d : ℕ} (α : (stdSimpSet 1).obj d)
    (h0 : α.toOrderHom 0 ≠ 0) (i : Fin (d + 1)) :
    α.toOrderHom i = 1 := by
  have hge : α.toOrderHom 0 ≤ α.toOrderHom i := α.toOrderHom.monotone (Fin.zero_le i)
  rcases fin2_eq_zero_or_one (α.toOrderHom 0) with ha | hb
  · exact absurd ha h0
  · rw [hb] at hge
    rcases fin2_eq_zero_or_one (α.toOrderHom i) with h | h
    · rw [h] at hge; exact absurd hge (by decide)
    · exact h

/-- Face/degeneracy action on `SuspSimplex S`. -/
def suspSimpMap (S : SimpSet) {d d' : ℕ} (β : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) :
    SuspSimplex S d → SuspSimplex S d'
  | .pole0 => .pole0
  | .pole1 => .pole1
  | .mid x α _ _ => qSimpFun S (S.map β x) (β ≫ α)

private lemma suspSimpMap_qSimpFun (S : SimpSet) {d d' : ℕ}
    (β : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) (x : S.obj d) (α : (stdSimpSet 1).obj d) :
    suspSimpMap S β (qSimpFun S x α) = qSimpFun S (S.map β x) (β ≫ α) := by
  unfold qSimpFun
  by_cases h0 : α.toOrderHom 0 = 0
  · by_cases h1 : α.toOrderHom (Fin.last d) = 1
    · simp only [dif_pos h0, dif_pos h1, suspSimpMap, qSimpFun]
    · simp only [dif_pos h0, dif_neg h1, suspSimpMap]
      have h0' : (β ≫ α).toOrderHom 0 = 0 := orderHom_const_zero α h1 (β.toOrderHom 0)
      have h1' : (β ≫ α).toOrderHom (Fin.last d') ≠ 1 := by
        change α.toOrderHom (β.toOrderHom (Fin.last d')) ≠ 1
        rw [orderHom_const_zero α h1 _]; decide
      simp only [dif_pos h0', dif_neg h1']
  · simp only [dif_neg h0, suspSimpMap]
    have h0' : (β ≫ α).toOrderHom 0 ≠ 0 := by
      change α.toOrderHom (β.toOrderHom 0) ≠ 0
      rw [orderHom_const_one α h0 _]; decide
    simp only [dif_neg h0']

/-- Simplicial suspension `suspSimpSet S` of a simplicial set `S`. -/
def suspSimpSet (S : SimpSet) : SimpSet where
  obj := SuspSimplex S
  map β := suspSimpMap S β
  map_id s := by
    cases s with
    | pole0 => rfl
    | pole1 => rfl
    | mid x α h0 h1 =>
      simp only [suspSimpMap, qSimpFun, S.map_id, Category.id_comp, dif_pos h0, dif_pos h1]
  map_comp β γ s := by
    cases s with
    | pole0 => rfl
    | pole1 => rfl
    | mid x α h0 h1 =>
      change qSimpFun S (S.map (β ≫ γ) x) ((β ≫ γ) ≫ α) =
        suspSimpMap S β (qSimpFun S (S.map γ x) (γ ≫ α))
      rw [suspSimpMap_qSimpFun, S.map_comp, Category.assoc]

/-- Canonical simplicial quotient map `S × Δ¹ → suspSimpSet S`. -/
def qSimp (S : SimpSet) : SimpMap (simpProd S (stdSimpSet 1)) (suspSimpSet S) where
  toFun _ p := qSimpFun S p.1 p.2
  naturality β p := (suspSimpMap_qSimpFun S β p.1 p.2).symm

/-- Canonical map `StdSimplex 1 → unitInterval` taking the coordinate at vertex `1`. -/
def std1ToI : C(StdSimplex 1, unitInterval) where
  toFun t := ⟨(t.1 (1 : Fin 2) : ℝ), NNReal.coe_nonneg _, by
    have hsum : (t.1 (0 : Fin 2) : ℝ) + (t.1 (1 : Fin 2) : ℝ) = 1 := by
      have h2 := congrArg NNReal.toReal t.2
      change (∑ i : Fin 2, (t.1 i : ℝ)) = 1 at h2
      simpa [Fin.sum_univ_two] using h2
    linarith [NNReal.coe_nonneg (t.1 (0 : Fin 2))]⟩
  continuous_toFun :=
    (continuous_subtype_val.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).subtype_mk _

/-- Canonical inverse `unitInterval → StdSimplex 1`, `s ↦ (1 - s, s)`. -/
def iToStd1 : C(unitInterval, StdSimplex 1) where
  toFun s :=
    ⟨fun (i : Fin 2) =>
        if i = 0 then (⟨1 - (s : ℝ), by linarith [s.2.2]⟩ : NNReal) else (⟨(s : ℝ), s.2.1⟩ : NNReal),
      by
      apply NNReal.eq
      change (∑ i : Fin 2, ((if i = (0 : Fin 2) then
        (⟨1 - (s : ℝ), by linarith [s.2.2]⟩ : NNReal) else (⟨(s : ℝ), s.2.1⟩ : NNReal)) : ℝ)) = 1
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, NNReal.coe_mk]
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun (i : Fin 2) => ?_) _
    fin_cases i
    · exact (continuous_const.sub continuous_subtype_val).subtype_mk _
    · exact continuous_subtype_val.subtype_mk _

private lemma std1ToI_iToStd1 (s : unitInterval) : std1ToI (iToStd1 s) = s := by
  apply Subtype.ext
  dsimp only [std1ToI, iToStd1, ContinuousMap.coe_mk]
  change ((if (1 : Fin 2) = 0 then (⟨1 - (s : ℝ), by linarith [s.2.2]⟩ : NNReal)
    else (⟨(s : ℝ), s.2.1⟩ : NNReal)) : ℝ) = (s : ℝ)
  simp

private lemma iToStd1_std1ToI (t : StdSimplex 1) : iToStd1 (std1ToI t) = t := by
  apply Subtype.ext; funext (i : Fin 2)
  have hsum : (t.1 (0 : Fin 2) : ℝ) + (t.1 (1 : Fin 2) : ℝ) = 1 := by
    have h2 := congrArg NNReal.toReal t.2
    change (∑ j : Fin 2, (t.1 j : ℝ)) = 1 at h2
    simpa [Fin.sum_univ_two] using h2
  fin_cases i
  · apply NNReal.eq; change 1 - (t.1 (1 : Fin 2) : ℝ) = (t.1 (0 : Fin 2) : ℝ); linarith
  · apply NNReal.eq; change (t.1 (1 : Fin 2) : ℝ) = (t.1 (1 : Fin 2) : ℝ); rfl

private lemma std1ToI_map_const_zero {d : ℕ} (α : (stdSimpSet 1).obj d)
    (hlast : α.toOrderHom (Fin.last d) ≠ 1) (t : StdSimplex d) :
    std1ToI (SimplexCategory.toTop.map α t) = 0 := by
  apply Subtype.ext
  have h1 : (SimplexCategory.toTop.map α t).1 (1 : Fin 2) = 0 := by
    change (SimplexCategory.toTopMap α t).1 (1 : Fin 2) = 0
    unfold SimplexCategory.toTopMap
    dsimp only
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exfalso
    have h0 := orderHom_const_zero α hlast j
    have h1' : α.toOrderHom j = 1 := hj
    rw [h0] at h1'
    exact absurd h1' (by decide)
  exact congrArg NNReal.toReal h1

private lemma std1ToI_map_const_one {d : ℕ} (α : (stdSimpSet 1).obj d)
    (h0 : α.toOrderHom 0 ≠ 0) (t : StdSimplex d) :
    std1ToI (SimplexCategory.toTop.map α t) = 1 := by
  classical
  apply Subtype.ext
  have h1 : (SimplexCategory.toTop.map α t).1 (1 : Fin 2) = 1 := by
    change (SimplexCategory.toTopMap α t).1 (1 : Fin 2) = 1
    unfold SimplexCategory.toTopMap
    dsimp only
    rw [Finset.filter_true_of_mem]
    · exact t.2
    · intro j _
      exact orderHom_const_one α h0 j
  exact congrArg NNReal.toReal h1

/-- Forward map `|suspSimpSet S| → Suspension |S|`. -/
noncomputable def suspGeomRealFwd (S : SimpSet) (x₀ : GeomReal S) :
    C(GeomReal (suspSimpSet S), Suspension (GeomReal S)) where
  toFun := Quot.lift
    (fun p : Σ r : (Σ d : ℕ, SuspSimplex S d), StdSimplex r.1 =>
      match p.1.2 with
      | .pole0 => Quot.mk (SuspRel (X := GeomReal S)) (x₀, 0)
      | .pole1 => Quot.mk (SuspRel (X := GeomReal S)) (x₀, 1)
      | .mid x α _ _ =>
        Quot.mk (SuspRel (X := GeomReal S))
          (Quot.mk (GeomRealRel S) ⟨⟨p.1.1, x⟩, p.2⟩, std1ToI (SimplexCategory.toTop.map α p.2)))
    (by
      intro a b hab
      cases hab with
      | @glue m n β s t =>
        cases s with
        | pole0 => rfl
        | pole1 => rfl
        | mid x α h0 h1 =>
          dsimp only [suspSimpSet, suspSimpMap]
          have hcomp : SimplexCategory.toTop.map α (SimplexCategory.toTop.map β t) =
              SimplexCategory.toTop.map (β ≫ α) t := by
            rw [CategoryTheory.Functor.map_comp]; rfl
          rw [hcomp]
          unfold qSimpFun
          by_cases h0' : (β ≫ α).toOrderHom 0 = 0
          · simp only [h0', ↓reduceDIte]
            by_cases h1' : (β ≫ α).toOrderHom (Fin.last m) = 1
            · simp only [h1', ↓reduceDIte]
              exact congrArg (fun y => Quot.mk (SuspRel (X := GeomReal S)) (y, _))
                (Quot.sound (GeomRealRel.glue β x t))
            · simp only [h1', ↓reduceDIte]
              rw [std1ToI_map_const_zero (β ≫ α) h1' t]
              exact Quot.sound (SuspRel.zero _ _)
          · simp only [h0', ↓reduceDIte]
            rw [std1ToI_map_const_one (β ≫ α) h0' t]
            exact Quot.sound (SuspRel.one _ _))
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    intro ⟨d, s⟩
    cases s with
    | pole0 => exact continuous_const
    | pole1 => exact continuous_const
    | mid x α _ _ =>
      exact continuous_quot_mk.comp
        ((continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun r : (Σ k : ℕ, S.obj k) => StdSimplex r.1) (i := ⟨d, x⟩))).prod_mk
          (std1ToI.continuous.comp (SimplexCategory.toTop.map α).continuous))

private lemma toTop_const0_eq_zeroPt {d : ℕ} (t : StdSimplex d) :
    SimplexCategory.toTop.map
      (SimplexCategory.Hom.mk ⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩ :
        SimplexCategory.mk d ⟶ SimplexCategory.mk 0) t = stdSimplexZeroPt := by
  apply Subtype.ext; funext (i : Fin 1)
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst hi
  have hsum := (SimplexCategory.toTop.map
    (SimplexCategory.Hom.mk ⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩ :
      SimplexCategory.mk d ⟶ SimplexCategory.mk 0) t).2
  change (∑ j : Fin 1, _) = 1 at hsum
  simpa [Fin.sum_univ_one] using hsum

private lemma pole0_eq_base (S : SimpSet) (d : ℕ) (t : StdSimplex d) :
    Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, SuspSimplex.pole0⟩, t⟩ =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, SuspSimplex.pole0⟩, stdSimplexZeroPt⟩ := by
  let c0 : SimplexCategory.mk d ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩
  rw [← toTop_const0_eq_zeroPt t]
  exact Quot.sound (GeomRealRel.glue (S := suspSimpSet S) c0 SuspSimplex.pole0 t)

private lemma pole1_eq_base (S : SimpSet) (d : ℕ) (t : StdSimplex d) :
    Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, SuspSimplex.pole1⟩, t⟩ =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, SuspSimplex.pole1⟩, stdSimplexZeroPt⟩ := by
  let c0 : SimplexCategory.mk d ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩
  rw [← toTop_const0_eq_zeroPt t]
  exact Quot.sound (GeomRealRel.glue (S := suspSimpSet S) c0 SuspSimplex.pole1 t)

private lemma qSimp_geomRealSimpProd_zero (S : SimpSet) (y : GeomReal S) :
    geomRealMap (qSimp S) (geomRealSimpProd 1 S (iToStd1 0, y)) =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, SuspSimplex.pole0⟩, stdSimplexZeroPt⟩ := by
  refine Quot.inductionOn y fun ⟨⟨d, x⟩, t⟩ => ?_
  let β0 : (stdSimpSet 1).obj d := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hβ0_ne : β0.toOrderHom (Fin.last d) ≠ 1 := by
    change (0 : Fin 2) ≠ 1; decide
  have hβ0 : SimplexCategory.toTop.map β0 t = iToStd1 0 := by
    rw [← iToStd1_std1ToI (SimplexCategory.toTop.map β0 t)]
    exact congrArg iToStd1 (std1ToI_map_const_zero β0 hβ0_ne t)
  rw [← hβ0, geomRealSimpProd_left_inv 1 S x β0 t]
  change Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, qSimpFun S x β0⟩, t⟩ = _
  have hq : qSimpFun S x β0 = SuspSimplex.pole0 := by
    unfold qSimpFun; simp [β0]
  rw [hq]
  exact pole0_eq_base S d t

private lemma qSimp_geomRealSimpProd_one (S : SimpSet) (y : GeomReal S) :
    geomRealMap (qSimp S) (geomRealSimpProd 1 S (iToStd1 1, y)) =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, SuspSimplex.pole1⟩, stdSimplexZeroPt⟩ := by
  refine Quot.inductionOn y fun ⟨⟨d, x⟩, t⟩ => ?_
  let β1 : (stdSimpSet 1).obj d := SimplexCategory.Hom.mk ⟨fun _ => 1, fun _ _ _ => le_rfl⟩
  have hβ1_ne : β1.toOrderHom 0 ≠ 0 := by
    change (1 : Fin 2) ≠ 0; decide
  have hβ1 : SimplexCategory.toTop.map β1 t = iToStd1 1 := by
    rw [← iToStd1_std1ToI (SimplexCategory.toTop.map β1 t)]
    exact congrArg iToStd1 (std1ToI_map_const_one β1 hβ1_ne t)
  rw [← hβ1, geomRealSimpProd_left_inv 1 S x β1 t]
  change Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, qSimpFun S x β1⟩, t⟩ = _
  have hq : qSimpFun S x β1 = SuspSimplex.pole1 := by
    unfold qSimpFun; simp [β1]
  rw [hq]
  exact pole1_eq_base S d t

/-- Backward map `Suspension |S| → |suspSimpSet S|`. -/
noncomputable def suspGeomRealInv (S : SimpSet) :
    C(Suspension (GeomReal S), GeomReal (suspSimpSet S)) where
  toFun := Quot.lift
    (fun p : GeomReal S × unitInterval =>
      geomRealMap (qSimp S) (geomRealSimpProd 1 S (iToStd1 p.2, p.1)))
    (by
      intro a b hab
      cases hab with
      | zero x x' => dsimp only; rw [qSimp_geomRealSimpProd_zero, qSimp_geomRealSimpProd_zero]
      | one x x' => dsimp only; rw [qSimp_geomRealSimpProd_one, qSimp_geomRealSimpProd_one])
  continuous_toFun :=
    continuous_quot_lift _
      ((geomRealMap (qSimp S)).continuous.comp
        ((geomRealSimpProd 1 S).continuous.comp
          ((iToStd1.continuous.comp continuous_snd).prod_mk continuous_fst)))

private lemma suspGeomRealFwd_qSimp (S : SimpSet) (x₀ : GeomReal S)
    (z : GeomReal (simpProd S (stdSimpSet 1))) :
    suspGeomRealFwd S x₀ (geomRealMap (qSimp S) z) =
      Quot.mk (SuspRel (X := GeomReal S))
        (geomRealMap (simpProj1 S (stdSimpSet 1)) z,
          std1ToI (stdSimpReal 1 (geomRealMap (simpProj2 S (stdSimpSet 1)) z))) := by
  refine Quot.inductionOn z fun ⟨⟨d, ⟨x, α⟩⟩, t⟩ => ?_
  dsimp only [suspGeomRealFwd, geomRealMap, qSimp, simpProj1, simpProj2, stdSimpReal,
    ContinuousMap.coe_mk]
  unfold qSimpFun
  by_cases h0 : α.toOrderHom 0 = 0
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : α.toOrderHom (Fin.last d) = 1
    · simp only [h1, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]
      rw [std1ToI_map_const_zero α h1 t]
      exact Quot.sound (SuspRel.zero _ _)
  · simp only [h0, ↓reduceDIte]
    rw [std1ToI_map_const_one α h0 t]
    exact Quot.sound (SuspRel.one _ _)

/-- Canonical homeomorphism `|suspSimpSet S| ≃ₜ Suspension |S|`. -/
noncomputable def suspGeomRealHomeo (S : SimpSet) (x₀ : GeomReal S) :
    GeomReal (suspSimpSet S) ≃ₜ Suspension (GeomReal S) where
  toFun := suspGeomRealFwd S x₀
  invFun := suspGeomRealInv S
  left_inv w := by
    refine Quot.inductionOn w fun ⟨⟨d, s⟩, t⟩ => ?_
    cases s with
    | pole0 =>
      dsimp only [suspGeomRealFwd, suspGeomRealInv, ContinuousMap.coe_mk]
      rw [qSimp_geomRealSimpProd_zero, ← pole0_eq_base S d t]
    | pole1 =>
      dsimp only [suspGeomRealFwd, suspGeomRealInv, ContinuousMap.coe_mk]
      rw [qSimp_geomRealSimpProd_one, ← pole1_eq_base S d t]
    | mid x α h0 h1 =>
      dsimp only [suspGeomRealFwd, suspGeomRealInv, ContinuousMap.coe_mk]
      rw [iToStd1_std1ToI, geomRealSimpProd_left_inv 1 S x α t]
      change Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, qSimpFun S x α⟩, t⟩ = _
      have hq : qSimpFun S x α = SuspSimplex.mid x α h0 h1 := by
        simp only [qSimpFun, h0, h1, ↓reduceDIte]
      rw [hq]
  right_inv u := by
    refine Quot.inductionOn u fun ⟨y, s⟩ => ?_
    change suspGeomRealFwd S x₀ (geomRealMap (qSimp S) (geomRealSimpProd 1 S (iToStd1 s, y))) = _
    rw [suspGeomRealFwd_qSimp, geomRealSimpProd_proj1, geomRealSimpProd_proj2, std1ToI_iToStd1]
  continuous_toFun := (suspGeomRealFwd S x₀).continuous
  continuous_invFun := (suspGeomRealInv S).continuous

/-- Any two continuous maps `Suspension (emSpace m) → emSpace q` (`q ≥ 1`) pulling back `ι_q` to
the same cohomology class are homotopic. -/
theorem emSuspHomotopicOfCohomEq (ι : EMFundClasses) (m q : ℕ) (hq : 1 ≤ q)
    (f g : C(Suspension (emSpace m), emSpace q))
    (heq : cohomologyMap f q (ι.ι q) = cohomologyMap g q (ι.ι q)) :
    ContinuousMap.Homotopic f g := by
  obtain ⟨add, hunit, hcancel, hadd_cohom⟩ := emSpaceGroupOp ι q hq
  let e : GeomReal (suspSimpSet (emSimpSet m)) ≃ₜ Suspension (emSpace m) :=
    suspGeomRealHomeo (emSimpSet m) (emBasepoint m)
  let eC : C(GeomReal (suspSimpSet (emSimpSet m)), Suspension (emSpace m)) :=
    ⟨e, e.continuous⟩
  let eSymmC : C(Suspension (emSpace m), GeomReal (suspSimpSet (emSimpSet m))) :=
    ⟨e.symm, e.symm.continuous⟩
  let h : C(Suspension (emSpace m), emSpace q) := add.comp (f.prodMk g)
  have hh_zero : cohomologyMap (h.comp eC) q (ι.ι q) = 0 := by
    have h1 : cohomologyMap h q (ι.ι q) = 0 := by
      have hc : cohomologyMap h q (ι.ι q) =
          cohomologyMap (f.prodMk g) q (cohomologyMap add q (ι.ι q)) := by
        rw [cohomologyMap_comp]; rfl
      rw [hc, hadd_cohom, map_add]
      have hfst : cohomologyMap (f.prodMk g) q (cohomologyMap ContinuousMap.fst q (ι.ι q)) =
          cohomologyMap f q (ι.ι q) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      have hsnd : cohomologyMap (f.prodMk g) q (cohomologyMap ContinuousMap.snd q (ι.ι q)) =
          cohomologyMap g q (ι.ι q) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      rw [hfst, hsnd, heq, ← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]
    rw [cohomologyMap_comp, LinearMap.comp_apply, h1, map_zero]
  obtain ⟨Hnull⟩ := emNullhomotopicOfZero ι q hq (suspSimpSet (emSimpSet m)) (h.comp eC) hh_zero
  exact ⟨{
    toFun := fun p => add (Hnull (p.1, eSymmC p.2), g p.2)
    continuous_toFun :=
      add.continuous.comp
        ((Hnull.continuous.comp (continuous_fst.prod_mk (eSymmC.continuous.comp continuous_snd))).prod_mk
          (g.continuous.comp continuous_snd))
    map_zero_left := fun z => by
      change add (Hnull (0, e.symm z), g z) = f z
      rw [Hnull.apply_zero]
      change add (add (f (e (e.symm z)), g (e (e.symm z))), g z) = f z
      rw [e.apply_symm_apply, hcancel]
    map_one_left := fun z => by
      change add (Hnull (1, e.symm z), g z) = g z
      rw [Hnull.apply_one]
      exact hunit (g z)
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspSimp
