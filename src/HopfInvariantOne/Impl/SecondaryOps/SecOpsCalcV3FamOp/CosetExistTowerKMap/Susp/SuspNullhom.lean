import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic

/-!
# Simplicial Suspension Model and Homotopy Uniqueness on `Suspension (emSpace m)`

Constructs a simplicial suspension `suspSimpSet S` for any simplicial set `S`, proves
`GeomReal (suspSimpSet S) ≃ₜ Suspension (GeomReal S)` for inhabited `GeomReal S` directly from
`geomRealSimpProdHomeo 1 S`, and deduces cohomological homotopy uniqueness for maps
`Suspension (emSpace m) → emSpace q` (`q ≥ 1`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SuspNullhom

open scoped Classical
open CategoryTheory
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

private lemma comp_const0Hom {r d : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) :
    α ≫ const0Hom d = const0Hom r := by
  apply SimplexCategory.Hom.ext; ext i; rfl

private lemma comp_const1Hom {r d : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) :
    α ≫ const1Hom d = const1Hom r := by
  apply SimplexCategory.Hom.ext; ext i; rfl

private lemma const1Hom_ne_const0Hom (d : ℕ) : const1Hom d ≠ const0Hom d := by
  intro h
  have h0 := congrArg (fun f => (f.toOrderHom (0 : Fin (d + 1))).1) h
  exact Nat.one_ne_zero h0

/-- The simplicial suspension `suspSimpSet S`, obtained from `S × Δ¹` by collapsing `S × {0}`
to `Sum.inl false` and `S × {1}` to `Sum.inl true`. -/
noncomputable def suspSimpSet (S : SimpSet) : SimpSet where
  obj n := Sum Bool { p : S.obj n × (stdSimpSet 1).obj n // p.2 ≠ const0Hom n ∧ p.2 ≠ const1Hom n }
  map {m n} α z :=
    match z with
    | Sum.inl b => Sum.inl b
    | Sum.inr ⟨⟨x, u⟩, _⟩ =>
        let u' : (stdSimpSet 1).obj m := α ≫ u
        if h0 : u' = const0Hom m then Sum.inl false
        else if h1 : u' = const1Hom m then Sum.inl true
        else Sum.inr ⟨⟨S.map α x, u'⟩, ⟨h0, h1⟩⟩
  map_id {n} z := by
    cases z with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨⟨x, u⟩, hu0, hu1⟩
      dsimp only
      have hid : (𝟙 (SimplexCategory.mk n) : SimplexCategory.mk n ⟶ SimplexCategory.mk n) ≫ u = u :=
        Category.id_comp u
      rw [dif_neg (by rw [hid]; exact hu0), dif_neg (by rw [hid]; exact hu1)]
      congr 1; apply Subtype.ext; apply Prod.ext
      · exact S.map_id x
      · exact hid
  map_comp {k m n} α β z := by
    cases z with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨⟨x, u⟩, _, _⟩
      dsimp only
      by_cases hb0 : β ≫ u = const0Hom m
      · rw [dif_pos hb0]
        have hab0 : (α ≫ β) ≫ u = const0Hom k := by
          rw [Category.assoc, hb0, comp_const0Hom]
        rw [dif_pos hab0]
      · rw [dif_neg hb0]
        by_cases hb1 : β ≫ u = const1Hom m
        · rw [dif_pos hb1]
          have hab1 : (α ≫ β) ≫ u = const1Hom k := by
            rw [Category.assoc, hb1, comp_const1Hom]
          have hab0 : (α ≫ β) ≫ u ≠ const0Hom k := by
            rw [hab1]; exact const1Hom_ne_const0Hom k
          rw [dif_neg hab0, dif_pos hab1]
        · rw [dif_neg hb1]
          dsimp only
          have hassoc : α ≫ (β ≫ u) = (α ≫ β) ≫ u := (Category.assoc α β u).symm
          by_cases hab0 : (α ≫ β) ≫ u = const0Hom k
          · rw [dif_pos (hassoc.trans hab0), dif_pos hab0]
          · rw [dif_neg (fun h => hab0 (hassoc.symm.trans h)), dif_neg hab0]
            by_cases hab1 : (α ≫ β) ≫ u = const1Hom k
            · rw [dif_pos (hassoc.trans hab1), dif_pos hab1]
            · rw [dif_neg (fun h => hab1 (hassoc.symm.trans h)), dif_neg hab1]
              congr 1; apply Subtype.ext; apply Prod.ext
              · exact S.map_comp α β x
              · exact hassoc

/-- Quotient simplicial map `S × Δ¹ → suspSimpSet S`. -/
noncomputable def suspQuotSimp (S : SimpSet) : SimpMap (simpProd S (stdSimpSet 1)) (suspSimpSet S) where
  toFun n p :=
    if h0 : p.2 = const0Hom n then Sum.inl false
    else if h1 : p.2 = const1Hom n then Sum.inl true
    else Sum.inr ⟨p, ⟨h0, h1⟩⟩
  naturality {m n} α p := by
    rcases p with ⟨x, u⟩
    change (if h0 : α ≫ u = const0Hom m then Sum.inl false
      else if h1 : α ≫ u = const1Hom m then Sum.inl true
      else Sum.inr ⟨(S.map α x, α ≫ u), ⟨h0, h1⟩⟩) =
      (suspSimpSet S).map α
        (if h0 : u = const0Hom n then Sum.inl false
         else if h1 : u = const1Hom n then Sum.inl true
         else Sum.inr ⟨(x, u), ⟨h0, h1⟩⟩)
    by_cases hu0 : u = const0Hom n
    · rw [dif_pos hu0, dif_pos (by rw [hu0, comp_const0Hom])]; rfl
    · rw [dif_neg hu0]
      by_cases hu1 : u = const1Hom n
      · rw [dif_pos hu1]
        have h1 : α ≫ u = const1Hom m := by rw [hu1, comp_const1Hom]
        rw [dif_neg (by rw [h1]; exact const1Hom_ne_const0Hom m), dif_pos h1]; rfl
      · rw [dif_neg hu1]; rfl

private lemma suspSimp_pole_eq (S : SimpSet) (b : Bool) (d : ℕ) (w : StdSimplex d) :
    Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, Sum.inl b⟩, w⟩ =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, Sum.inl b⟩, stdSimplexZeroPt⟩ := by
  let c0 : SimplexCategory.mk d ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hw0 : SimplexCategory.toTop.map c0 w = stdSimplexZeroPt := by
    apply Subtype.ext; funext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst hi
    have hsum : ∑ j : Fin 1, (SimplexCategory.toTop.map c0 w).1 j = 1 :=
      (SimplexCategory.toTop.map c0 w).2
    rw [Fin.sum_univ_one] at hsum; exact hsum
  rw [← hw0]
  exact Quot.sound (GeomRealRel.glue (S := suspSimpSet S) c0 (Sum.inl b) w)

/-- Homeomorphism `unitInterval ≃ₜ StdSimplex 1` via `t ↦ (1 - t, t)`. -/
private noncomputable def unitIntervalToStdSimplex1 : C(unitInterval, StdSimplex 1) where
  toFun t :=
    ⟨fun (i : Fin 2) => if i = (0 : Fin 2) then ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2⟩ else ⟨(t : ℝ), t.2.1⟩,
     by
       change ∑ i : Fin 2, _ = 1
       rw [Fin.sum_univ_two]
       apply NNReal.coe_injective
       simp [NNReal.coe_add]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun (i : Fin 2) => ?_) _
    by_cases hi : i = (0 : Fin 2)
    · subst hi; simp only [ite_true]
      exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
    · simp only [hi, ite_false]
      exact Continuous.subtype_mk continuous_subtype_val _

private noncomputable def stdSimplex1ToUnitInterval : C(StdSimplex 1, unitInterval) where
  toFun w :=
    ⟨(w.1 (1 : Fin 2) : ℝ),
     ⟨NNReal.coe_nonneg _, by
       have hsum : ((w.1 (0 : Fin 2) : ℝ) + (w.1 (1 : Fin 2) : ℝ)) = 1 := stdSimplex1_sum w
       linarith [NNReal.coe_nonneg (w.1 (0 : Fin 2))]⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)) _

private lemma stdSimplex1ToUnitInterval_comp (t : unitInterval) :
    stdSimplex1ToUnitInterval (unitIntervalToStdSimplex1 t) = t := by
  apply Subtype.ext
  simp [stdSimplex1ToUnitInterval, unitIntervalToStdSimplex1]

private lemma unitIntervalToStdSimplex1_comp (w : StdSimplex 1) :
    unitIntervalToStdSimplex1 (stdSimplex1ToUnitInterval w) = w := by
  apply Subtype.ext; funext (i : Fin 2); apply NNReal.coe_injective
  fin_cases i
  · simp only [unitIntervalToStdSimplex1, stdSimplex1ToUnitInterval, ContinuousMap.coe_mk,
      Fin.mk_zero, ite_true, NNReal.coe_mk]
    have h := stdSimplex1_sum w; linarith
  · simp [unitIntervalToStdSimplex1, stdSimplex1ToUnitInterval]

private lemma toTop_const0Hom_coord1 {d : ℕ} (w : StdSimplex d) :
    stdSimplex1ToUnitInterval (SimplexCategory.toTop.map (const0Hom d) w) = 0 := by
  apply Subtype.ext
  change ((SimplexCategory.toTop.map (const0Hom d) w).1 (1 : Fin 2) : ℝ) = 0
  rw [toTopMap_apply_coe]
  have hfilt : (Finset.univ.filter fun i : Fin (d + 1) =>
      (const0Hom d).toOrderHom i = (1 : Fin 2)) = ∅ := by
    ext i; simp [const0Hom]
  rw [hfilt, Finset.sum_empty]

private lemma toTop_const1Hom_coord1 {d : ℕ} (w : StdSimplex d) :
    stdSimplex1ToUnitInterval (SimplexCategory.toTop.map (const1Hom d) w) = 1 := by
  apply Subtype.ext
  change ((SimplexCategory.toTop.map (const1Hom d) w).1 (1 : Fin 2) : ℝ) = 1
  rw [toTopMap_apply_coe]
  have hfilt : (Finset.univ.filter fun i : Fin (d + 1) =>
      (const1Hom d).toOrderHom i = (1 : Fin 2)) = Finset.univ := by
    ext i; simp [const1Hom]
  rw [hfilt]
  simpa [NNReal.coe_sum] using congrArg NNReal.toReal w.2

private lemma suspToGeomReal_zero_eq (S : SimpSet) (y : GeomReal S) :
    geomRealMap (suspQuotSimp S) (geomRealSimpProd 1 S (unitIntervalToStdSimplex1 0, y)) =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, Sum.inl false⟩, stdSimplexZeroPt⟩ := by
  refine Quot.inductionOn y fun ⟨⟨d, x⟩, w⟩ => ?_
  have h0 : unitIntervalToStdSimplex1 0 = SimplexCategory.toTop.map (const0Hom d) w := by
    rw [← unitIntervalToStdSimplex1_comp (SimplexCategory.toTop.map (const0Hom d) w),
      toTop_const0Hom_coord1]
  rw [h0, geomRealSimpProd_left_inv 1 S x (const0Hom d) w]
  change Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, (suspQuotSimp S).toFun d (x, const0Hom d)⟩, w⟩ = _
  dsimp only [suspQuotSimp]; rw [dif_pos rfl]
  exact suspSimp_pole_eq S false d w

private lemma suspToGeomReal_one_eq (S : SimpSet) (y : GeomReal S) :
    geomRealMap (suspQuotSimp S) (geomRealSimpProd 1 S (unitIntervalToStdSimplex1 1, y)) =
      Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨0, Sum.inl true⟩, stdSimplexZeroPt⟩ := by
  refine Quot.inductionOn y fun ⟨⟨d, x⟩, w⟩ => ?_
  have h1 : unitIntervalToStdSimplex1 1 = SimplexCategory.toTop.map (const1Hom d) w := by
    rw [← unitIntervalToStdSimplex1_comp (SimplexCategory.toTop.map (const1Hom d) w),
      toTop_const1Hom_coord1]
  rw [h1, geomRealSimpProd_left_inv 1 S x (const1Hom d) w]
  change Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, (suspQuotSimp S).toFun d (x, const1Hom d)⟩, w⟩ = _
  dsimp only [suspQuotSimp]; rw [dif_neg (const1Hom_ne_const0Hom d), dif_pos rfl]
  exact suspSimp_pole_eq S true d w

/-- Canonical continuous map `Suspension (GeomReal S) → GeomReal (suspSimpSet S)`. -/
noncomputable def suspToGeomReal (S : SimpSet) :
    C(Suspension (GeomReal S), GeomReal (suspSimpSet S)) where
  toFun := Quot.lift
    (fun p : GeomReal S × unitInterval =>
      geomRealMap (suspQuotSimp S) (geomRealSimpProd 1 S (unitIntervalToStdSimplex1 p.2, p.1)))
    (by
      intro a b hab
      cases hab with
      | zero y₁ y₂ => dsimp only; rw [suspToGeomReal_zero_eq S y₁, suspToGeomReal_zero_eq S y₂]
      | one y₁ y₂ => dsimp only; rw [suspToGeomReal_one_eq S y₁, suspToGeomReal_one_eq S y₂])
  continuous_toFun := by
    apply continuous_quot_lift
    exact (geomRealMap (suspQuotSimp S)).continuous.comp
      ((geomRealSimpProd 1 S).continuous.comp
        ((unitIntervalToStdSimplex1.continuous.comp continuous_snd).prod_mk continuous_fst))

/-- Canonical continuous inverse `GeomReal (suspSimpSet S) → Suspension (GeomReal S)`. -/
noncomputable def geomRealToSusp (S : SimpSet) (y₀ : GeomReal S) :
    C(GeomReal (suspSimpSet S), Suspension (GeomReal S)) where
  toFun := Quot.lift
    (fun p : (Σ k : (Σ n : ℕ, (suspSimpSet S).obj n), StdSimplex k.1) =>
      match p.1.2 with
      | Sum.inl false => Quot.mk (SuspRel (X := GeomReal S)) (y₀, 0)
      | Sum.inl true => Quot.mk (SuspRel (X := GeomReal S)) (y₀, 1)
      | Sum.inr ⟨⟨x, u⟩, _⟩ =>
          Quot.mk (SuspRel (X := GeomReal S))
            (Quot.mk (GeomRealRel S) ⟨⟨p.1.1, x⟩, p.2⟩,
             stdSimplex1ToUnitInterval (SimplexCategory.toTop.map u p.2)))
    (by
      intro a b hab
      cases hab with
      | glue α z w =>
        cases z with
        | inl b => cases b <;> rfl
        | inr q =>
          rcases q with ⟨⟨x, u⟩, _, _⟩
          dsimp only [suspSimpSet]
          have hmap : SimplexCategory.toTop.map (α ≫ u) w =
              SimplexCategory.toTop.map u (SimplexCategory.toTop.map α w) := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          by_cases h0 : α ≫ u = const0Hom _
          · rw [dif_pos h0]
            have ht : stdSimplex1ToUnitInterval (SimplexCategory.toTop.map u (SimplexCategory.toTop.map α w)) = 0 := by
              rw [← hmap, h0, toTop_const0Hom_coord1]
            rw [ht]; exact Quot.sound (SuspRel.zero _ _)
          · rw [dif_neg h0]
            by_cases h1 : α ≫ u = const1Hom _
            · rw [dif_pos h1]
              have ht : stdSimplex1ToUnitInterval (SimplexCategory.toTop.map u (SimplexCategory.toTop.map α w)) = 1 := by
                rw [← hmap, h1, toTop_const1Hom_coord1]
              rw [ht]; exact Quot.sound (SuspRel.one _ _)
            · rw [dif_neg h1]
              dsimp only
              rw [hmap]
              congr 1
              exact Prod.ext (Quot.sound (GeomRealRel.glue (S := S) α x w)) rfl)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    intro ⟨d, z⟩
    cases z with
    | inl b => cases b <;> exact continuous_const
    | inr q =>
      rcases q with ⟨⟨x, u⟩, _, _⟩
      exact continuous_quot_mk.comp
        ((continuous_quot_mk.comp
            (@continuous_sigmaMk (Σ n : ℕ, S.obj n) (fun k => StdSimplex k.1) _ ⟨d, x⟩)).prod_mk
          (stdSimplex1ToUnitInterval.continuous.comp (SimplexCategory.toTop.map u).continuous))

/-- Homeomorphism `GeomReal (suspSimpSet S) ≃ₜ Suspension (GeomReal S)` for any inhabited `|S|`. -/
noncomputable def suspSimpHomeo (S : SimpSet) (y₀ : GeomReal S) :
    GeomReal (suspSimpSet S) ≃ₜ Suspension (GeomReal S) where
  toFun := geomRealToSusp S y₀
  invFun := suspToGeomReal S
  left_inv z := by
    refine Quot.inductionOn z fun ⟨⟨d, s⟩, w⟩ => ?_
    cases s with
    | inl b =>
      cases b
      · dsimp only [geomRealToSusp, suspToGeomReal, ContinuousMap.coe_mk]
        rw [suspToGeomReal_zero_eq S y₀, suspSimp_pole_eq S false d w]
      · dsimp only [geomRealToSusp, suspToGeomReal, ContinuousMap.coe_mk]
        rw [suspToGeomReal_one_eq S y₀, suspSimp_pole_eq S true d w]
    | inr p =>
      rcases p with ⟨⟨x, u⟩, hu0, hu1⟩
      dsimp only [geomRealToSusp, suspToGeomReal, ContinuousMap.coe_mk]
      rw [unitIntervalToStdSimplex1_comp, geomRealSimpProd_left_inv 1 S x u w]
      change Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, (suspQuotSimp S).toFun d (x, u)⟩, w⟩ = _
      dsimp only [suspQuotSimp]; rw [dif_neg hu0, dif_neg hu1]
  right_inv q := by
    refine Quot.inductionOn q fun ⟨y, t⟩ => ?_
    have hcomp : ∀ z : GeomReal (simpProd S (stdSimpSet 1)),
        geomRealToSusp S y₀ (geomRealMap (suspQuotSimp S) z) =
          Quot.mk (SuspRel (X := GeomReal S))
            (geomRealMap (simpProj1 S (stdSimpSet 1)) z,
             stdSimplex1ToUnitInterval (stdSimpReal 1 (geomRealMap (simpProj2 S (stdSimpSet 1)) z))) := by
      intro z
      refine Quot.inductionOn z fun ⟨⟨d, ⟨x, u⟩⟩, w⟩ => ?_
      have hgm : geomRealMap (suspQuotSimp S)
          (Quot.mk (GeomRealRel (simpProd S (stdSimpSet 1))) ⟨⟨d, (x, u)⟩, w⟩) =
          Quot.mk (GeomRealRel (suspSimpSet S)) ⟨⟨d, (suspQuotSimp S).toFun d (x, u)⟩, w⟩ := rfl
      have hp1 : geomRealMap (simpProj1 S (stdSimpSet 1))
          (Quot.mk (GeomRealRel (simpProd S (stdSimpSet 1))) ⟨⟨d, (x, u)⟩, w⟩) =
          Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, w⟩ := rfl
      have hp2 : stdSimpReal 1 (geomRealMap (simpProj2 S (stdSimpSet 1))
          (Quot.mk (GeomRealRel (simpProd S (stdSimpSet 1))) ⟨⟨d, (x, u)⟩, w⟩)) =
          SimplexCategory.toTop.map u w := by
        have h' : geomRealMap (simpProj2 S (stdSimpSet 1))
            (Quot.mk (GeomRealRel (simpProd S (stdSimpSet 1))) ⟨⟨d, (x, u)⟩, w⟩) =
            Quot.mk (GeomRealRel (stdSimpSet 1)) ⟨⟨d, u⟩, w⟩ := rfl
        rw [h']; rfl
      rw [hgm, hp1, hp2]
      dsimp only [suspQuotSimp]
      by_cases hu0 : u = const0Hom d
      · rw [dif_pos hu0]; subst hu0
        dsimp only [geomRealToSusp, ContinuousMap.coe_mk]
        rw [toTop_const0Hom_coord1]; exact Quot.sound (SuspRel.zero _ _)
      · rw [dif_neg hu0]
        by_cases hu1 : u = const1Hom d
        · rw [dif_pos hu1]; subst hu1
          dsimp only [geomRealToSusp, ContinuousMap.coe_mk]
          rw [toTop_const1Hom_coord1]; exact Quot.sound (SuspRel.one _ _)
        · rw [dif_neg hu1]; rfl
    dsimp only [suspToGeomReal, ContinuousMap.coe_mk]
    rw [hcomp, geomRealSimpProd_proj1, geomRealSimpProd_proj2, stdSimplex1ToUnitInterval_comp]
  continuous_toFun := (geomRealToSusp S y₀).continuous
  continuous_invFun := (suspToGeomReal S).continuous

/-- Cohomological homotopy uniqueness for maps `Suspension (emSpace m) → emSpace q` (`q ≥ 1`). -/
theorem suspMapHomotopicOfCohom (ι : EMFundClasses) (m q : ℕ) (hq : 1 ≤ q)
    (f₁ f₂ : C(Suspension (emSpace m), emSpace q))
    (hcohom : cohomologyMap f₁ q (ι.ι q) = cohomologyMap f₂ q (ι.ι q)) :
    ContinuousMap.Homotopic f₁ f₂ := by
  obtain ⟨add, hzero, hcancel, hadd_cohom⟩ := emSpaceGroupOp ι q hq
  let e : GeomReal (suspSimpSet (emSimpSet m)) ≃ₜ Suspension (emSpace m) :=
    suspSimpHomeo (emSimpSet m) (emBasepoint m)
  let eC : C(GeomReal (suspSimpSet (emSimpSet m)), Suspension (emSpace m)) :=
    (e : C(GeomReal (suspSimpSet (emSimpSet m)), Suspension (emSpace m)))
  let diff : C(Suspension (emSpace m), emSpace q) := add.comp (f₁.prodMk f₂)
  have hdiff_zero : cohomologyMap (diff.comp eC) q (ι.ι q) = 0 := by
    rw [cohomologyMap_comp, LinearMap.comp_apply]
    have hdiff_cohom : cohomologyMap diff q (ι.ι q) = 0 := by
      change cohomologyMap (add.comp (f₁.prodMk f₂)) q (ι.ι q) = 0
      rw [cohomologyMap_comp, LinearMap.comp_apply, hadd_cohom, map_add]
      have h1 : cohomologyMap (f₁.prodMk f₂) q (cohomologyMap ContinuousMap.fst q (ι.ι q)) =
          cohomologyMap f₁ q (ι.ι q) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      have h2 : cohomologyMap (f₁.prodMk f₂) q (cohomologyMap ContinuousMap.snd q (ι.ι q)) =
          cohomologyMap f₂ q (ι.ι q) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      rw [h1, h2, hcohom]
      have htwo : ∀ x : SingCohomology (Suspension (emSpace m)) q, x + x = 0 := fun x => by
        rw [← two_smul (ZMod 2) x, (by decide : (2 : ZMod 2) = 0), zero_smul]
      exact htwo _
    rw [hdiff_cohom, map_zero]
  have hnull : ContinuousMap.Homotopic (diff.comp eC)
      (ContinuousMap.const (GeomReal (suspSimpSet (emSimpSet m))) (emBasepoint q)) :=
    emNullhomotopicOfZero ι q hq (suspSimpSet (emSimpSet m)) (diff.comp eC) hdiff_zero
  obtain ⟨H⟩ := hnull
  refine ⟨{
    toFun := fun p => add (H (p.1, e.symm p.2), f₂ p.2)
    continuous_toFun := add.continuous.comp
      ((H.continuous.comp (continuous_fst.prod_mk (e.symm.continuous.comp continuous_snd))).prod_mk
        (f₂.continuous.comp continuous_snd))
    map_zero_left := fun z => by
      change add (H (0, e.symm z), f₂ z) = f₁ z
      rw [H.apply_zero]
      change add (add (f₁ (e (e.symm z)), f₂ (e (e.symm z))), f₂ z) = f₁ z
      rw [e.apply_symm_apply, hcancel]
    map_one_left := fun z => by
      change add (H (1, e.symm z), f₂ z) = f₂ z
      rw [H.apply_one]
      exact hzero (f₂ z)
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SuspNullhom
