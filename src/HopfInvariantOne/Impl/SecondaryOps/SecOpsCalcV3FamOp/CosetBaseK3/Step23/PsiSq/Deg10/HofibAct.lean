import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic

/-!
# Principal Loop-Space Action and Lift-Difference Factorization for Homotopy Fibers

Provides the principal action `hofibAct : HomotopyFiber k (k b₀) × LoopSpace K (k b₀) → HomotopyFiber k (k b₀)`
and difference factorization for CW-complex maps `f₁, f₂ : GeomReal S_ss → HomotopyFiber k (k (emBasepoint m))`
whose base projections agree on `ι_m ∈ H^m(emSpace m; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.HofibAct

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

private lemma cohom_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (q : ℕ) : cohomologyMap f q = cohomologyMap g q :=
  Nonempty.elim h fun H =>
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H q

private lemma pathConcatFun_congr {K : Type} [TopologicalSpace K]
    {γ₁ γ₂ α₁ α₂ : C(unitInterval, K)} {h₁ : γ₁ 1 = α₁ 0} {h₂ : γ₂ 1 = α₂ 0}
    (hγ : γ₁ = γ₂) (hα : α₁ = α₂) : pathConcatFun γ₁ α₁ h₁ = pathConcatFun γ₂ α₂ h₂ := by
  subst hγ; subst hα; rfl

private def reparamLeftCoord (t u : unitInterval) : unitInterval :=
  ⟨max 0 ((u : ℝ) * (1 + (t : ℝ)) - (t : ℝ)),
    ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [u.2.1, u.2.2, t.2.1, t.2.2])⟩⟩

private lemma continuous_reparamLeftCoord :
    Continuous (fun p : unitInterval × unitInterval => reparamLeftCoord p.1 p.2) := by
  unfold reparamLeftCoord
  exact Continuous.subtype_mk (continuous_const.max
    (((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_subtype_val.comp continuous_fst))).sub
      (continuous_subtype_val.comp continuous_fst))) _

private def pathReparamLeft {K : Type} [TopologicalSpace K]
    (t : unitInterval) (γ : C(unitInterval, K)) : C(unitInterval, K) where
  toFun u := γ (reparamLeftCoord t u)
  continuous_toFun :=
    γ.continuous.comp (continuous_reparamLeftCoord.comp (continuous_const.prod_mk continuous_id))

private lemma pathReparamLeft_zero_val {K : Type} [TopologicalSpace K]
    (t : unitInterval) (γ : C(unitInterval, K)) : pathReparamLeft t γ 0 = γ 0 := by
  change γ (reparamLeftCoord t 0) = γ 0; congr 1; apply Subtype.ext
  change max (0 : ℝ) (0 * (1 + (t : ℝ)) - (t : ℝ)) = 0; rw [zero_mul, zero_sub, max_eq_left (by linarith [t.2.1])]

private lemma pathReparamLeft_one_val {K : Type} [TopologicalSpace K]
    (t : unitInterval) (γ : C(unitInterval, K)) : pathReparamLeft t γ 1 = γ 1 := by
  change γ (reparamLeftCoord t 1) = γ 1; congr 1; apply Subtype.ext
  change max (0 : ℝ) (1 * (1 + (t : ℝ)) - (t : ℝ)) = 1; rw [show (1 : ℝ) * (1 + (t : ℝ)) - (t : ℝ) = 1 by ring, max_eq_right zero_le_one]

private lemma pathReparamLeft_at_zero {K : Type} [TopologicalSpace K]
    (γ : C(unitInterval, K)) : pathReparamLeft 0 γ = γ := by
  ext u; change γ (reparamLeftCoord 0 u) = γ u; congr 1; apply Subtype.ext
  change max (0 : ℝ) ((u : ℝ) * (1 + 0) - 0) = (u : ℝ); rw [add_zero, mul_one, sub_zero, max_eq_right u.2.1]

private lemma pathReparamLeft_at_one {K : Type} [TopologicalSpace K]
    (γ : C(unitInterval, K)) :
    pathReparamLeft 1 γ = pathConcatFun (ContinuousMap.const unitInterval (γ 0)) γ rfl := by
  ext u; change γ (reparamLeftCoord 1 u) = if (u : ℝ) ≤ 1 / 2 then γ 0 else γ (rightHalfCoord u)
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · rw [if_pos hu]; congr 1; apply Subtype.ext
    change max (0 : ℝ) ((u : ℝ) * (1 + 1) - 1) = 0; exact max_eq_left (by linarith)
  · rw [if_neg hu]; congr 1; apply Subtype.ext
    change max (0 : ℝ) ((u : ℝ) * (1 + 1) - 1) = max 0 (2 * (u : ℝ) - 1); ring_nf

private lemma continuous_pathReparamLeft {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (τ : Z → unitInterval) (γ : Z → C(unitInterval, K))
    (hτ : Continuous τ) (hγ : Continuous γ) :
    Continuous (fun z => pathReparamLeft (τ z) (γ z)) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.comp ((hγ.comp continuous_fst).prod_mk
      (continuous_reparamLeftCoord.comp ((hτ.comp continuous_fst).prod_mk continuous_snd))))

private def tailCoord (t u : unitInterval) : unitInterval :=
  ⟨(t : ℝ) + (1 - (t : ℝ)) * (u : ℝ), by constructor <;> nlinarith [t.2.1, t.2.2, u.2.1, u.2.2]⟩

private lemma continuous_tailCoord :
    Continuous (fun p : unitInterval × unitInterval => tailCoord p.1 p.2) := by
  unfold tailCoord
  exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))) _

private def pathTail {K : Type} [TopologicalSpace K]
    (t : unitInterval) (γ : C(unitInterval, K)) : C(unitInterval, K) where
  toFun u := γ (tailCoord t u)
  continuous_toFun :=
    γ.continuous.comp (continuous_tailCoord.comp (continuous_const.prod_mk continuous_id))

private lemma pathTail_zero_val {K : Type} [TopologicalSpace K] (t : unitInterval) (γ : C(unitInterval, K)) :
    pathTail t γ 0 = γ t := by change γ (tailCoord t 0) = γ t; congr 1; apply Subtype.ext; change (t : ℝ) + (1 - (t : ℝ)) * 0 = (t : ℝ); ring
private lemma pathTail_one_val {K : Type} [TopologicalSpace K] (t : unitInterval) (γ : C(unitInterval, K)) :
    pathTail t γ 1 = γ 1 := by change γ (tailCoord t 1) = γ 1; congr 1; apply Subtype.ext; change (t : ℝ) + (1 - (t : ℝ)) * 1 = 1; ring
private lemma pathTail_at_zero {K : Type} [TopologicalSpace K] (γ : C(unitInterval, K)) :
    pathTail 0 γ = γ := by ext u; change γ (tailCoord 0 u) = γ u; congr 1; apply Subtype.ext; change (0 : ℝ) + (1 - 0) * (u : ℝ) = (u : ℝ); ring
private lemma pathTail_at_one {K : Type} [TopologicalSpace K] (γ : C(unitInterval, K)) :
    pathTail 1 γ = ContinuousMap.const unitInterval (γ 1) := by ext u; change γ (tailCoord 1 u) = γ 1; congr 1; apply Subtype.ext; change (1 : ℝ) + (1 - 1) * (u : ℝ) = 1; ring

private lemma continuous_pathTail {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (τ : Z → unitInterval) (γ : Z → C(unitInterval, K))
    (hτ : Continuous τ) (hγ : Continuous γ) :
    Continuous (fun z => pathTail (τ z) (γ z)) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.comp ((hγ.comp continuous_fst).prod_mk
      (continuous_tailCoord.comp ((hτ.comp continuous_fst).prod_mk continuous_snd))))

noncomputable def hofibAct {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) :
    C(HomotopyFiber k (k b₀) × Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀), HomotopyFiber k (k b₀)) where
  toFun p :=
    ⟨(p.1.1.1, pathConcatFun p.2.1 p.1.1.2 (p.2.2.2.trans p.1.2.1.symm)),
      by rw [pathConcatFun_zero]; exact p.2.2.1,
      by rw [pathConcatFun_one]; exact p.1.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) ?_) _
    exact continuous_pathConcatFun
      (fun p : HomotopyFiber k (k b₀) × Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀) => p.2.1)
      (fun p : HomotopyFiber k (k b₀) × Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀) => p.1.1.2)
      (continuous_subtype_val.comp continuous_snd)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      (fun p => p.2.2.2.trans p.1.2.1.symm)

lemma hofibAct_inl_cohom {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) (q : ℕ) (x : SingCohomology (HomotopyFiber k (k b₀)) q) :
    cohomologyMap ((hofibAct k b₀).comp (prodInl (loopBasepoint (k b₀)))) q x = x := by
  have hhom : (ContinuousMap.id (HomotopyFiber k (k b₀))).Homotopic
      ((hofibAct k b₀).comp (prodInl (loopBasepoint (k b₀)))) := ⟨{
    toFun := fun p => ⟨(p.2.1.1, pathReparamLeft p.1 p.2.1.2),
      by rw [pathReparamLeft_zero_val]; exact p.2.2.1,
      by rw [pathReparamLeft_one_val]; exact p.2.2.2⟩
    continuous_toFun := Continuous.subtype_mk (Continuous.prod_mk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_pathReparamLeft (fun p : unitInterval × HomotopyFiber k (k b₀) => p.1)
        (fun p : unitInterval × HomotopyFiber k (k b₀) => p.2.1.2)
        continuous_fst (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _
    map_zero_left := fun e => Subtype.ext (Prod.ext rfl (pathReparamLeft_at_zero e.1.2))
    map_one_left := fun e => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [hofibAct, prodInl, loopBasepoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [pathReparamLeft_at_one e.1.2]; exact pathConcatFun_congr (by ext u; exact e.2.1) rfl }⟩
  rw [← cohom_homotopic hhom q, cohomologyMap_id]; rfl

lemma hofibAct_inr_cohom {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) (q : ℕ) (x : SingCohomology (HomotopyFiber k (k b₀)) q) :
    cohomologyMap ((hofibAct k b₀).comp (prodInr (hofibBasepoint k b₀))) q x =
      cohomologyMap (homotopyFiberIncl k b₀) q x := by
  have hhom : (homotopyFiberIncl k b₀).Homotopic
      ((hofibAct k b₀).comp (prodInr (hofibBasepoint k b₀))) := ⟨{
    toFun := fun p => ⟨(b₀, pathReparam p.1 p.2.1),
      by rw [pathReparam_zero_val]; exact p.2.2.1,
      by rw [pathReparam_one_val]; exact p.2.2.2⟩
    continuous_toFun := Continuous.subtype_mk (Continuous.prod_mk continuous_const
      (continuous_pathReparam (fun p : unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀) => p.1)
        (fun p : unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀) => p.2.1)
        continuous_fst (continuous_subtype_val.comp continuous_snd))) _
    map_zero_left := fun ω => Subtype.ext (Prod.ext rfl (pathReparam_at_zero ω.1))
    map_one_left := fun ω => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [hofibAct, prodInr, hofibBasepoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [pathReparam_at_one ω.1]; exact pathConcatFun_congr rfl (by ext u; exact ω.2.2) }⟩
  rw [← cohom_homotopic hhom q]

private lemma hofib_diff_factor {X B K : Type}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) (f₁ f₂ : C(X, HomotopyFiber k (k b₀)))
    (H : C(unitInterval × X, B))
    (hH0 : ∀ x, H (0, x) = (f₂ x).1.1) (hH1 : ∀ x, H (1, x) = (f₁ x).1.1) :
    ∃ δ : C(X, Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀)),
      f₂.Homotopic ((hofibAct k b₀).comp (f₁.prodMk δ)) := by
  let b₁ : X → B := fun x => (f₁ x).1.1
  let γ₁ : X → C(unitInterval, K) := fun x => (f₁ x).1.2
  let b₂ : X → B := fun x => (f₂ x).1.1
  let γ₂ : X → C(unitInterval, K) := fun x => (f₂ x).1.2
  have hb₁ : Continuous b₁ := continuous_fst.comp (continuous_subtype_val.comp f₁.continuous)
  have hγ₁ : Continuous γ₁ := continuous_snd.comp (continuous_subtype_val.comp f₁.continuous)
  have hb₂ : Continuous b₂ := continuous_fst.comp (continuous_subtype_val.comp f₂.continuous)
  have hγ₂ : Continuous γ₂ := continuous_snd.comp (continuous_subtype_val.comp f₂.continuous)
  let α : X → C(unitInterval, K) := fun x =>
    ⟨fun u => k (H (u, x)), k.continuous.comp (H.continuous.comp (continuous_id.prod_mk continuous_const))⟩
  have hα : Continuous α := ContinuousMap.continuous_of_continuous_uncurry _
    (k.continuous.comp (H.continuous.comp (continuous_snd.prod_mk continuous_fst)))
  have hγα : ∀ x, γ₂ x 1 = α x 0 := fun x => (f₂ x).2.2.trans (congrArg k (hH0 x).symm)
  have hα1 : ∀ x, α x 1 = k (b₁ x) := fun x => congrArg k (hH1 x)
  let q0 : X → C(unitInterval, K) := fun x => pathConcatFun (γ₂ x) (α x) (hγα x)
  have hq0 : Continuous q0 := continuous_pathConcatFun γ₂ α hγ₂ hα hγα
  have hq0_0 : ∀ x, q0 x 0 = k b₀ := fun x => by rw [pathConcatFun_zero]; exact (f₂ x).2.1
  have hq0_1 : ∀ x, q0 x 1 = k (b₁ x) := fun x => by rw [pathConcatFun_one]; exact hα1 x
  let δ : C(X, Specs.SecOpsCosetModelSplit.LoopSpace K (k b₀)) := ⟨fun x =>
    ⟨pathConcatFun (q0 x) (pathRev (γ₁ x))
        ((hq0_1 x).trans ((f₁ x).2.2.symm.trans (pathRev_zero (γ₁ x)).symm)),
      by rw [pathConcatFun_zero]; exact hq0_0 x,
      by rw [pathConcatFun_one, pathRev_one]; exact (f₁ x).2.1⟩,
    Continuous.subtype_mk (continuous_pathConcatFun q0 (fun x => pathRev (γ₁ x))
      hq0 (continuous_pathRev γ₁ hγ₁) _) _⟩
  let m0 : C(X, HomotopyFiber k (k b₀)) := ⟨fun x =>
    ⟨(b₂ x, pathConcatFun (γ₂ x) (ContinuousMap.const unitInterval (k (b₂ x))) (f₂ x).2.2),
      by rw [pathConcatFun_zero]; exact (f₂ x).2.1, by rw [pathConcatFun_one]; rfl⟩,
    Continuous.subtype_mk (hb₂.prod_mk (continuous_pathConcatFun γ₂
      (fun x => ContinuousMap.const unitInterval (k (b₂ x))) hγ₂
      (ContinuousMap.continuous_of_continuous_uncurry _ (k.continuous.comp (hb₂.comp continuous_fst))) _)) _⟩
  let m1 : C(X, HomotopyFiber k (k b₀)) :=
    ⟨fun x => ⟨(b₁ x, q0 x), hq0_0 x, hq0_1 x⟩, Continuous.subtype_mk (hb₁.prod_mk hq0) _⟩
  let m2 : C(X, HomotopyFiber k (k b₀)) := ⟨fun x =>
    ⟨(b₁ x, pathConcatFun (q0 x) (ContinuousMap.const unitInterval (k (b₁ x))) (hq0_1 x)),
      by rw [pathConcatFun_zero]; exact hq0_0 x, by rw [pathConcatFun_one]; rfl⟩,
    Continuous.subtype_mk (hb₁.prod_mk (continuous_pathConcatFun q0
      (fun x => ContinuousMap.const unitInterval (k (b₁ x))) hq0
      (ContinuousMap.continuous_of_continuous_uncurry _ (k.continuous.comp (hb₁.comp continuous_fst))) _)) _⟩
  let m3 : C(X, HomotopyFiber k (k b₀)) := ⟨fun x =>
    ⟨(b₁ x, pathConcatFun (m2 x).1.2 (ContinuousMap.const unitInterval (k (b₁ x))) (m2 x).2.2),
      by rw [pathConcatFun_zero]; exact (m2 x).2.1, by rw [pathConcatFun_one]; rfl⟩,
    Continuous.subtype_mk (hb₁.prod_mk (continuous_pathConcatFun (fun x => (m2 x).1.2)
      (fun x => ContinuousMap.const unitInterval (k (b₁ x)))
      (continuous_snd.comp (continuous_subtype_val.comp m2.continuous))
      (ContinuousMap.continuous_of_continuous_uncurry _ (k.continuous.comp (hb₁.comp continuous_fst))) _)) _⟩
  have hm0 : f₂.Homotopic m0 := ⟨{
    toFun := fun p => ⟨(b₂ p.2, pathReparam p.1 (γ₂ p.2)),
      by rw [pathReparam_zero_val]; exact (f₂ p.2).2.1,
      by rw [pathReparam_one_val]; exact (f₂ p.2).2.2⟩
    continuous_toFun := Continuous.subtype_mk ((hb₂.comp continuous_snd).prod_mk
      (continuous_pathReparam (fun p : unitInterval × X => p.1) (fun p : unitInterval × X => γ₂ p.2)
        continuous_fst (hγ₂.comp continuous_snd))) _
    map_zero_left := fun x => Subtype.ext (Prod.ext rfl (pathReparam_at_zero (γ₂ x)))
    map_one_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [m0, ContinuousMap.coe_mk]; rw [pathReparam_at_one (γ₂ x)]
      exact pathConcatFun_congr rfl (by ext u; exact (f₂ x).2.2) }⟩
  have hm1 : m0.Homotopic m1 := ⟨{
    toFun := fun p => ⟨(H p, pathConcatFun (γ₂ p.2) (pathTrunc p.1 (α p.2))
        ((hγα p.2).trans (pathTrunc_zero_val p.1 (α p.2)).symm)),
      by rw [pathConcatFun_zero]; exact (f₂ p.2).2.1,
      by rw [pathConcatFun_one, pathTrunc_one_val]; rfl⟩
    continuous_toFun := Continuous.subtype_mk (H.continuous.prod_mk
      (continuous_pathConcatFun (fun p : unitInterval × X => γ₂ p.2)
        (fun p : unitInterval × X => pathTrunc p.1 (α p.2)) (hγ₂.comp continuous_snd)
        (continuous_pathTrunc (fun p : unitInterval × X => p.1) (fun p : unitInterval × X => α p.2)
          continuous_fst (hα.comp continuous_snd)) _)) _
    map_zero_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · exact hH0 x
      dsimp only [m0, ContinuousMap.coe_mk]
      exact pathConcatFun_congr rfl (by rw [pathTrunc_at_zero]; ext u; exact congrArg k (hH0 x))
    map_one_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · exact hH1 x
      dsimp only [m1, q0, ContinuousMap.coe_mk]
      exact pathConcatFun_congr rfl (pathTrunc_at_one (α x)) }⟩
  have hm2 : m1.Homotopic m2 := ⟨{
    toFun := fun p => ⟨(b₁ p.2, pathReparam p.1 (q0 p.2)),
      by rw [pathReparam_zero_val]; exact hq0_0 p.2, by rw [pathReparam_one_val]; exact hq0_1 p.2⟩
    continuous_toFun := Continuous.subtype_mk ((hb₁.comp continuous_snd).prod_mk
      (continuous_pathReparam (fun p : unitInterval × X => p.1) (fun p : unitInterval × X => q0 p.2)
        continuous_fst (hq0.comp continuous_snd))) _
    map_zero_left := fun x => Subtype.ext (Prod.ext rfl (pathReparam_at_zero (q0 x)))
    map_one_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [m2, ContinuousMap.coe_mk]; rw [pathReparam_at_one (q0 x)]
      exact pathConcatFun_congr rfl (by ext u; exact hq0_1 x) }⟩
  have hm3 : m2.Homotopic m3 := ⟨{
    toFun := fun p => ⟨(b₁ p.2, pathReparam p.1 (m2 p.2).1.2),
      by rw [pathReparam_zero_val]; exact (m2 p.2).2.1, by rw [pathReparam_one_val]; exact (m2 p.2).2.2⟩
    continuous_toFun := Continuous.subtype_mk ((hb₁.comp continuous_snd).prod_mk
      (continuous_pathReparam (fun p : unitInterval × X => p.1) (fun p : unitInterval × X => (m2 p.2).1.2)
        continuous_fst ((continuous_snd.comp (continuous_subtype_val.comp m2.continuous)).comp continuous_snd))) _
    map_zero_left := fun x => Subtype.ext (Prod.ext rfl (pathReparam_at_zero (m2 x).1.2))
    map_one_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [m3, ContinuousMap.coe_mk]; rw [pathReparam_at_one (m2 x).1.2]
      exact pathConcatFun_congr rfl (by ext u; exact (m2 x).2.2) }⟩
  have hm4 : ((hofibAct k b₀).comp (f₁.prodMk δ)).Homotopic m3 := ⟨{
    toFun := fun p => ⟨(b₁ p.2,
        pathConcatFun
          (pathConcatFun (q0 p.2) (pathRev (pathTail p.1 (γ₁ p.2)))
            ((hq0_1 p.2).trans ((f₁ p.2).2.2.symm.trans
              ((pathTail_one_val p.1 (γ₁ p.2)).symm.trans (pathRev_zero (pathTail p.1 (γ₁ p.2))).symm))))
          (pathTail p.1 (γ₁ p.2)) (by rw [pathConcatFun_one, pathRev_one])),
      by rw [pathConcatFun_zero, pathConcatFun_zero]; exact hq0_0 p.2,
      by rw [pathConcatFun_one]; exact (pathTail_one_val p.1 (γ₁ p.2)).trans (f₁ p.2).2.2⟩
    continuous_toFun := by
      have htail : Continuous (fun p : unitInterval × X => pathTail p.1 (γ₁ p.2)) :=
        continuous_pathTail (fun p : unitInterval × X => p.1) (fun p : unitInterval × X => γ₁ p.2)
          continuous_fst (hγ₁.comp continuous_snd)
      exact Continuous.subtype_mk ((hb₁.comp continuous_snd).prod_mk (continuous_pathConcatFun
        (fun p : unitInterval × X => pathConcatFun (q0 p.2) (pathRev (pathTail p.1 (γ₁ p.2))) _)
        (fun p : unitInterval × X => pathTail p.1 (γ₁ p.2))
        (continuous_pathConcatFun (fun p : unitInterval × X => q0 p.2)
          (fun p : unitInterval × X => pathRev (pathTail p.1 (γ₁ p.2)))
          (hq0.comp continuous_snd) (continuous_pathRev _ htail) _) htail _)) _
    map_zero_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [hofibAct, δ, ContinuousMap.comp_apply, ContinuousMap.prodMk, ContinuousMap.coe_mk]
      exact pathConcatFun_congr
        (pathConcatFun_congr rfl (congrArg pathRev (pathTail_at_zero (γ₁ x)))) (pathTail_at_zero (γ₁ x))
    map_one_left := fun x => by
      apply Subtype.ext; apply Prod.ext; · rfl
      dsimp only [m3, m2, ContinuousMap.coe_mk]
      exact pathConcatFun_congr
        (pathConcatFun_congr rfl (by rw [pathTail_at_one]; ext u; exact (f₁ x).2.2))
        (by rw [pathTail_at_one]; ext u; exact (f₁ x).2.2) }⟩
  exact ⟨δ, hm0.trans (hm1.trans (hm2.trans (hm3.trans hm4.symm)))⟩

/-- Lift-difference factorization on `GeomReal S_ss` for any `k : emSpace m → K` (`m ≥ 1`). -/
theorem em_hofib_diff_factor {K : Type} [TopologicalSpace K] (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m) (k : C(emSpace m, K)) (S_ss : SimpSet)
    (f₁ f₂ : C(GeomReal S_ss, HomotopyFiber k (k (emBasepoint m))))
    (hEq : cohomologyMap ((homotopyFiberProj k (k (emBasepoint m))).comp f₁) m (ι.ι m) =
           cohomologyMap ((homotopyFiberProj k (k (emBasepoint m))).comp f₂) m (ι.ι m)) :
    ∃ δ : C(GeomReal S_ss, Specs.SecOpsCosetModelSplit.LoopSpace K (k (emBasepoint m))),
      ∀ (q : ℕ) (x : SingCohomology (HomotopyFiber k (k (emBasepoint m))) q),
        cohomologyMap f₂ q x = cohomologyMap ((hofibAct k (emBasepoint m)).comp (f₁.prodMk δ)) q x := by
  obtain ⟨add, hId, hInv, hAdd⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic.emSpaceGroupOp
      ι m hm
  let p₁ := (homotopyFiberProj k (k (emBasepoint m))).comp f₁
  let p₂ := (homotopyFiberProj k (k (emBasepoint m))).comp f₂
  have hDiffZero : cohomologyMap (add.comp (p₂.prodMk p₁)) m (ι.ι m) = 0 := by
    rw [cohomologyMap_comp, LinearMap.comp_apply, hAdd, map_add]
    have h1 : cohomologyMap (p₂.prodMk p₁) m (cohomologyMap ContinuousMap.fst m (ι.ι m)) =
        cohomologyMap p₂ m (ι.ι m) := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    have h2 : cohomologyMap (p₂.prodMk p₁) m (cohomologyMap ContinuousMap.snd m (ι.ι m)) =
        cohomologyMap p₁ m (ι.ι m) := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [h1, h2, ← hEq]
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← one_smul (ZMod 2) (cohomologyMap p₁ m (ι.ι m)), ← add_smul, htwo, zero_smul]
  obtain ⟨H0⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
      ι m hm S_ss (add.comp (p₂.prodMk p₁)) hDiffZero
  let H : C(unitInterval × GeomReal S_ss, emSpace m) :=
    ⟨fun p => add (H0 p, p₁ p.2),
      add.continuous.comp (H0.continuous.prod_mk (p₁.continuous.comp continuous_snd))⟩
  have hH0 : ∀ x, H (0, x) = (f₂ x).1.1 := fun x => by
    change add (H0 (0, x), p₁ x) = p₂ x; rw [H0.apply_zero]; exact hInv (p₂ x) (p₁ x)
  have hH1 : ∀ x, H (1, x) = (f₁ x).1.1 := fun x => by
    change add (H0 (1, x), p₁ x) = p₁ x; rw [H0.apply_one]; exact hId (p₁ x)
  obtain ⟨δ, hHom⟩ := hofib_diff_factor k (emBasepoint m) f₁ f₂ H hH0 hH1
  exact ⟨δ, fun q x => by rw [cohom_homotopic hHom q]⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.HofibAct
