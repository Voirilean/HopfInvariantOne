import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EMSpan
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.HofibAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity

/-!
# Lift-Difference Formula on Two-Stage `K(ℤ₂, m)` Fiber in Degree `m + 2`

Generalizes `Deg10.FiberDiff` from `m = 8` to any `m ≥ 4`: for a two-stage Postnikov space
`E = HomotopyFiber k₁ (k₁ (emBasepoint m))` over `emSpace m` with target
`∀ j : Fin 2, emSpace (m + 2 ^ j.1)`, any two lifts `f₁, f₂ : GeomReal S_ss → E` whose base
projections agree on `ι_m` differ on every class `w ∈ H^{m + 2}(E; ℤ₂)` by
`Sq^2 u_m + Sq^1 u_{m+1}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.FiberDiff

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EMSpan
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.HofibAct

abbrev TargetProd2 (m : ℕ) : Type :=
  ∀ j : Fin 2, emSpace (m + 2 ^ j.1)

private lemma cohomologyCast_cancel {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h₁ : a = b) (h₂ : b = a) (u : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ u) = u := by
  subst h₁; rfl

private lemma evalSuspLoop_sq_comm (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    {K : Type} [TopologicalSpace K] (b₀ : K) (k q : ℕ) (hq : 1 ≤ q)
    (z : SingCohomology K (q + 1)) :
    S.sq k q (evalSuspLoop S σ b₀ q hq z) =
      evalSuspLoop S σ b₀ (q + k) (by omega)
        (cohomologyCast (by omega : q + 1 + k = q + k + 1) (S.sq k (q + 1) z)) := by
  let y := evalSuspLoop S σ b₀ q hq z
  apply (σ.susp (q + k) (by omega)).injective
  have hcast_eq :
      cohomologyCast (by omega : q + k + 1 = q + 1 + k) (σ.susp (q + k) (by omega) (S.sq k q y)) =
      cohomologyCast (by omega : q + k + 1 = q + 1 + k)
        (σ.susp (q + k) (by omega)
          (evalSuspLoop S σ b₀ (q + k) (by omega)
            (cohomologyCast (by omega : q + 1 + k = q + k + 1) (S.sq k (q + 1) z)))) := by
    rw [hσ.props.susp_sq k q hq y]
    change S.sq k (q + 1) (σ.susp q hq ((σ.susp q hq).symm (cohomologyMap (evalLoop K b₀) (q + 1) z))) = _
    rw [(σ.susp q hq).apply_symm_apply]
    change _ = cohomologyCast (by omega : q + k + 1 = q + 1 + k)
      (σ.susp (q + k) (by omega) ((σ.susp (q + k) (by omega)).symm
        (cohomologyMap (evalLoop K b₀) (q + k + 1)
          (cohomologyCast (by omega : q + 1 + k = q + k + 1) (S.sq k (q + 1) z)))))
    rw [(σ.susp (q + k) (by omega)).apply_symm_apply]
    have hnat_cast : ∀ {a b : ℕ} (h : a = b) (u : SingCohomology K a),
        cohomologyMap (evalLoop K b₀) b (cohomologyCast h u) =
          cohomologyCast h (cohomologyMap (evalLoop K b₀) a u) := by
      intro a b h u; subst h; rfl
    rw [hnat_cast, cohomologyCast_cancel, ← hS.natural k (evalLoop K b₀) (q + 1) z]
  have hback := congrArg (cohomologyCast (by omega : q + 1 + k = q + k + 1)) hcast_eq
  rw [cohomologyCast_cancel, cohomologyCast_cancel] at hback
  exact hback

private lemma loopSpace_em_plus1_deg_plus2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (m : ℕ) (hm : 4 ≤ m) (b₀ : emSpace (m + 1)) {Y : Type} [TopologicalSpace Y]
    (δ : C(Y, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (m + 1)) b₀))
    (y : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (m + 1)) b₀) (m + 2)) :
    ∃ u : SingCohomology Y m, cohomologyMap δ (m + 2) y = S.sq 2 m u := by
  have hK : IsNConnected m (emSpace (m + 1)) := isNConnected_emSpace (m + 1) (by omega)
  have hbij := evalSuspLoop_bijective S σ hS hσ m (by omega) hK b₀ (q := m + 2) (by omega) (by omega)
  obtain ⟨z, rfl⟩ := hbij.2 y
  rcases emSpace_deg_plus2_span hS hσ ι hCP (m + 1) (by omega) z with rfl | rfl
  · refine ⟨0, ?_⟩; simp
  · refine ⟨cohomologyMap δ m (evalSuspLoop S σ b₀ m (by omega) (ι.ι (m + 1))), ?_⟩
    rw [hS.natural 2 δ m, evalSuspLoop_sq_comm S σ hS hσ b₀ 2 m (by omega) (ι.ι (m + 1))]
    rfl

private lemma loopSpace_em_plus2_deg_plus2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (m : ℕ) (hm : 4 ≤ m) (b₀ : emSpace (m + 2)) {Y : Type} [TopologicalSpace Y]
    (δ : C(Y, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (m + 2)) b₀))
    (y : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (m + 2)) b₀) (m + 2)) :
    ∃ u : SingCohomology Y (m + 1), cohomologyMap δ (m + 2) y = S.sq 1 (m + 1) u := by
  have hK : IsNConnected (m + 1) (emSpace (m + 2)) := isNConnected_emSpace (m + 2) (by omega)
  have hbij := evalSuspLoop_bijective S σ hS hσ (m + 1) (by omega) hK b₀ (q := m + 2) (by omega) (by omega)
  obtain ⟨z, rfl⟩ := hbij.2 y
  rcases emSpace_deg_plus1_span hS hσ ι (m + 2) (by omega) z with rfl | rfl
  · refine ⟨0, ?_⟩; simp
  · refine ⟨cohomologyMap δ (m + 1) (evalSuspLoop S σ b₀ (m + 1) (by omega) (ι.ι (m + 2))), ?_⟩
    rw [hS.natural 1 δ (m + 1), evalSuspLoop_sq_comm S σ hS hσ b₀ 1 (m + 1) (by omega) (ι.ι (m + 2))]
    rfl

private lemma loopSpace_targetProd2_pullback (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (m : ℕ) (hm : 4 ≤ m) (b₀ : TargetProd2 m) {Y : Type} [TopologicalSpace Y]
    (δ : C(Y, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) b₀))
    (y : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) b₀) (m + 2)) :
    ∃ (u₀ : SingCohomology Y m) (u₁ : SingCohomology Y (m + 1)),
      cohomologyMap δ (m + 2) y = S.sq 2 m u₀ + S.sq 1 (m + 1) u₁ := by
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let F0 := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (m + 1)) (b₀ i0)
  let F1 := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (m + 2)) (b₀ i1)
  let f0 : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) b₀ →
      C(unitInterval, emSpace (m + 1)) :=
    fun ω => ⟨fun t => ω.1 t i0, (continuous_apply i0).comp ω.1.continuous⟩
  let f1 : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) b₀ →
      C(unitInterval, emSpace (m + 2)) :=
    fun ω => ⟨fun t => ω.1 t i1, (continuous_apply i1).comp ω.1.continuous⟩
  let toProd : C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) b₀, F0 × F1) :=
    ⟨fun ω => (⟨f0 ω, congrFun ω.2.1 i0, congrFun ω.2.2 i0⟩,
               ⟨f1 ω, congrFun ω.2.1 i1, congrFun ω.2.2 i1⟩),
     (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry f0
       ((continuous_apply i0).comp
         (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))) _).prod_mk
     (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry f1
       ((continuous_apply i1).comp
         (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))) _)⟩
  let ofProd : C(F0 × F1, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) b₀) :=
    ⟨fun p =>
      ⟨⟨fun t r => if hr : r.1 = 0 then cast (congrArg emSpace (by rw [hr]; rfl)) (p.1.1 t)
                    else cast (congrArg emSpace (by have hr' : r.1 = 1 := (by omega); rw [hr']; rfl)) (p.2.1 t),
        continuous_pi fun r => by
          by_cases hr : r.1 = 0
          · cases r with | mk rv hrv => dsimp only at hr; subst hr; exact p.1.1.continuous
          · have hr1 : r.1 = 1 := by omega
            cases r with | mk rv hrv => dsimp only at hr1; subst hr1; exact p.2.1.continuous⟩,
       funext fun r => by
         by_cases hr : r.1 = 0
         · cases r with | mk rv hrv => dsimp only at hr; subst hr; exact p.1.2.1
         · have hr1 : r.1 = 1 := by omega
           cases r with | mk rv hrv => dsimp only at hr1; subst hr1; exact p.2.2.1,
       funext fun r => by
         by_cases hr : r.1 = 0
         · cases r with | mk rv hrv => dsimp only at hr; subst hr; exact p.1.2.2
         · have hr1 : r.1 = 1 := by omega
           cases r with | mk rv hrv => dsimp only at hr1; subst hr1; exact p.2.2.2⟩,
     Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _
       (continuous_pi fun r => by
         by_cases hr : r.1 = 0
         · cases r with | mk rv hrv =>
             dsimp only at hr; subst hr
             exact continuous_eval.comp
               ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)
         · have hr1 : r.1 = 1 := by omega
           cases r with | mk rv hrv =>
             dsimp only at hr1; subst hr1
             exact continuous_eval.comp
               ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))) _⟩
  have hcomp : ofProd.comp toProd = ContinuousMap.id _ := by
    ext ω : 1; apply Subtype.ext; ext t r
    by_cases hr : r.1 = 0
    · cases r with | mk rv hrv => dsimp only at hr; subst hr; rfl
    · have hr1 : r.1 = 1 := by omega
      cases r with | mk rv hrv => dsimp only at hr1; subst hr1; rfl
  have hF0 : IsNConnected (m - 1) F0 := by
    have h := isNConnected_loopSpace (by omega) (isNConnected_emSpace (m + 1) (by omega)) (b₀ i0)
    exact isNConnected_mono (by omega) h
  have hF1 : IsNConnected (m - 1) F1 := by
    have h := isNConnected_loopSpace (by omega) (isNConnected_emSpace (m + 2) (by omega)) (b₀ i1)
    exact isNConnected_mono (by omega) h
  have hsplit := prodCohomSplit_of_isNConnected (n := m - 1) (by omega) hF0 hF1
    (loopBasepoint (b₀ i0)) (loopBasepoint (b₀ i1)) (q := m + 2) (by omega) (by omega)
    (cohomologyMap ofProd (m + 2) y)
  let y0 := cohomologyMap (prodInl (loopBasepoint (b₀ i1))) (m + 2) (cohomologyMap ofProd (m + 2) y)
  let y1 := cohomologyMap (prodInr (loopBasepoint (b₀ i0))) (m + 2) (cohomologyMap ofProd (m + 2) y)
  obtain ⟨u₀, hu₀⟩ := loopSpace_em_plus1_deg_plus2 S σ hS hσ ι hCP m hm (b₀ i0)
    ((ContinuousMap.fst.comp toProd).comp δ) y0
  obtain ⟨u₁, hu₁⟩ := loopSpace_em_plus2_deg_plus2 S σ hS hσ ι m hm (b₀ i1)
    ((ContinuousMap.snd.comp toProd).comp δ) y1
  refine ⟨u₀, u₁, ?_⟩
  have hy : cohomologyMap δ (m + 2) y =
      cohomologyMap (toProd.comp δ) (m + 2) (cohomologyMap ofProd (m + 2) y) := by
    have hδ' : ofProd.comp (toProd.comp δ) = δ := by rw [← ContinuousMap.comp_assoc, hcomp]; rfl
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hδ']
  rw [hy, hsplit, map_add]
  have h1eq : cohomologyMap (toProd.comp δ) (m + 2) (cohomologyMap ContinuousMap.fst (m + 2) y0) =
      cohomologyMap ((ContinuousMap.fst.comp toProd).comp δ) (m + 2) y0 := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  have h2eq : cohomologyMap (toProd.comp δ) (m + 2) (cohomologyMap ContinuousMap.snd (m + 2) y1) =
      cohomologyMap ((ContinuousMap.snd.comp toProd).comp δ) (m + 2) y1 := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  change cohomologyMap (toProd.comp δ) (m + 2) (cohomologyMap ContinuousMap.fst (m + 2) y0) +
    cohomologyMap (toProd.comp δ) (m + 2) (cohomologyMap ContinuousMap.snd (m + 2) y1) = _
  rw [h1eq, h2eq, hu₀, hu₁]

/-- Main lift-difference lemma on `HomotopyFiber k₁ _` in degree `m + 2` for any `m ≥ 4`. -/
theorem twoStage_lift_diff_deg_plus2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (m : ℕ) (hm : 4 ≤ m) (k₁ : C(emSpace m, TargetProd2 m))
    (S_ss : SimpSet)
    (f₁ f₂ : C(GeomReal S_ss, HomotopyFiber k₁ (k₁ (emBasepoint m))))
    (hEq : cohomologyMap ((homotopyFiberProj k₁ _).comp f₁) m (ι.ι m) =
           cohomologyMap ((homotopyFiberProj k₁ _).comp f₂) m (ι.ι m))
    (w : SingCohomology (HomotopyFiber k₁ (k₁ (emBasepoint m))) (m + 2)) :
    ∃ (u₀ : SingCohomology (GeomReal S_ss) m) (u₁ : SingCohomology (GeomReal S_ss) (m + 1)),
      cohomologyMap f₂ (m + 2) w = cohomologyMap f₁ (m + 2) w + S.sq 2 m u₀ + S.sq 1 (m + 1) u₁ := by
  obtain ⟨δ, hδ⟩ := em_hofib_diff_factor ι m (by omega) k₁ S_ss f₁ f₂ hEq
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m (by omega)
  have hK : IsNConnected m (TargetProd2 m) := by
    refine isNConnected_pi fun r => ?_
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : m ≤ m + 2 ^ r.1 - 1)
      (isNConnected_emSpace (m + 2 ^ r.1) (by omega))
  have hE : IsNConnected (m - 1) (HomotopyFiber k₁ (k₁ (emBasepoint m))) :=
    isNConnected_homotopyFiber (n := m) (by omega) hB hK k₁ (emBasepoint m)
  have hF : IsNConnected (m - 1)
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (TargetProd2 m) (k₁ (emBasepoint m))) :=
    isNConnected_loopSpace (by omega) hK (k₁ (emBasepoint m))
  have hsplit := prodCohomSplit_of_isNConnected (n := m - 1) (by omega) hE hF
    (hofibBasepoint k₁ (emBasepoint m)) (loopBasepoint (k₁ (emBasepoint m)))
    (q := m + 2) (by omega) (by omega)
    (cohomologyMap (hofibAct k₁ (emBasepoint m)) (m + 2) w)
  have hinl : cohomologyMap (prodInl (loopBasepoint (k₁ (emBasepoint m)))) (m + 2)
      (cohomologyMap (hofibAct k₁ (emBasepoint m)) (m + 2) w) = w := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hofibAct_inl_cohom]
  have hinr : cohomologyMap (prodInr (hofibBasepoint k₁ (emBasepoint m))) (m + 2)
      (cohomologyMap (hofibAct k₁ (emBasepoint m)) (m + 2) w) =
      cohomologyMap (homotopyFiberIncl k₁ (emBasepoint m)) (m + 2) w := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hofibAct_inr_cohom]
  rw [hinl, hinr] at hsplit
  obtain ⟨u₀, u₁, hu⟩ := loopSpace_targetProd2_pullback S σ hS hσ ι hCP m hm
    (k₁ (emBasepoint m)) δ (cohomologyMap (homotopyFiberIncl k₁ (emBasepoint m)) (m + 2) w)
  refine ⟨u₀, u₁, ?_⟩
  rw [hδ (m + 2) w, cohomologyMap_comp, LinearMap.comp_apply, hsplit, map_add]
  have h1 : cohomologyMap (f₁.prodMk δ) (m + 2) (cohomologyMap ContinuousMap.fst (m + 2) w) =
      cohomologyMap f₁ (m + 2) w := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  have h2 : cohomologyMap (f₁.prodMk δ) (m + 2)
      (cohomologyMap ContinuousMap.snd (m + 2) (cohomologyMap (homotopyFiberIncl k₁ (emBasepoint m)) (m + 2) w)) =
      cohomologyMap δ (m + 2) (cohomologyMap (homotopyFiberIncl k₁ (emBasepoint m)) (m + 2) w) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  rw [h1, h2, hu, ← add_assoc]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.FiberDiff
