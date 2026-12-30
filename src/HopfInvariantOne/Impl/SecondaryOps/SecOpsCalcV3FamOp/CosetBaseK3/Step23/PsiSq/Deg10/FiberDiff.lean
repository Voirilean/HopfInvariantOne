import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EMSpan
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.ProjSurj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.HofibAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic

/-!
# Lift-Difference Formula on `E₁₂` in Degree 10

Shows that for the reduced two-stage Postnikov space `E₁₂ = RedSpace k` (`J ≤ 2`), any two lifts
`f₁, f₂ : GeomReal S_ss → E₁₂` whose base projections into `emSpace 8` agree on `ι_8` differ on
every class `w ∈ H^{10}(E₁₂; ℤ₂)` by `Sq^2 u₈ + Sq^1 u₉`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.FiberDiff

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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.ProjSurj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.HofibAct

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

private lemma loopSpace_em9_deg10_pullback (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (b₀ : emSpace 9) {Y : Type} [TopologicalSpace Y]
    (δ : C(Y, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 9) b₀))
    (y : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 9) b₀) 10) :
    ∃ u₈ : SingCohomology Y 8, cohomologyMap δ 10 y = S.sq 2 8 u₈ := by
  have hK : IsNConnected 8 (emSpace 9) := isNConnected_emSpace 9 (by omega)
  have hbij := evalSuspLoop_bijective S σ hS hσ 8 (by omega) hK b₀ (q := 10) (by omega) (by omega)
  obtain ⟨z, rfl⟩ := hbij.2 y
  rcases emSpace_deg_plus2_span hS hσ ι hCP 9 (by omega) z with rfl | rfl
  · refine ⟨0, ?_⟩; simp
  · refine ⟨cohomologyMap δ 8 (evalSuspLoop S σ b₀ 8 (by omega) (ι.ι 9)), ?_⟩
    rw [hS.natural 2 δ 8, evalSuspLoop_sq_comm S σ hS hσ b₀ 2 8 (by omega) (ι.ι 9)]
    rfl

private lemma loopSpace_em10_deg10_pullback (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (b₀ : emSpace 10) {Y : Type} [TopologicalSpace Y]
    (δ : C(Y, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 10) b₀))
    (y : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 10) b₀) 10) :
    ∃ u₉ : SingCohomology Y 9, cohomologyMap δ 10 y = S.sq 1 9 u₉ := by
  have hK : IsNConnected 9 (emSpace 10) := isNConnected_emSpace 10 (by omega)
  have hbij := evalSuspLoop_bijective S σ hS hσ 9 (by omega) hK b₀ (q := 10) (by omega) (by omega)
  obtain ⟨z, rfl⟩ := hbij.2 y
  rcases emSpace_deg_plus1_span hS hσ ι 10 (by omega) z with rfl | rfl
  · refine ⟨0, ?_⟩; simp
  · refine ⟨cohomologyMap δ 9 (evalSuspLoop S σ b₀ 9 (by omega) (ι.ι 10)), ?_⟩
    rw [hS.natural 1 δ 9, evalSuspLoop_sq_comm S σ hS hσ b₀ 1 9 (by omega) (ι.ι 10)]
    rfl

private lemma loopSpace_redProd_deg10_pullback (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {J : ℕ} (b₀ : RedProd J) {Y : Type} [TopologicalSpace Y]
    (δ : C(Y, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) b₀))
    (y : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) b₀) 10) :
    ∃ (u₈ : SingCohomology Y 8) (u₉ : SingCohomology Y 9),
      cohomologyMap δ 10 y = S.sq 2 8 u₈ + S.sq 1 9 u₉ := by
  by_cases hJ0 : J = 0
  · subst hJ0
    let i0 : Fin (min (0 + 1) 2) := ⟨0, by omega⟩
    let p0Fun : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd 0) b₀ →
        C(unitInterval, emSpace 9) :=
      fun ω => ⟨fun t => ω.1 t i0, (continuous_apply i0).comp ω.1.continuous⟩
    let p0 : C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd 0) b₀,
               HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 9) (b₀ i0)) :=
      ⟨fun ω => ⟨p0Fun ω, congrFun ω.2.1 i0, congrFun ω.2.2 i0⟩,
       Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry p0Fun
         ((continuous_apply i0).comp
           (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))) _⟩
    let q0 : C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 9) (b₀ i0),
               HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd 0) b₀) :=
      ⟨fun ω => ⟨⟨fun t r => cast (congrArg emSpace (by have hr' : r.1 = 0 := (by omega); rw [hr']; rfl)) (ω.1 t),
        continuous_pi fun r => by
          have hr : r.1 = 0 := by omega
          cases r with | mk rv hrv => dsimp only at hr; subst hr; exact ω.1.continuous⟩,
        funext fun r => by
          have hr : r.1 = 0 := by omega
          cases r with | mk rv hrv => dsimp only at hr; subst hr; exact ω.2.1,
        funext fun r => by
          have hr : r.1 = 0 := by omega
          cases r with | mk rv hrv => dsimp only at hr; subst hr; exact ω.2.2⟩,
       Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _
         (continuous_pi fun r => by
           have hr : r.1 = 0 := by omega
           cases r with | mk rv hrv =>
             dsimp only at hr; subst hr
             exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))) _⟩
    have hcomp : q0.comp p0 = ContinuousMap.id _ := by
      ext ω : 1; apply Subtype.ext; ext t r
      have hr : r.1 = 0 := by omega
      cases r with | mk rv hrv => dsimp only at hr; subst hr; rfl
    obtain ⟨u₈, hu₈⟩ := loopSpace_em9_deg10_pullback S σ hS hσ ι hCP (b₀ i0)
      (p0.comp δ) (cohomologyMap q0 10 y)
    refine ⟨u₈, 0, ?_⟩
    have hδ0 : q0.comp (p0.comp δ) = δ := by rw [← ContinuousMap.comp_assoc, hcomp]; rfl
    rw [map_zero, add_zero, ← hu₈, ← LinearMap.comp_apply, ← cohomologyMap_comp, hδ0]
  · -- `J ≥ 1`, so `min (J + 1) 2 = 2`.
    let i0 : Fin (min (J + 1) 2) := ⟨0, by omega⟩
    let i1 : Fin (min (J + 1) 2) := ⟨1, by omega⟩
    let F0 := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 9) (b₀ i0)
    let F1 := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 10) (b₀ i1)
    let f0 : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) b₀ →
        C(unitInterval, emSpace 9) :=
      fun ω => ⟨fun t => ω.1 t i0, (continuous_apply i0).comp ω.1.continuous⟩
    let f1 : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) b₀ →
        C(unitInterval, emSpace 10) :=
      fun ω => ⟨fun t => ω.1 t i1, (continuous_apply i1).comp ω.1.continuous⟩
    let toProd : C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) b₀, F0 × F1) :=
      ⟨fun ω => (⟨f0 ω, congrFun ω.2.1 i0, congrFun ω.2.2 i0⟩,
                 ⟨f1 ω, congrFun ω.2.1 i1, congrFun ω.2.2 i1⟩),
       (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry f0
         ((continuous_apply i0).comp
           (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))) _).prod_mk
       (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry f1
         ((continuous_apply i1).comp
           (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))) _)⟩
    let ofProd : C(F0 × F1, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) b₀) :=
      ⟨fun p =>
        ⟨⟨fun t r => if hr : r.1 = 0 then cast (congrArg emSpace (by { rw [hr]; rfl })) (p.1.1 t)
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
    have hF0 : IsNConnected 7 F0 :=
      isNConnected_loopSpace (by omega) (isNConnected_emSpace 9 (by omega)) (b₀ i0)
    have hF1 : IsNConnected 7 F1 :=
      isNConnected_mono (by omega : 7 ≤ 8)
        (isNConnected_loopSpace (by omega) (isNConnected_emSpace 10 (by omega)) (b₀ i1))
    have hsplit := prodCohomSplit_of_isNConnected (n := 7) (by omega) hF0 hF1
      (loopBasepoint (b₀ i0)) (loopBasepoint (b₀ i1)) (q := 10) (by omega) (by omega)
      (cohomologyMap ofProd 10 y)
    let y0 := cohomologyMap (prodInl (loopBasepoint (b₀ i1))) 10 (cohomologyMap ofProd 10 y)
    let y1 := cohomologyMap (prodInr (loopBasepoint (b₀ i0))) 10 (cohomologyMap ofProd 10 y)
    obtain ⟨u₈, hu₈⟩ := loopSpace_em9_deg10_pullback S σ hS hσ ι hCP (b₀ i0)
      ((ContinuousMap.fst.comp toProd).comp δ) y0
    obtain ⟨u₉, hu₉⟩ := loopSpace_em10_deg10_pullback S σ hS hσ ι (b₀ i1)
      ((ContinuousMap.snd.comp toProd).comp δ) y1
    refine ⟨u₈, u₉, ?_⟩
    have hy : cohomologyMap δ 10 y = cohomologyMap (toProd.comp δ) 10 (cohomologyMap ofProd 10 y) := by
      have hδ' : ofProd.comp (toProd.comp δ) = δ := by rw [← ContinuousMap.comp_assoc, hcomp]; rfl
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hδ']
    rw [hy, hsplit, map_add]
    have h1eq : cohomologyMap (toProd.comp δ) 10 (cohomologyMap ContinuousMap.fst 10 y0) =
        cohomologyMap ((ContinuousMap.fst.comp toProd).comp δ) 10 y0 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    have h2eq : cohomologyMap (toProd.comp δ) 10 (cohomologyMap ContinuousMap.snd 10 y1) =
        cohomologyMap ((ContinuousMap.snd.comp toProd).comp δ) 10 y1 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    change cohomologyMap (toProd.comp δ) 10 (cohomologyMap ContinuousMap.fst 10 y0) +
      cohomologyMap (toProd.comp δ) 10 (cohomologyMap ContinuousMap.snd 10 y1) = _
    rw [h1eq, h2eq, hu₈, hu₉]

/-- Main lift-difference lemma on `RedSpace k` in degree 10. -/
theorem redSpace_lift_diff_deg10 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {J : ℕ} (k : C(emSpace 8, ∀ r : Fin (J + 1), emSpace (8 + 2 ^ r.1)))
    (S_ss : SimpSet) (f₁ f₂ : C(GeomReal S_ss, RedSpace k))
    (hEq : cohomologyMap ((homotopyFiberProj (redKMap k) _).comp f₁) 8 (ι.ι 8) =
           cohomologyMap ((homotopyFiberProj (redKMap k) _).comp f₂) 8 (ι.ι 8))
    (w : SingCohomology (RedSpace k) 10) :
    ∃ (u₈ : SingCohomology (GeomReal S_ss) 8) (u₉ : SingCohomology (GeomReal S_ss) 9),
      cohomologyMap f₂ 10 w = cohomologyMap f₁ 10 w + S.sq 2 8 u₈ + S.sq 1 9 u₉ := by
  obtain ⟨δ, hδ⟩ := em_hofib_diff_factor ι 8 (by omega) (redKMap k) S_ss f₁ f₂ hEq
  have hE : IsNConnected 7 (RedSpace k) := isNConnected_redSpace k
  have hK : IsNConnected 8 (RedProd J) := by
    refine isNConnected_pi fun r => ?_
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : 8 ≤ 8 + 2 ^ r.1 - 1)
      (isNConnected_emSpace (8 + 2 ^ r.1) (by omega))
  have hF : IsNConnected 7
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (RedProd J) (redKMap k (emBasepoint 8))) :=
    isNConnected_loopSpace (by omega) hK (redKMap k (emBasepoint 8))
  have hsplit := prodCohomSplit_of_isNConnected (n := 7) (by omega) hE hF
    (hofibBasepoint (redKMap k) (emBasepoint 8)) (loopBasepoint (redKMap k (emBasepoint 8)))
    (q := 10) (by omega) (by omega)
    (cohomologyMap (hofibAct (redKMap k) (emBasepoint 8)) 10 w)
  have hinl : cohomologyMap (prodInl (loopBasepoint (redKMap k (emBasepoint 8)))) 10
      (cohomologyMap (hofibAct (redKMap k) (emBasepoint 8)) 10 w) = w := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hofibAct_inl_cohom]
  have hinr : cohomologyMap (prodInr (hofibBasepoint (redKMap k) (emBasepoint 8))) 10
      (cohomologyMap (hofibAct (redKMap k) (emBasepoint 8)) 10 w) =
      cohomologyMap (homotopyFiberIncl (redKMap k) (emBasepoint 8)) 10 w := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hofibAct_inr_cohom]
  rw [hinl, hinr] at hsplit
  obtain ⟨u₈, u₉, hu⟩ := loopSpace_redProd_deg10_pullback S σ hS hσ ι hCP (redKMap k (emBasepoint 8)) δ
    (cohomologyMap (homotopyFiberIncl (redKMap k) (emBasepoint 8)) 10 w)
  refine ⟨u₈, u₉, ?_⟩
  rw [hδ 10 w, cohomologyMap_comp, LinearMap.comp_apply, hsplit, map_add]
  have h1 : cohomologyMap (f₁.prodMk δ) 10 (cohomologyMap ContinuousMap.fst 10 w) =
      cohomologyMap f₁ 10 w := by rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  have h2 : cohomologyMap (f₁.prodMk δ) 10
      (cohomologyMap ContinuousMap.snd 10 (cohomologyMap (homotopyFiberIncl (redKMap k) (emBasepoint 8)) 10 w)) =
      cohomologyMap δ 10 (cohomologyMap (homotopyFiberIncl (redKMap k) (emBasepoint 8)) 10 w) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  rw [h1, h2, hu, add_assoc]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.FiberDiff
