import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.RelInj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma

/-!
# Low-Degree Cohomology of `Ω E_3` (`H^0`, `H^1 = 0`, `H^2 = ℤ₂ · u₂`)

Proves for the universal degree-3 Postnikov loop space `Ω E_3 = psiLoopSpace S σ ι ψ`:
1. `psiLoopSpace_isNConnected_one`: `Ω E_3` is `1`-connected (hence path-connected with `H^1 = 0`).
2. `psiLoopSpace_H2_span`: every class in `H^2(Ω E_3; ℤ₂)` is a `ℤ₂`-multiple of `psiLoopU2`.
   This is obtained via `evalSuspLoop_bijective` (`H^3(E_3) ≃ H^2(Ω E_3)`), the pair LES for
   `(E_3, p_3⁻¹{b_3})`, stable Serre relative bijectivity in degrees `3` and `4`,
   `H^4(K(ℤ₂, 4) × K(ℤ₂, 6) × K(ℤ₂, 7)) = ℤ₂ · ι_4`, and `Sq^1(ι_3) ≠ 0` (witnessed on `ℝP^∞`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho (cohomologyMap_comp cohomologyMap_id relCohomologyMap_comp)
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
  (counit_cohomology_bijective)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
  (connectingMap_natural restrictPairMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
  (connectedCohomologyVanishing)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
  (prodCohomSplit_of_isNConnected)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
  (emSpace_cohomology_eq_zero_or_fund)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

noncomputable section

private lemma isNConnected_psiK3 :
    IsNConnected 3 (∀ i : Fin 3, emSpace (3 + psiDeg i)) := by
  refine isNConnected_pi fun i => ?_
  fin_cases i
  · exact isNConnected_mono (by decide) (isNConnected_emSpace 4 (by decide))
  · exact isNConnected_mono (by decide) (isNConnected_emSpace 6 (by decide))
  · exact isNConnected_mono (by decide) (isNConnected_emSpace 7 (by decide))

private lemma isNConnected_psiE3
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    IsNConnected 2 (psiE3 S σ ι ψ) :=
  isNConnected_homotopyFiber (n := 3) (by decide)
    (isNConnected_emSpace 3 (by decide))
    isNConnected_psiK3
    (ψ.univ 3 (by decide)).kMap (emBasepoint 3)

lemma psiLoopSpace_isNConnected_one
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    IsNConnected 1 (psiLoopSpace S σ ι ψ) :=
  isNConnected_loopSpace (n := 2) (by decide)
    (isNConnected_psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)

lemma psiLoopSpace_pathConnected
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    PathConnectedSpace (psiLoopSpace S σ ι ψ) :=
  (psiLoopSpace_isNConnected_one S σ ι ψ).1

lemma psiLoopSpace_H1_subsingleton
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    Subsingleton (SingCohomology (psiLoopSpace S σ ι ψ) 1) :=
  connectedCohomologyVanishing 1 (psiLoopSpace S σ ι ψ)
    (psiLoopSpace_isNConnected_one S σ ι ψ) 1 le_rfl le_rfl

/-- `Sq^1(ι_3) ≠ 0` in `H^4(K(ℤ₂, 3); ℤ₂)`, witnessed by `x^3 ∈ H^3(ℝP^∞; ℤ₂)`. -/
private lemma sq_one_iota3_ne_zero
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) :
    S.sq 1 3 (ι.ι 3) ≠ 0 := by
  obtain ⟨RP, hRP⟩ := (HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS).2
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      3 (by decide) (cupPowOdd RP.x 3)
  let f : C(GeomReal (singSimpSet RP.space), emSpace 3) := geomRealMap φ
  have hf : cohomologyMap f 3 (ι.ι 3) =
      cohomologyMap (geomRealCounit RP.space) 3 (cupPowOdd RP.x 3) := by
    apply (geomRealCohomIso (singSimpSet RP.space) 3).1
    rw [geomRealUnitCohom_natural, ι.hι 3, hφ, geomRealUnitCohom_counit]
  intro h0
  have hpull : cohomologyMap (geomRealCounit RP.space) 4 (S.sq 1 3 (cupPowOdd RP.x 3)) = 0 := by
    rw [← hS.natural 1 (geomRealCounit RP.space) 3 (cupPowOdd RP.x 3), ← hf,
      hS.natural 1 f 3 (ι.ι 3), h0, map_zero]
  have hsq : S.sq 1 3 (cupPowOdd RP.x 3) = 0 :=
    (counit_cohomology_bijective RP.space 4).1 (by rw [hpull, map_zero])
  rw [hRP.sq 3 1] at hsq
  have hch : ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 := by decide
  rw [hch, one_smul] at hsq
  exact hRP.pow_ne_zero 4 hsq

/-- Homeomorphism `(∀ i : Fin 3, emSpace (3 + psiDeg i)) ≃ₜ emSpace 4 × (emSpace 6 × emSpace 7)`. -/
private def psiK3Homeo :
    (∀ i : Fin 3, emSpace (3 + psiDeg i)) ≃ₜ emSpace 4 × (emSpace 6 × emSpace 7) where
  toFun f := (f 0, (f 1, f 2))
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩; rfl
  continuous_toFun :=
    (continuous_apply (0 : Fin 3)).prod_mk
      ((continuous_apply (1 : Fin 3)).prod_mk (continuous_apply (2 : Fin 3)))
  continuous_invFun := continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

/-- Every class in `H^4(K(ℤ₂, 4) × K(ℤ₂, 6) × K(ℤ₂, 7); ℤ₂)` is `0` or `(proj 0)^*(ι_4)`. -/
private lemma psiK3_H4_eq_zero_or_proj0 (ι : EMFundClasses)
    (z : SingCohomology (∀ i : Fin 3, emSpace (3 + psiDeg i)) 4) :
    z = 0 ∨ z = cohomologyMap (emPsiProdProj 3 0) 4 (ι.ι 4) := by
  let Y := emSpace 6 × emSpace 7
  have hY5 : IsNConnected 5 Y :=
    isNConnected_prod
      (isNConnected_emSpace 6 (by decide))
      (isNConnected_mono (by decide) (isNConnected_emSpace 7 (by decide)))
  haveI : Subsingleton (SingCohomology Y 4) :=
    connectedCohomologyVanishing 5 Y hY5 4 (by decide) (by decide)
  have hsplit : ProdCohomSplit (emBasepoint 4) (emBasepoint 6, emBasepoint 7) 4 :=
    prodCohomSplit_of_isNConnected (n := 3) (by decide)
      (isNConnected_emSpace 4 (by decide)) (isNConnected_mono (by decide) hY5)
      (emBasepoint 4) (emBasepoint 6, emBasepoint 7) (q := 4) (by decide) (by decide)
  let u : SingCohomology (emSpace 4 × Y) 4 :=
    cohomologyMap (psiK3Homeo.symm : C(emSpace 4 × Y, ∀ i : Fin 3, emSpace (3 + psiDeg i))) 4 z
  have hu := hsplit u
  rw [Subsingleton.elim (cohomologyMap (prodInr (emBasepoint 4)) 4 u) 0, map_zero, add_zero] at hu
  have hz_back : z = cohomologyMap (psiK3Homeo : C(∀ i : Fin 3, emSpace (3 + psiDeg i), emSpace 4 × Y)) 4 u := by
    dsimp only [u]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hid : (psiK3Homeo.symm : C(emSpace 4 × Y, ∀ i : Fin 3, emSpace (3 + psiDeg i))).comp
        (psiK3Homeo : C(∀ i : Fin 3, emSpace (3 + psiDeg i), emSpace 4 × Y)) =
        ContinuousMap.id _ :=
      ContinuousMap.ext fun f => psiK3Homeo.symm_apply_apply f
    rw [hid, cohomologyMap_id]; rfl
  have hfst : (ContinuousMap.fst : C(emSpace 4 × Y, emSpace 4)).comp
      (psiK3Homeo : C(∀ i : Fin 3, emSpace (3 + psiDeg i), emSpace 4 × Y)) =
      emPsiProdProj 3 0 := by ext f; rfl
  rcases emSpace_cohomology_eq_zero_or_fund ι 4 (by decide)
      (cohomologyMap (prodInl (emBasepoint 6, emBasepoint 7)) 4 u) with h0 | h1
  · left
    rw [hz_back, hu, h0, map_zero, map_zero]
  · right
    rw [hz_back, hu, h1, ← LinearMap.comp_apply, ← cohomologyMap_comp, hfst]
    rfl

private lemma relCohomologyMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relCohomologyMap f hf n = relCohomologyMap g hg n := by
  subst h; rfl

private lemma cohomologyMap_bijective_of_homeo {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    Function.Bijective (cohomologyMap (e : C(X, Y)) n) := by
  have h1 : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
    ext x; exact e.symm_apply_apply x
  have h2 : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
    ext y; exact e.apply_symm_apply y
  refine ⟨fun a b hab => ?_, fun b => ⟨cohomologyMap (e.symm : C(Y, X)) n b, ?_⟩⟩
  · have ha := congrArg (cohomologyMap (e.symm : C(Y, X)) n) hab
    simp only [← LinearMap.comp_apply, ← cohomologyMap_comp, h2, cohomologyMap_id,
      LinearMap.id_apply] at ha
    exact ha
  · simp only [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id,
      LinearMap.id_apply]

/-- Every class in `H^3(E_3; ℤ₂)` is a `ℤ₂`-multiple of `p_3^*(ι_3)`. -/
private lemma psiE3_H3_span
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (y : SingCohomology (psiE3 S σ ι ψ) 3) :
    ∃ c : ZMod 2,
      y = c • cohomologyMap (homotopyFiberProj (ψ.univ 3 (by decide)).kMap
        ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))) 3 (ι.ι 3) := by
  let k := (ψ.univ 3 (by decide)).kMap
  let x₀ := emBasepoint 3
  let b₀ := k x₀
  let E := psiE3 S σ ι ψ
  let p := homotopyFiberProj k b₀
  let A : Set E := p ⁻¹' {x₀}
  let K := ∀ i : Fin 3, emSpace (3 + psiDeg i)
  let z₀ : SingCohomology K 4 := cohomologyMap (emPsiProdProj 3 0) 4 (ι.ι 4)
  let v₀ : SingCohomology (↥A) 3 :=
    cohomologyMap (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) 3
      (evalSuspLoop S σ b₀ 3 (by decide) z₀)
  -- Step 1: `δ(v₀) ≠ 0` in `H^4(E, A)`.
  have hδv₀ : connectingMap E A 3 v₀ ≠ 0 := by
    let P := HomotopyFiber (ContinuousMap.id K) b₀
    let p_P := homotopyFiberProj (ContinuousMap.id K) b₀
    obtain ⟨z_rel, hz_rel⟩ := (relToAbsMap_singleton_bijective K b₀ 3 (by decide)).2 z₀
    let pr2 : C(E, P) :=
      ⟨fun e => ⟨(k e.1.1, e.1.2), e.2.1, e.2.2⟩,
        ((k.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
    have hpr2_maps : Set.MapsTo pr2 A (p_P ⁻¹' {b₀}) := fun e he => congrArg k he
    have hk_maps : Set.MapsTo k ({x₀} : Set (emSpace 3)) ({b₀} : Set K) := by
      intro x hx; rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]
    have hcomm : p_P.comp pr2 = k.comp p := by ext e; rfl
    have hpull_eq :
        relCohomologyMap pr2 hpr2_maps 4
          (relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) 4 z_rel) =
        relCohomologyMap p (Set.mapsTo_preimage p {x₀}) 4
          (relCohomologyMap k hk_maps 4 z_rel) := by
      have h1 := LinearMap.congr_fun
        (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
          p_P (Set.mapsTo_preimage p_P {b₀}) pr2 hpr2_maps 4) z_rel
      have h2 := LinearMap.congr_fun
        (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
          k hk_maps p (Set.mapsTo_preimage p {x₀}) 4) z_rel
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, relCohomologyMap_congr hcomm _ _ 4, h2]
    have hmaster := congrArg (relCohomologyMap pr2 hpr2_maps 4)
      (connectingMap_pathSpace_eq_ev1 S σ hS hσ b₀ (q := 3) (by decide) z_rel)
    rw [hpull_eq, hz_rel, connectingMap_natural pr2 hpr2_maps 3] at hmaster
    have htoLoop_comp :
        (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)).comp
          (restrictPairMap pr2 hpr2_maps) =
        (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) := by ext a; rfl
    have hδ_eq : connectingMap E A 3 v₀ =
        relCohomologyMap p (Set.mapsTo_preimage p {x₀}) 4
          (relCohomologyMap k hk_maps 4 z_rel) := by
      have h := LinearMap.congr_fun
        (cohomologyMap_comp
          (f := restrictPairMap pr2 hpr2_maps)
          (g := (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀))) 3)
        (evalSuspLoop S σ b₀ 3 (by decide) z₀)
      simp only [LinearMap.comp_apply] at h
      rw [show v₀ = cohomologyMap (restrictPairMap pr2 hpr2_maps) 3
        (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) 3
          (evalSuspLoop S σ b₀ 3 (by decide) z₀)) by
        dsimp only [v₀]; rw [← h, htoLoop_comp]]
      exact hmaster.symm
    intro h0
    rw [hδ_eq] at h0
    have hp4_inj := homotopyFiberProj_relCohomologyMap_injective 2 (by decide)
      (isNConnected_emSpace 3 (by decide)) (isNConnected_mono (by decide) isNConnected_psiK3)
      k x₀ (r := 3) (by decide)
    have hk_rel0 : relCohomologyMap k hk_maps 4 z_rel = 0 :=
      hp4_inj (by rw [h0, map_zero])
    have hk_abs0 : cohomologyMap k 4 z₀ = 0 := by
      rw [← hz_rel]
      change cohomologyMap k 4 (relToAbsMap K {b₀} 4 z_rel) = 0
      rw [relToAbsMap_relCohomologyMap k hk_maps 4 z_rel, hk_rel0, map_zero]
    have hsq1 : cohomologyMap k 4 z₀ = S.sq 1 3 (ι.ι 3) := by
      dsimp only [z₀]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact (ψ.univ 3 (by decide)).hkMap 0
    exact sq_one_iota3_ne_zero S hS ι (hsq1.symm.trans hk_abs0)
  -- Step 2: `i^*(y) ∈ H^3(A)` must be `0`.
  have hiy0 : cohomologyMap (subtypeIncl A) 3 y = 0 := by
    have hbij_ev := evalSuspLoop_bijective S σ hS hσ 3 (by decide) isNConnected_psiK3 b₀
      (q := 3) (by decide) (by decide)
    have hbij_homeo := cohomologyMap_bijective_of_homeo (hofibFiberHomeoLoop k x₀) 3
    obtain ⟨w, hw⟩ := hbij_homeo.2 (cohomologyMap (subtypeIncl A) 3 y)
    obtain ⟨z, rfl⟩ := hbij_ev.2 w
    rcases psiK3_H4_eq_zero_or_proj0 ι z with rfl | rfl
    · rw [← hw, map_zero, map_zero]
    · exfalso
      have hker : cohomologyMap (subtypeIncl A) 3 y ∈ LinearMap.ker (connectingMap E A 3) := by
        rw [← range_pullback_eq_ker_connectingMap]; exact ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← hw] at hker
      exact hδv₀ hker
  -- Step 3: Lift `y` to `H^3(E, A) ≃ H^3(K(ℤ₂, 3), {x₀}) ≃ H^3(K(ℤ₂, 3)) = {0, ι_3}`.
  have hy_mem : y ∈ LinearMap.range (relToAbsMap E A 3) := by
    rw [HopfInvariantOne.Impl.Cohomology.TwoCell.les_range_relToAbs
      HopfInvariantOne.Impl.Cohomology.PairLES.bundle E A 3]
    exact hiy0
  obtain ⟨y_rel, hy_rel⟩ := hy_mem
  have hp3_bij := homotopyFiberProj_relCohomologyMap_bijective 2 (by decide)
    (isNConnected_emSpace 3 (by decide)) (isNConnected_mono (by decide) isNConnected_psiK3)
    k x₀ (r := 2) (by decide)
  obtain ⟨u_rel, hu_rel⟩ := hp3_bij.2 y_rel
  have hy_eq : y = cohomologyMap p 3 (relToAbsMap (emSpace 3) {x₀} 3 u_rel) := by
    rw [← hy_rel, ← hu_rel, relToAbsMap_relCohomologyMap]
  rcases emSpace_cohomology_eq_zero_or_fund ι 3 (by decide)
      (relToAbsMap (emSpace 3) {x₀} 3 u_rel) with h0 | h1
  · refine ⟨0, ?_⟩; rw [hy_eq, h0, map_zero, zero_smul]
  · refine ⟨1, ?_⟩; rw [hy_eq, h1, one_smul]

/-- Every class in `H^2(Ω E_3; ℤ₂)` is a `ℤ₂`-multiple of `psiLoopU2`. -/
lemma psiLoopSpace_H2_span
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (z : SingCohomology (psiLoopSpace S σ ι ψ) 2) :
    ∃ c : ZMod 2, z = c • psiLoopU2 S σ ι ψ := by
  have hbij := evalSuspLoop_bijective S σ hS hσ 2 (by decide)
    (isNConnected_psiE3 S σ ι ψ) (psiE3Base S σ ι ψ) (q := 2) (by decide) (by decide)
  obtain ⟨y, rfl⟩ := hbij.2 z
  obtain ⟨c, rfl⟩ := psiE3_H3_span S σ hS hσ ι ψ y
  refine ⟨c, ?_⟩
  rw [map_smul]
  congr 1
  simp only [evalSuspLoop, psiLoopU2, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span
