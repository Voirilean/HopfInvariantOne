import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.ProjSurj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.FiberDiff
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

/-!
# Step 23 `Ψ(y^8) = 0`: Vanishing of `g₈*` on `H^{10}(E₈; ℤ₂)` (Adams 1960, §4.5)

Proves `Step23PsiE8Deg10Pullback`: for any `k = 2` universal coset secondary operation `u₂`,
any model `CP` of `ℂP^∞`, and any CW-approximation lift `g₈ : |Sing(ℂP^∞)| → E₈` of `q*(y^4)`,
the pullback `g₈* : H^{10}(E₈; ℤ₂) → H^{10}(|Sing(ℂP^∞)|; ℤ₂)` is zero.

## Proof Architecture
1. Drop the `r = 2` (`K(ℤ₂, 12)`) factor to the reduced two-stage Postnikov space `E₁₂ = RedSpace k`.
   By `forgetToRed_cohomology_surj`, `(forgetToRed k)* : H^{10}(E₁₂) → H^{10}(E₈)` is surjective,
   so `w = (forgetToRed k)*(w')` for some `w' ∈ H^{10}(E₁₂; ℤ₂)`.
2. Since `Sq^1(y^2 × y^2) = 0` and `Sq^2(y^2 × y^2) = 0`, lift `q_{X×X}*(y^2 × y^2)` to a continuous
   map `G : |Sing(X × X)| → E₁₂`.
3. Compare `forgetToRed k ∘ g₈` with `G ∘ |Sing(Δ)|` via `redSpace_lift_diff_deg10`: since
   `Sq^2 H^8(X) = 0` and `H^9(X) = 0`, `g₈*(w) = |Sing(Δ)|*(G*(w'))`.
4. Compare `G` with `G ∘ |Sing(T)|` via `redSpace_lift_diff_deg10`: since `H^9(X × X) = 0`,
   the class `z = (q_{X×X}*)^{-1}(G*(w')) ∈ H^{10}(X × X; ℤ₂)` satisfies `T*(z) = z + Sq^2(v)`.
5. Apply `cp_prod_deg10_diag_zero` to conclude `Δ*(z) = 0`, hence `g₈*(w) = q_X*(Δ*(z)) = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.ProjSurj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.FiberDiff
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

private lemma rep_on_cwApprox (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
    (ι : EMFundClasses) (x : SingCohomology X m) :
    ∃ f : C(GeomReal (singSimpSet X), emSpace m),
      cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m x := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm x
  refine ⟨geomRealMap φ, ?_⟩
  apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
    (singSimpSet X) m).1
  rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]

private lemma emNull_to_point (S_ss : SimpSet) (q : ℕ) (hq : 1 ≤ q) (ι : EMFundClasses)
    (h : C(GeomReal S_ss, emSpace q)) (b : emSpace q)
    (hh : cohomologyMap h q (ι.ι q) = 0) :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.const (GeomReal S_ss) b) h) := by
  obtain ⟨h', hh', h'_skel⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic.emSkelCollapse
      S_ss q hq h
  obtain ⟨H₁⟩ := hh'
  have hh'_zero : cohomologyMap h' q (ι.ι q) = 0 := by
    have heq := homotopy_invariance H₁ q
    rw [← hh]; exact (congrFun (congrArg DFunLike.coe heq) (ι.ι q)).symm
  obtain ⟨H₂⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic.emNullOfSkelTriv
      S_ss q hq (ι.ι q) (ι.hι q) h' h'_skel hh'_zero
  haveI : PathConnectedSpace (emSpace q) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic.emSpacePathConn
      q hq
  obtain ⟨γ⟩ := PathConnectedSpace.joined b (emBasepoint q)
  let H_const : ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal S_ss) b)
      (ContinuousMap.const (GeomReal S_ss) (emBasepoint q)) :=
    ⟨⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩, fun _ => γ.source, fun _ => γ.target⟩
  exact ⟨H_const.trans (H₂.symm.trans H₁.symm)⟩

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_DEG10`. -/
theorem step23PsiE8Deg10Pullback : Step23PsiE8Deg10Pullback := by
  intro S α σ hS _hα hσ ι d₂ u₂ CP hCP E₈ g₈ hg₈ w
  let E₈_data := u₂.univ 8 (by omega)
  let k := E₈_data.kMap
  let X := CP.space
  -- Step 1: pull `w` back from `E₁₂ = RedSpace k`.
  obtain ⟨w', hw'⟩ := forgetToRed_cohomology_surj (by have := d₂.hJk; omega) k w
  -- Step 2: lift `q_{X×X}^*(y^2 × y^2)` to `G : |Sing(X × X)| → E₁₂`.
  let x₄₄ : SingCohomology (X × X) 8 := crossProd 4 4 (cupPowEven CP.y 2) (cupPowEven CP.y 2)
  obtain ⟨f, hf⟩ := rep_on_cwApprox (X × X) 8 (by omega) ι x₄₄
  have hcoord : ∀ r : Fin (min (d₂.J + 1) 2),
      Nonempty (ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet (X × X))) (redKMap k (emBasepoint 8) r))
        (((⟨fun p => p r, continuous_apply r⟩ : C(RedProd d₂.J, emSpace (8 + 2 ^ r.1))).comp
          (redKMap k)).comp f)) := by
    intro r
    have hr1 : r.1 ≤ 1 := by omega
    apply emNull_to_point (singSimpSet (X × X)) (8 + 2 ^ r.1)
      (by have := Nat.two_pow_pos r.1; omega) ι
    have hproj : ((⟨fun p => p r, continuous_apply r⟩ : C(RedProd d₂.J, emSpace (8 + 2 ^ r.1))).comp
        (redKMap k)) = (emProdProj 8 d₂.J ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_left _ _)⟩).comp k := rfl
    rw [cohomologyMap_comp, LinearMap.comp_apply, hproj, E₈_data.hkMap,
      ← hS.natural (2 ^ r.1) f 8 (ι.ι 8), hf, hS.natural (2 ^ r.1) (geomRealCounit (X × X)) 8 x₄₄,
      cp_y2_cross_sq_two_pow_eq_zero hS hCP r.1 hr1, map_zero]
  let H : ∀ r : Fin (min (d₂.J + 1) 2), ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet (X × X))) (redKMap k (emBasepoint 8) r))
      (((⟨fun p => p r, continuous_apply r⟩ : C(RedProd d₂.J, emSpace (8 + 2 ^ r.1))).comp
        (redKMap k)).comp f) :=
    fun r => Classical.choice (hcoord r)
  let pathOf : GeomReal (singSimpSet (X × X)) → C(unitInterval, RedProd d₂.J) := fun z =>
    ⟨fun t r => H r (t, z), continuous_pi fun r =>
      (H r).continuous.comp (continuous_id.prod_mk continuous_const)⟩
  have hpathOf : Continuous pathOf :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun r =>
      (H r).continuous.comp (continuous_snd.prod_mk continuous_fst))
  let G : C(GeomReal (singSimpSet (X × X)), RedSpace k) :=
    ⟨fun z => ⟨(f z, pathOf z),
      ⟨funext fun r => (H r).map_zero_left z, funext fun r => (H r).map_one_left z⟩⟩,
     (f.continuous.prod_mk hpathOf).subtype_mk _⟩
  have hGp : (homotopyFiberProj (redKMap k) (redKMap k (emBasepoint 8))).comp G = f := by
    ext z; rfl
  -- Step 3: compare `forgetToRed k ∘ g₈` with `G ∘ |Sing(Δ)|`.
  let Δ_cw : C(GeomReal (singSimpSet X), GeomReal (singSimpSet (X × X))) :=
    geomRealMap (singSimpMap (diagMap X))
  have hΔx : cohomologyMap (diagMap X) 8 x₄₄ = cupPowEven CP.y 4 := by
    unfold x₄₄ crossProd
    change cohomologyMap (diagMap X) (4 + 4) (cupProduct 4 4 _ _) = _
    rw [cupProduct_natural]
    have hc1 : cohomologyMap (diagMap X) 4 (cohomologyMap ContinuousMap.fst 4 (cupPowEven CP.y 2)) =
        cupPowEven CP.y 2 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
    have hc2 : cohomologyMap (diagMap X) 4 (cohomologyMap ContinuousMap.snd 4 (cupPowEven CP.y 2)) =
        cupPowEven CP.y 2 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
    rw [hc1, hc2]; exact cp_cupPowEven_add CP.y 2 2
  have hEqΔ : cohomologyMap ((homotopyFiberProj (redKMap k) _).comp (G.comp Δ_cw)) 8 (ι.ι 8) =
      cohomologyMap ((homotopyFiberProj (redKMap k) _).comp ((forgetToRed k).comp g₈)) 8 (ι.ι 8) := by
    have hL : (homotopyFiberProj (redKMap k) _).comp (G.comp Δ_cw) = f.comp Δ_cw := by
      rw [← ContinuousMap.comp_assoc, hGp]
    have hR : (homotopyFiberProj (redKMap k) _).comp ((forgetToRed k).comp g₈) =
        (homotopyFiberProj k _).comp g₈ := by ext z; rfl
    rw [hL, hR, cohomologyMap_comp, LinearMap.comp_apply, hf, ← LinearMap.comp_apply,
      ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply,
      hΔx, hg₈]
  obtain ⟨u₈, u₉, huΔ⟩ := redSpace_lift_diff_deg10 S σ hS hσ ι hCP k (singSimpSet X)
    (G.comp Δ_cw) ((forgetToRed k).comp g₈) hEqΔ w'
  obtain ⟨u₈', hu₈'⟩ := (counit_cohomology_bijective X 8).2 u₈
  obtain ⟨u₉', hu₉'⟩ := (counit_cohomology_bijective X 9).2 u₉
  haveI : Subsingleton (SingCohomology X 9) := hCP.odd_subsingleton 4
  have hsq2_u₈ : S.sq 2 8 u₈ = 0 := by
    rw [← hu₈', hS.natural, cp_deg8_sq2_eq_zero hCP u₈', map_zero]
  have hsq1_u₉ : S.sq 1 9 u₉ = 0 := by
    rw [← hu₉', Subsingleton.elim u₉' 0, map_zero, map_zero]
  -- Step 4: compare `G` with `G ∘ |Sing(T)|`.
  let T_cw : C(GeomReal (singSimpSet (X × X)), GeomReal (singSimpSet (X × X))) :=
    geomRealMap (singSimpMap (swapMap X))
  have hTx : cohomologyMap (swapMap X) 8 x₄₄ = x₄₄ := by
    unfold x₄₄ crossProd
    change cohomologyMap (swapMap X) (4 + 4) (cupProduct 4 4 _ _) = _
    rw [cupProduct_natural]
    have hc1 : cohomologyMap (swapMap X) 4 (cohomologyMap ContinuousMap.fst 4 (cupPowEven CP.y 2)) =
        cohomologyMap ContinuousMap.snd 4 (cupPowEven CP.y 2) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    have hc2 : cohomologyMap (swapMap X) 4 (cohomologyMap ContinuousMap.snd 4 (cupPowEven CP.y 2)) =
        cohomologyMap ContinuousMap.fst 4 (cupPowEven CP.y 2) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [hc1, hc2, cupProduct_comm]; rfl
  have hEqT : cohomologyMap ((homotopyFiberProj (redKMap k) _).comp G) 8 (ι.ι 8) =
      cohomologyMap ((homotopyFiberProj (redKMap k) _).comp (G.comp T_cw)) 8 (ι.ι 8) := by
    have hR : (homotopyFiberProj (redKMap k) _).comp (G.comp T_cw) = f.comp T_cw := by
      rw [← ContinuousMap.comp_assoc, hGp]
    rw [hGp, hR, cohomologyMap_comp, LinearMap.comp_apply, hf, ← LinearMap.comp_apply,
      ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply, hTx]
  obtain ⟨v₈, v₉, hvT⟩ := redSpace_lift_diff_deg10 S σ hS hσ ι hCP k (singSimpSet (X × X))
    G (G.comp T_cw) hEqT w'
  obtain ⟨z, hz⟩ := (counit_cohomology_bijective (X × X) 10).2 (cohomologyMap G 10 w')
  obtain ⟨v₈', hv₈'⟩ := (counit_cohomology_bijective (X × X) 8).2 v₈
  obtain ⟨v₉', hv₉'⟩ := (counit_cohomology_bijective (X × X) 9).2 v₉
  have hv₉0 : v₉' = 0 := cp_prod_deg9_zero hCP v₉'
  have hswap : cohomologyMap (swapMap X) 10 z = z + S.sq 2 8 v₈' := by
    apply (counit_cohomology_bijective (X × X) 10).1
    have hnat : cohomologyMap (geomRealCounit (X × X)) 10 (S.sq 2 8 v₈') =
        S.sq 2 8 (cohomologyMap (geomRealCounit (X × X)) 8 v₈') := by
      symm; apply hS.natural
    rw [map_add, hnat, hv₈', hz, ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply, hz,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hvT, ← hv₉', hv₉0, map_zero, map_zero, add_zero]
  -- Step 5: conclude `g₈*(w) = q_X*(Δ*(z)) = 0`.
  have hdiag0 : cohomologyMap (diagMap X) 10 z = 0 :=
    cp_prod_deg10_diag_zero hS hCP z v₈' hswap
  rw [← hw', ← LinearMap.comp_apply, ← cohomologyMap_comp, huΔ, hsq2_u₈, hsq1_u₉,
    add_zero, add_zero, cohomologyMap_comp, LinearMap.comp_apply, ← hz,
    ← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
    cohomologyMap_comp, LinearMap.comp_apply, hdiag0, map_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.Basic
