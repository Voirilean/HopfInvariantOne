import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.FiberDiff
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProd

/-!
# Base Case `MidDegPullbackVanishAt 2` (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_MIDBASE`)

For every `p ≥ 2`, `m = 2 * 2^p`, every 2-stage classifying map `k₁ : K(ℤ₂, m) → K(ℤ₂, m+1) × K(ℤ₂, m+2)`
realizing `(Sq^1, Sq^2)`, and every lift `g₁ : |Sing(ℂP^∞)| → E₁` of `y^{2^p}`, every class
`w ∈ H^{m + 2}(E₁; ℤ₂)` satisfies `g₁^* w = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.FiberDiff
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProd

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

/-- Main theorem for `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_MIDBASE`. -/
theorem auxStdFibMidBase : AuxStdFibMidBase := by
  intro S α σ hS _hα hσ ι CP hCP p hp _hrp k₁ hk₁ g₁ hg₁ w
  let X := CP.space
  let N : ℕ := 2 ^ p
  let M : ℕ := 2 ^ (p - 1)
  have hN4 : 4 ∣ N := by
    refine ⟨2 ^ (p - 2), ?_⟩
    dsimp [N]
    have hp2 : p = (p - 2) + 2 := by omega
    conv_lhs => rw [hp2, pow_add]
    ring
  have hN_eq : N = 2 * M := by
    dsimp [N, M]
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ]
    ring
  have hM_even : Even M := by
    refine ⟨2 ^ (p - 2), ?_⟩
    dsimp [M]
    have hp2 : p - 1 = (p - 2) + 1 := by omega
    conv_lhs => rw [hp2, pow_succ]
    ring
  have hN_even : Even N := ⟨M, by omega⟩
  have hm_ge : 4 ≤ 2 * N := by
    have : 4 ≤ N := Nat.le_of_dvd (Nat.two_pow_pos p) hN4
    omega
  have h2M : 2 * M + 2 * M = 2 * N := by omega
  -- Step 1: lift `q_{X×X}^*(y^M × y^M)` to `G : |Sing(X × X)| → E₁`.
  let xMM : SingCohomology (X × X) (2 * N) :=
    cohomologyCast h2M (crossProd (2 * M) (2 * M) (cupPowEven CP.y M) (cupPowEven CP.y M))
  obtain ⟨f, hf⟩ := rep_on_cwApprox (X × X) (2 * N) (by omega) ι xMM
  have hcoord : ∀ j : Fin 2,
      Nonempty (ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet (X × X))) (k₁ (emBasepoint (2 * N)) j))
        (((emProdProj (2 * N) 1 j).comp k₁).comp f)) := by
    intro j
    apply emNull_to_point (singSimpSet (X × X)) (2 * N + 2 ^ j.1)
      (by have := Nat.two_pow_pos j.1; omega) ι
    rw [cohomologyMap_comp, LinearMap.comp_apply, hk₁ j,
      ← hS.natural (2 ^ j.1) f (2 * N) (ι.ι (2 * N)), hf,
      hS.natural (2 ^ j.1) (geomRealCounit (X × X)) (2 * N) xMM]
    have hsq0 : S.sq (2 ^ j.1) (2 * N) xMM = 0 := by
      unfold xMM
      have hcast : ∀ {a b : ℕ} (h : a = b) (x : SingCohomology (X × X) a),
          S.sq (2 ^ j.1) b (cohomologyCast h x) =
          cohomologyCast (by omega : a + 2 ^ j.1 = b + 2 ^ j.1) (S.sq (2 ^ j.1) a x) := by
        intro a b h x; subst h; rfl
      rw [hcast h2M _, cp_y_even_cross_sq_two_pow_eq_zero hS hCP M hM_even j.1 (by omega), map_zero]
    rw [hsq0, map_zero]
  let H : ∀ j : Fin 2, ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet (X × X))) (k₁ (emBasepoint (2 * N)) j))
      (((emProdProj (2 * N) 1 j).comp k₁).comp f) :=
    fun j => Classical.choice (hcoord j)
  let pathOf : GeomReal (singSimpSet (X × X)) → C(unitInterval, TargetProd2 (2 * N)) := fun z =>
    ⟨fun t j => H j (t, z), continuous_pi fun j =>
      (H j).continuous.comp (continuous_id.prod_mk continuous_const)⟩
  have hpathOf : Continuous pathOf :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun j =>
      (H j).continuous.comp (continuous_snd.prod_mk continuous_fst))
  let G : C(GeomReal (singSimpSet (X × X)), HomotopyFiber k₁ (k₁ (emBasepoint (2 * N)))) :=
    ⟨fun z => ⟨(f z, pathOf z),
      ⟨funext fun j => (H j).map_zero_left z, funext fun j => (H j).map_one_left z⟩⟩,
     (f.continuous.prod_mk hpathOf).subtype_mk _⟩
  have hGp : (homotopyFiberProj k₁ (k₁ (emBasepoint (2 * N)))).comp G = f := by ext z; rfl
  -- Step 2: compare `g₁` with `G ∘ |Sing(Δ)|`.
  let Δ_cw : C(GeomReal (singSimpSet X), GeomReal (singSimpSet (X × X))) :=
    geomRealMap (singSimpMap (diagMap X))
  have hΔx : cohomologyMap (diagMap X) (2 * N) xMM = cupPowEven CP.y N := by
    unfold xMM crossProd
    rw [cohomologyCast_natural, cupProduct_natural]
    have hc1 : cohomologyMap (diagMap X) (2 * M)
        (cohomologyMap ContinuousMap.fst (2 * M) (cupPowEven CP.y M)) = cupPowEven CP.y M := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
    have hc2 : cohomologyMap (diagMap X) (2 * M)
        (cohomologyMap ContinuousMap.snd (2 * M) (cupPowEven CP.y M)) = cupPowEven CP.y M := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      change cohomologyMap (ContinuousMap.id _) _ _ = _; rw [cohomologyMap_id]; rfl
    rw [hc1, hc2, cp_cupPowEven_add CP.y M M, cohomologyCast_trans]
    have hfin : ∀ {b : ℕ} (hb : b = N),
        cohomologyCast (by omega : 2 * b = 2 * N) (cupPowEven CP.y b) = cupPowEven CP.y N := by
      intro b hb; subst hb; rfl
    exact hfin (by omega)
  have hEqΔ : cohomologyMap ((homotopyFiberProj k₁ _).comp (G.comp Δ_cw)) (2 * N) (ι.ι (2 * N)) =
      cohomologyMap ((homotopyFiberProj k₁ _).comp g₁) (2 * N) (ι.ι (2 * N)) := by
    have hL : (homotopyFiberProj k₁ _).comp (G.comp Δ_cw) = f.comp Δ_cw := by
      rw [← ContinuousMap.comp_assoc, hGp]
    rw [hL, cohomologyMap_comp, LinearMap.comp_apply, hf, ← LinearMap.comp_apply,
      ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply,
      hΔx, hg₁]
  obtain ⟨u₀, u₁, huΔ⟩ := twoStage_lift_diff_deg_plus2 S σ hS hσ ι hCP (2 * N) hm_ge k₁
    (singSimpSet X) (G.comp Δ_cw) g₁ hEqΔ w
  obtain ⟨u₀', hu₀'⟩ := (counit_cohomology_bijective X (2 * N)).2 u₀
  obtain ⟨u₁', hu₁'⟩ := (counit_cohomology_bijective X (2 * N + 1)).2 u₁
  haveI : Subsingleton (SingCohomology X (2 * N + 1)) := hCP.odd_subsingleton N
  have hsq2_u₀ : S.sq 2 (2 * N) u₀ = 0 := by
    rw [← hu₀', hS.natural, cp_even_sq2_eq_zero hCP N hN_even u₀', map_zero]
  have hsq1_u₁ : S.sq 1 (2 * N + 1) u₁ = 0 := by
    rw [← hu₁', Subsingleton.elim u₁' 0, map_zero, map_zero]
  -- Step 3: compare `G` with `G ∘ |Sing(T)|`.
  let T_cw : C(GeomReal (singSimpSet (X × X)), GeomReal (singSimpSet (X × X))) :=
    geomRealMap (singSimpMap (swapMap X))
  have hTx : cohomologyMap (swapMap X) (2 * N) xMM = xMM := by
    unfold xMM crossProd
    rw [cohomologyCast_natural, cupProduct_natural]
    have hc1 : cohomologyMap (swapMap X) (2 * M)
        (cohomologyMap ContinuousMap.fst (2 * M) (cupPowEven CP.y M)) =
        cohomologyMap ContinuousMap.snd (2 * M) (cupPowEven CP.y M) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    have hc2 : cohomologyMap (swapMap X) (2 * M)
        (cohomologyMap ContinuousMap.snd (2 * M) (cupPowEven CP.y M)) =
        cohomologyMap ContinuousMap.fst (2 * M) (cupPowEven CP.y M) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [hc1, hc2, cupProduct_comm]; rfl
  have hEqT : cohomologyMap ((homotopyFiberProj k₁ _).comp G) (2 * N) (ι.ι (2 * N)) =
      cohomologyMap ((homotopyFiberProj k₁ _).comp (G.comp T_cw)) (2 * N) (ι.ι (2 * N)) := by
    have hR : (homotopyFiberProj k₁ _).comp (G.comp T_cw) = f.comp T_cw := by
      rw [← ContinuousMap.comp_assoc, hGp]
    rw [hGp, hR, cohomologyMap_comp, LinearMap.comp_apply, hf, ← LinearMap.comp_apply,
      ← cohomologyMap_comp, counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply, hTx]
  obtain ⟨v₀, v₁, hvT⟩ := twoStage_lift_diff_deg_plus2 S σ hS hσ ι hCP (2 * N) hm_ge k₁
    (singSimpSet (X × X)) G (G.comp T_cw) hEqT w
  obtain ⟨z, hz⟩ := (counit_cohomology_bijective (X × X) (2 * N + 2)).2 (cohomologyMap G (2 * N + 2) w)
  obtain ⟨v₀', hv₀'⟩ := (counit_cohomology_bijective (X × X) (2 * N)).2 v₀
  obtain ⟨v₁', hv₁'⟩ := (counit_cohomology_bijective (X × X) (2 * N + 1)).2 v₁
  have hv₁0 : v₁' = 0 := cp_prod_odd_zero hCP N v₁'
  have hswap : cohomologyMap (swapMap X) (2 * N + 2) z = z + S.sq 2 (2 * N) v₀' := by
    apply (counit_cohomology_bijective (X × X) (2 * N + 2)).1
    have hnat : cohomologyMap (geomRealCounit (X × X)) (2 * N + 2) (S.sq 2 (2 * N) v₀') =
        S.sq 2 (2 * N) (cohomologyMap (geomRealCounit (X × X)) (2 * N) v₀') := by
      symm; apply hS.natural
    rw [map_add, hnat, hv₀', hz, ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← counit_comp_singMap, cohomologyMap_comp, LinearMap.comp_apply, hz,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hvT, ← hv₁', hv₁0, map_zero, map_zero, add_zero]
  -- Step 4: conclude `g₁*(w) = q_X*(Δ*(z)) = 0`.
  have hdiag0 : cohomologyMap (diagMap X) (2 * N + 2) z = 0 :=
    cp_prod_diag_zero_of_four_dvd hS hCP N hN4 z v₀' hswap
  change cohomologyMap g₁ (2 * N + 2) w = 0
  rw [huΔ, hsq2_u₀, hsq1_u₁, add_zero, add_zero, cohomologyMap_comp, LinearMap.comp_apply,
    ← hz, ← LinearMap.comp_apply, ← cohomologyMap_comp, counit_comp_singMap,
    cohomologyMap_comp, LinearMap.comp_apply, hdiag0, map_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.Basic
