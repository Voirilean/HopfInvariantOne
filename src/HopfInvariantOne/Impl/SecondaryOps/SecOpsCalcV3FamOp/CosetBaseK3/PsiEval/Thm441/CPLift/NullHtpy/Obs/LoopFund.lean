import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism

/-!
# Loop-Space Fundamental Class and Prism Map on `Ω(emSpace (p + 1), b₀)`

Constructs:
1. `loopFundClass ι p hp b₀ ∈ H^p(Ω(emSpace (p + 1), b₀); ℤ₂)` as the desuspension of
   `evalLoop^*(ι_{p+1})` via the natural suspension isomorphism `suspCohomMap p`.
2. `etaEMLoop p hp b₀ : C(emSpace p, Ω(emSpace (p + 1), b₀))` sending `emBasepoint p` strictly to
   `constLoop b₀` and pulling back `loopFundClass ι p hp b₀` to `ι.ι p`, by composing the
   suspension-adjoint map `etaEMBase` of `suspEps p` with the H-space translation `emAdd (p+1) (·, b₀)`.
3. `gFundLoop k b₀ : C(I × Δ^k, Ω(emSpace (k + 2), b₀))` as `(etaEMLoop (k + 1) _ b₀).comp (gFund k)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq (suspCohomMap_bijective)
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat (suspCohomMap_natural)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass hiding zeroEMCocycle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction hiding zeroEMCocycle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism

/-- The canonical `p`-dimensional cohomology class on `Ω(emSpace (p + 1), b₀)` whose suspension
is `evalLoop^*(ι_{p+1})`. -/
noncomputable def loopFundClass (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p)
    (b₀ : emSpace (p + 1)) : SingCohomology (LoopSpace (emSpace (p + 1)) b₀) p :=
  (LinearEquiv.ofBijective (suspCohomMap (X := LoopSpace (emSpace (p + 1)) b₀) p)
    (suspCohomMap_bijective p hp)).symm
    (cohomologyMap (evalLoop (emSpace (p + 1)) b₀) (p + 1) (ι.ι (p + 1)))

lemma suspCohomMap_loopFundClass (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p)
    (b₀ : emSpace (p + 1)) :
    suspCohomMap p (loopFundClass ι p hp b₀) =
      cohomologyMap (evalLoop (emSpace (p + 1)) b₀) (p + 1) (ι.ι (p + 1)) :=
  (LinearEquiv.ofBijective (suspCohomMap (X := LoopSpace (emSpace (p + 1)) b₀) p)
    (suspCohomMap_bijective p hp)).apply_symm_apply _

lemma cohomologyMap_loopFundClass_eq_zero_iff (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p)
    (b₀ : emSpace (p + 1)) {X : Type} [TopologicalSpace X]
    (g : C(X, LoopSpace (emSpace (p + 1)) b₀)) :
    cohomologyMap g p (loopFundClass ι p hp b₀) = 0 ↔
      cohomologyMap ((evalLoop (emSpace (p + 1)) b₀).comp (suspMap g)) (p + 1) (ι.ι (p + 1)) = 0 := by
  have hinj := (suspCohomMap_bijective (X := X) p hp).1
  constructor
  · intro h0
    have h := congrArg (suspCohomMap (X := X) p) h0
    rw [map_zero, suspCohomMap_natural, suspCohomMap_loopFundClass] at h
    simpa only [cohomologyMap_comp, LinearMap.comp_apply] using h
  · intro h0
    apply hinj
    rw [map_zero, suspCohomMap_natural, suspCohomMap_loopFundClass]
    simpa only [cohomologyMap_comp, LinearMap.comp_apply] using h0

/-! ### `suspEps` poles, basepoint, and cohomology pullback -/

lemma suspEps_pole_zero (n : ℕ) (x : emSpace n) :
    suspEps n (Quot.mk (SuspRel (X := emSpace n)) (x, 0)) =
      Specs.SecOpsCosetModelSplit.emBasepoint (n + 1) := by
  obtain ⟨⟨⟨k, y⟩, u⟩, rfl⟩ := Quot.exists_rep x
  change epsRaw n (⟨⟨k, y⟩, u⟩, 0) = SqUniqueEMExist.Susp.emBasepoint (n + 1)
  dsimp only [epsRaw]
  rw [coneMap_zero k u]
  have h1 := Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _
    (SimplexCategory.δ (Fin.last (k + 1))) (suspCocycle y) u)
  rw [suspCocycle_last_face] at h1
  exact h1.symm.trans (emSpace_zero_eq_basepoint (n + 1) k u)

lemma suspEps_pole_one (n : ℕ) (x : emSpace n) :
    suspEps n (Quot.mk (SuspRel (X := emSpace n)) (x, 1)) =
      Specs.SecOpsCosetModelSplit.emBasepoint (n + 1) := by
  obtain ⟨⟨⟨k, y⟩, u⟩, rfl⟩ := Quot.exists_rep x
  change epsRaw n (⟨⟨k, y⟩, u⟩, 1) = SqUniqueEMExist.Susp.emBasepoint (n + 1)
  dsimp only [epsRaw]
  rw [coneMap_one k u]
  have hglue := Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _
    (constLastHom (k + 1)) (suspCocycle y) SqUniqueEMExist.Susp.stdSimplexZeroPt)
  have hsub : (emSimpSet (n + 1)).map (constLastHom (k + 1)) (suspCocycle y) =
      zeroCocycle (n + 1) 0 :=
    emCocycle_eq_zero_of_lt (Nat.succ_pos n) _
  rw [hsub] at hglue
  exact hglue.symm

lemma suspEps_basepoint (p : ℕ) (hp : 1 ≤ p) (t : unitInterval) :
    suspEps p (Quot.mk (SuspRel (X := emSpace p))
      (Specs.SecOpsCosetModelSplit.emBasepoint p, t)) =
      Specs.SecOpsCosetModelSplit.emBasepoint (p + 1) := by
  change epsRaw p (⟨⟨0, emZeroCocycle p⟩, Specs.SecOpsCosetModelSplit.stdSimplexZeroPt⟩, t) =
    SqUniqueEMExist.Susp.emBasepoint (p + 1)
  dsimp only [epsRaw]
  have hz : suspCocycle (emZeroCocycle p) = zeroCocycle (p + 1) 1 :=
    emCocycle_eq_zero_of_lt (by omega : 1 < p + 1) _
  rw [hz]
  exact emSpace_zero_eq_basepoint (p + 1) 1 _

private lemma suspEps_cohomologyMap_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (ι_next : SingCohomology (emSpace (n + 1)) (n + 1))
    (hι : geomRealUnitCohom (emSimpSet (n + 1)) (n + 1) ι_next = emFundSimpClass (n + 1)) :
    cohomologyMap (suspEps n) (n + 1) ι_next ≠ 0 := by
  intro hzero
  induction ι_next using Submodule.Quotient.induction_on with
  | H c =>
    have hmem_sing :
        (⟨cochainPullback (suspEps n) (n + 1) c.1, by
          change coboundary _ (n + 1) (cochainPullback (suspEps n) (n + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]⟩ :
          LinearMap.ker (coboundary (Suspension (emSpace n)) (n + 1))) ∈
        LinearMap.range (coboundaryToKer (Suspension (emSpace n)) n) :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨ψ, hψ⟩ := hmem_sing
    have hψ_eval : ∀ σ : SingSimplex (Suspension (emSpace n)) (n + 1),
        c.1 ((suspEps n).comp σ) = ∑ i : Fin (n + 2), ψ (σ.comp (faceMap i)) := fun σ =>
      (congrArg (fun x => x.1 σ) hψ).symm
    have hsum_zero : c.1 ((suspEps n).comp (sigmaTop n)) + c.1 ((suspEps n).comp (sigmaDeg n)) = 0 := by
      rw [hψ_eval (sigmaTop n), hψ_eval (sigmaDeg n)]
      have hface_eq :
          (∑ i : Fin (n + 2), ψ ((sigmaTop n).comp (faceMap i))) =
          (∑ i : Fin (n + 2), ψ ((sigmaDeg n).comp (faceMap i))) :=
        Finset.sum_congr rfl fun i _ => congrArg ψ (sigmaTop_face_eq_sigmaDeg_face n hn i)
      rw [hface_eq]; exact CharTwo.add_self_eq_zero _
    have hc_simp : simpCoboundary (singSimpSet (GeomReal (emSimpSet (n + 1)))) (n + 1) c.1 = 0 :=
      c.2
    have hmem_simp :
        (⟨simpCochainPullback (geomRealUnit (emSimpSet (n + 1))) (n + 1) c.1, by
          change simpCoboundary _ (n + 1) _ = 0
          rw [simpCoboundary_pullback, hc_simp, map_zero]⟩ - emFundSimpCocycle (n + 1) :
          LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) (n + 1))) ∈
        LinearMap.range (simpCoboundaryToKer (emSimpSet (n + 1)) n) :=
      (Submodule.Quotient.eq _).mp hι
    obtain ⟨η, hη⟩ := hmem_simp
    have hη_eval : ∀ x : EMCocycle (n + 1) (n + 1),
        c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) x) -
          x.1 (𝟙 (SimplexCategory.mk (n + 1))) =
        ∑ i : Fin (n + 2), η ((emSimpSet (n + 1)).map (SimplexCategory.δ i) x) := fun x =>
      (congrArg (fun z => z.1 x) hη).symm
    have hface_const : ∀ x : EMCocycle (n + 1) (n + 1), ∀ i : Fin (n + 2),
        (emSimpSet (n + 1)).map (SimplexCategory.δ i) x = zeroCocycle (n + 1) n :=
      fun _ _ => emCocycle_eq_zero_of_lt (Nat.lt_succ_self n) _
    have htop_eval : c.1 ((suspEps n).comp (sigmaTop n)) =
        1 + ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := by
      rw [suspEps_comp_sigmaTop]
      have h := hη_eval (topCocycle (n + 1))
      have h1 : (topCocycle (n + 1)).1 (𝟙 (SimplexCategory.mk (n + 1))) = 1 := by simp [topCocycle]
      rw [h1] at h; simp only [hface_const] at h
      calc c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1)))
          = (c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1))) - 1) + 1 := by
            abel
        _ = (∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n)) + 1 := by rw [h]
        _ = 1 + ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := add_comm _ _
    have hdeg_eval : c.1 ((suspEps n).comp (sigmaDeg n)) =
        ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := by
      rw [suspEps_comp_sigmaDeg]
      have h := hη_eval (zeroCocycle (n + 1) (n + 1))
      have h0 : (zeroCocycle (n + 1) (n + 1)).1 (𝟙 (SimplexCategory.mk (n + 1))) = 0 := rfl
      rw [h0, sub_zero] at h; simp only [hface_const] at h; exact h
    rw [htop_eval, hdeg_eval, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsum_zero
    exact one_ne_zero hsum_zero

lemma suspEps_pullback_eq_suspCohomMap (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p) :
    cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) = suspCohomMap p (ι.ι p) := by
  let e := LinearEquiv.ofBijective (suspCohomMap (X := emSpace p) p) (suspCohomMap_bijective p hp)
  set y : SingCohomology (emSpace p) p := e.symm (cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)))
  have hy : suspCohomMap p y = cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) :=
    e.apply_symm_apply _
  have hbij := geomRealCohomIso (emSimpSet p) p
  rcases (emFundSimpClass_spec p hp).2 (geomRealUnitCohom (emSimpSet p) p y) with h0 | h1
  · exfalso
    have hy0 : y = 0 := hbij.1 (by rw [h0, map_zero])
    exact suspEps_cohomologyMap_ne_zero p hp (ι.ι (p + 1)) (ι.hι (p + 1))
      (by rw [← hy, hy0, map_zero])
  · have hy1 : y = ι.ι p := hbij.1 (by rw [h1, ι.hι p])
    rw [← hy, hy1]

/-! ### Basepoint-preserving adjoint map `etaEMLoop` and H-space translation -/

/-- The suspension-adjoint map `emSpace p → Ω(emSpace (p + 1), emBasepoint (p + 1))`. -/
noncomputable def etaEMBase (p : ℕ) :
    C(emSpace p, LoopSpace (emSpace (p + 1)) (Specs.SecOpsCosetModelSplit.emBasepoint (p + 1))) where
  toFun x :=
    ⟨ContinuousMap.curry ((suspEps p).comp ⟨Quot.mk (SuspRel (X := emSpace p)), continuous_quot_mk⟩) x,
     suspEps_pole_zero p x, suspEps_pole_one p x⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (ContinuousMap.curry
        ((suspEps p).comp ⟨Quot.mk (SuspRel (X := emSpace p)), continuous_quot_mk⟩)).continuous _

lemma evalLoop_comp_suspMap_etaEMBase (p : ℕ) :
    (evalLoop (emSpace (p + 1)) (Specs.SecOpsCosetModelSplit.emBasepoint (p + 1))).comp
      (suspMap (etaEMBase p)) = suspEps p := by
  ext z
  refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
  simp [evalLoop, suspMap, etaEMBase]

private lemma emAdd_zero_left (n : ℕ) (x : emSpace n) :
    emAdd n (Specs.SecOpsCosetModelSplit.emBasepoint n, x) = x := by
  let S := emSimpSet n
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle n d
  refine Quot.inductionOn x fun ⟨⟨d, c⟩, t⟩ => ?_
  let z : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (zeroEMCocycle n d, c)⟩, t⟩
  have hfrom : geomRealProdFromSimp S z =
      (Specs.SecOpsCosetModelSplit.emBasepoint n, Quot.mk (GeomRealRel S) ⟨⟨d, c⟩, t⟩) := by
    apply Prod.ext
    · exact (geomRealUnit_zeroEMCocycle n d t).trans (emBasepoint_pin_eq n)
    · rfl
  change geomRealMap (emAddSimp n) (geomRealProdToSimp S hfin (Specs.SecOpsCosetModelSplit.emBasepoint n, _)) = _
  rw [← hfrom, geomRealProdToSimp_fromSimp S hfin z]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle (zeroEMCocycle n d) c⟩, t⟩ = _
  have hadd : addEMCocycle (zeroEMCocycle n d) c = c := by
    apply Subtype.ext; funext α; exact zero_add (c.1 α)
  rw [hadd]

/-- H-space translation `x ↦ emAdd n (x, b₀)` on `emSpace n`. -/
noncomputable def translateEM (n : ℕ) (b₀ : emSpace n) : C(emSpace n, emSpace n) :=
  (emAdd n).comp (ContinuousMap.prodMk (ContinuousMap.id (emSpace n)) (ContinuousMap.const (emSpace n) b₀))

private lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology Y n) :
    cohomologyMap (ContinuousMap.const X y₀) n x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hfac : ContinuousMap.const X y₀ =
      (ContinuousMap.const PUnit.{1} y₀).comp (ContinuousMap.const X PUnit.unit) := by
    ext _; rfl
  rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
  haveI := subsingleton_singCohomology_punit_succ k
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} y₀) (k + 1) x) 0, map_zero]

private lemma cohomologyMap_emAdd_eq (ι : EMFundClasses) (n : ℕ) :
    cohomologyMap (emAdd n) n (ι.ι n) =
      cohomologyMap ContinuousMap.fst n (ι.ι n) + cohomologyMap ContinuousMap.snd n (ι.ι n) := by
  let S := emSimpSet n
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle n d
  let Φ : C(GeomReal (simpProd S S), emSpace n × emSpace n) := geomRealProdFromSimp S
  let Ψ : C(emSpace n × emSpace n, GeomReal (simpProd S S)) := geomRealProdToSimp S hfin
  have hΦΨ : Φ.comp Ψ = ContinuousMap.id (emSpace n × emSpace n) :=
    ContinuousMap.ext (geomRealProdFromSimp_toSimp S hfin)
  have hΦ_inj : Function.Injective (cohomologyMap Φ n) := by
    intro x y hxy
    have hcomp : ∀ z : SingCohomology (emSpace n × emSpace n) n,
        cohomologyMap Ψ n (cohomologyMap Φ n z) = z := fun z => by
      have hc := congrArg (fun f => f z) (cohomologyMap_comp Φ Ψ n).symm
      simp only [LinearMap.comp_apply, hΦΨ] at hc
      rw [hc]
      cases n with
      | zero => apply Subtype.ext; ext σ; rfl
      | succ k =>
        refine Submodule.Quotient.induction_on _ z fun c => ?_
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
    rw [← hcomp x, ← hcomp y, hxy]
  apply hΦ_inj
  apply (geomRealCohomIso (simpProd S S) n).1
  have hadd_comp : (emAdd n).comp Φ = geomRealMap (emAddSimp n) := by
    ext z; change geomRealMap (emAddSimp n) (Ψ (Φ z)) = geomRealMap (emAddSimp n) z
    rw [show Ψ (Φ z) = z from geomRealProdToSimp_fromSimp S hfin z]
  have hLHS : geomRealUnitCohom (simpProd S S) n (cohomologyMap Φ n (cohomologyMap (emAdd n) n (ι.ι n))) =
      simpCohomologyMap (emAddSimp n) n (emFundSimpClass n) := by
    have h1 : cohomologyMap Φ n (cohomologyMap (emAdd n) n (ι.ι n)) =
        cohomologyMap ((emAdd n).comp Φ) n (ι.ι n) := by rw [cohomologyMap_comp]; rfl
    rw [h1, hadd_comp, geomRealUnitCohom_natural, ι.hι n]
  have hRHS : geomRealUnitCohom (simpProd S S) n
      (cohomologyMap Φ n (cohomologyMap ContinuousMap.fst n (ι.ι n) +
        cohomologyMap ContinuousMap.snd n (ι.ι n))) =
      simpCohomologyMap (simpProj1 S S) n (emFundSimpClass n) +
        simpCohomologyMap (simpProj2 S S) n (emFundSimpClass n) := by
    rw [map_add, map_add]
    have h1 : cohomologyMap Φ n (cohomologyMap ContinuousMap.fst n (ι.ι n)) =
        cohomologyMap (ContinuousMap.fst.comp Φ) n (ι.ι n) := by rw [cohomologyMap_comp]; rfl
    have h2 : cohomologyMap Φ n (cohomologyMap ContinuousMap.snd n (ι.ι n)) =
        cohomologyMap (ContinuousMap.snd.comp Φ) n (ι.ι n) := by rw [cohomologyMap_comp]; rfl
    rw [h1, h2]
    change geomRealUnitCohom (simpProd S S) n (cohomologyMap (geomRealMap (simpProj1 S S)) n (ι.ι n)) +
        geomRealUnitCohom (simpProd S S) n (cohomologyMap (geomRealMap (simpProj2 S S)) n (ι.ι n)) = _
    rw [geomRealUnitCohom_natural, geomRealUnitCohom_natural, ι.hι n]
  rw [hLHS, hRHS]
  cases n with
  | zero => apply Subtype.ext; ext p; rfl
  | succ k =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext p; rfl

lemma cohomologyMap_translateEM (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n) (b₀ : emSpace n) :
    cohomologyMap (translateEM n b₀) n (ι.ι n) = ι.ι n := by
  let j : C(emSpace n, emSpace n × emSpace n) :=
    ContinuousMap.prodMk (ContinuousMap.id (emSpace n)) (ContinuousMap.const (emSpace n) b₀)
  change cohomologyMap ((emAdd n).comp j) n (ι.ι n) = ι.ι n
  rw [cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_emAdd_eq ι n, map_add]
  have h1 : cohomologyMap j n (cohomologyMap ContinuousMap.fst n (ι.ι n)) = ι.ι n := by
    have hc : cohomologyMap j n (cohomologyMap ContinuousMap.fst n (ι.ι n)) =
        cohomologyMap (ContinuousMap.id (emSpace n)) n (ι.ι n) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [hc]
    cases n with
    | zero => omega
    | succ k =>
      refine Submodule.Quotient.induction_on _ (ι.ι (k + 1)) fun c => ?_
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
  have h2 : cohomologyMap j n (cohomologyMap ContinuousMap.snd n (ι.ι n)) = 0 := by
    have hc : cohomologyMap j n (cohomologyMap ContinuousMap.snd n (ι.ι n)) =
        cohomologyMap (ContinuousMap.const (emSpace n) b₀) n (ι.ι n) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [hc, cohomologyMap_const_eq_zero b₀ n hn (ι.ι n)]
  rw [h1, h2, add_zero]

/-- Loop-space translation `Ω(emSpace n, emBasepoint n) → Ω(emSpace n, b₀)`. -/
noncomputable def translateLoop (n : ℕ) (b₀ : emSpace n) :
    C(LoopSpace (emSpace n) (Specs.SecOpsCosetModelSplit.emBasepoint n), LoopSpace (emSpace n) b₀) where
  toFun γ :=
    ⟨(translateEM n b₀).comp γ.1,
     by change emAdd n (γ.1 0, b₀) = b₀; rw [γ.2.1, emAdd_zero_left],
     by change emAdd n (γ.1 1, b₀) = b₀; rw [γ.2.2, emAdd_zero_left]⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((ContinuousMap.continuous_postcomp (translateEM n b₀)).comp continuous_subtype_val) _

/-- Basepoint-preserving fundamental map `emSpace p → Ω(emSpace (p + 1), b₀)`. -/
noncomputable def etaEMLoop (p : ℕ) (b₀ : emSpace (p + 1)) :
    C(emSpace p, LoopSpace (emSpace (p + 1)) b₀) :=
  (translateLoop (p + 1) b₀).comp (etaEMBase p)

lemma etaEMLoop_basepoint (p : ℕ) (hp : 1 ≤ p) (b₀ : emSpace (p + 1)) :
    etaEMLoop p b₀ (Specs.SecOpsCosetModelSplit.emBasepoint p) = constLoop b₀ := by
  apply Subtype.ext; ext t
  change emAdd (p + 1) (suspEps p (Quot.mk (SuspRel (X := emSpace p))
    (Specs.SecOpsCosetModelSplit.emBasepoint p, t)), b₀) = b₀
  rw [suspEps_basepoint p hp t, emAdd_zero_left]

lemma cohomologyMap_etaEMLoop (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p) (b₀ : emSpace (p + 1)) :
    cohomologyMap (etaEMLoop p b₀) p (loopFundClass ι p hp b₀) = ι.ι p := by
  apply (suspCohomMap_bijective (X := emSpace p) p hp).1
  rw [suspCohomMap_natural, suspCohomMap_loopFundClass]
  have hcomp : ((evalLoop (emSpace (p + 1)) b₀).comp (suspMap (etaEMLoop p b₀))) =
      (translateEM (p + 1) b₀).comp (suspEps p) := by
    ext z; refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp [evalLoop, suspMap, etaEMLoop, translateLoop, etaEMBase]
  have h1 : cohomologyMap (suspMap (etaEMLoop p b₀)) (p + 1)
      (cohomologyMap (evalLoop (emSpace (p + 1)) b₀) (p + 1) (ι.ι (p + 1))) =
      cohomologyMap ((evalLoop (emSpace (p + 1)) b₀).comp (suspMap (etaEMLoop p b₀))) (p + 1)
        (ι.ι (p + 1)) := by
    rw [cohomologyMap_comp]; rfl
  rw [h1, hcomp, cohomologyMap_comp, LinearMap.comp_apply,
    cohomologyMap_translateEM ι (p + 1) (by omega) b₀, suspEps_pullback_eq_suspCohomMap ι p hp]

/-- Fundamental prism self-homotopy `I × Δ^k → Ω(emSpace (k + 2), b₀)`. -/
noncomputable def gFundLoop (k : ℕ) (b₀ : emSpace (k + 2)) :
    C(unitInterval × StdSimplex k, LoopSpace (emSpace (k + 2)) b₀) :=
  (etaEMLoop (k + 1) b₀).comp (gFund k)

lemma gFundLoop_zero (k : ℕ) (b₀ : emSpace (k + 2)) (t : StdSimplex k) :
    gFundLoop k b₀ (0, t) = constLoop b₀ := by
  change etaEMLoop (k + 1) b₀ (gFund k (0, t)) = constLoop b₀
  rw [gFund_zero k t, etaEMLoop_basepoint (k + 1) (Nat.succ_pos k) b₀]

lemma gFundLoop_one (k : ℕ) (b₀ : emSpace (k + 2)) (t : StdSimplex k) :
    gFundLoop k b₀ (1, t) = constLoop b₀ := by
  change etaEMLoop (k + 1) b₀ (gFund k (1, t)) = constLoop b₀
  rw [gFund_one k t, etaEMLoop_basepoint (k + 1) (Nat.succ_pos k) b₀]

lemma gFundLoop_bdry (k : ℕ) (b₀ : emSpace (k + 2)) (s : unitInterval) (t : StdSimplex k)
    (ht : ∃ i : Fin (k + 1), t.1 i = 0) :
    gFundLoop k b₀ (s, t) = constLoop b₀ := by
  change etaEMLoop (k + 1) b₀ (gFund k (s, t)) = constLoop b₀
  rw [gFund_bdry k s t ht, etaEMLoop_basepoint (k + 1) (Nat.succ_pos k) b₀]

lemma gFundLoop_prism_zero (k : ℕ) (b₀ : emSpace (k + 2)) (t : StdSimplex (k + 1)) :
    gFundLoop k b₀ (prismTime 0 t, degenMap 0 t) =
      etaEMLoop (k + 1) b₀ (emSimplexMap (oneEMSimplex (k + 1)) t) := by
  change etaEMLoop (k + 1) b₀ (gFund k (prismTime 0 t, degenMap 0 t)) = _
  rw [gFund_prism_zero k t]

lemma gFundLoop_prism_ne_zero (k : ℕ) (b₀ : emSpace (k + 2)) (j : Fin (k + 1)) (hj : j ≠ 0)
    (t : StdSimplex (k + 1)) :
    gFundLoop k b₀ (prismTime j t, degenMap j t) = constLoop b₀ := by
  change etaEMLoop (k + 1) b₀ (gFund k (prismTime j t, degenMap j t)) = constLoop b₀
  rw [gFund_prism_ne_zero k j hj t, etaEMLoop_basepoint (k + 1) (Nat.succ_pos k) b₀]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
