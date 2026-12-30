import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspSimp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspFHomotopy

/-!
# Compatible suspension tower maps on `HomotopyFiber kMap` (`KMapSuspTowerExistsK2`)

Constructs compatible suspension maps `suspE : Σ E_m → E_{m+1}` and `suspF : Σ F_m → F_{m+1}`
for any classifying map family `kMap : K(ℤ₂, m) → ∏_{r ≤ J} K(ℤ₂, m + 2^r)` realizing
`Sq^{2^r}(ι_m)`, proving `hsuspE_proj`, `hsusp_comm`, and `hsuspF_loop`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.Basic

open HopfInvariantOne.Specs.ConeRelAux (cohomologyMap_id cohomologyMap_comp)
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspSimp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspFHomotopy

private abbrev KSpace (m J : ℕ) : Type :=
  ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)

private def eBase (m J : ℕ) : KSpace m J :=
  fun r => Specs.SecOpsCosetModelSplit.emBasepoint (m + 2 ^ r.1)

private def emCast {a b : ℕ} (h : a = b) : C(emSpace a, emSpace b) :=
  h ▸ ContinuousMap.id (emSpace a)

private lemma emCast_basepoint {a b : ℕ} (h : a = b) :
    emCast h (Specs.SecOpsCosetModelSplit.emBasepoint a) =
      Specs.SecOpsCosetModelSplit.emBasepoint b := by
  subst h; rfl

private lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cohomologyMap_emCast_fund (ι : EMFundClasses) {a b : ℕ} (h : a = b) :
    cohomologyMap (emCast h) b (ι.ι b) = cohomologyCast h (ι.ι a) := by
  subst h; exact congrFun (congrArg DFunLike.coe (cohomologyMap_id a)) (ι.ι a)

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {a : ℕ}
    (x : SingCohomology X a) : cohomologyCast rfl x = x := rfl

private lemma susp_cast {X : Type} [TopologicalSpace X]
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : SingCohomology X a) :
    σ.susp b hb (cohomologyCast h x) =
      cohomologyCast (by omega : a + 1 = b + 1) (σ.susp a ha x) := by
  subst h; rfl

private noncomputable def epsK (m J : ℕ) : C(Suspension (KSpace m J), KSpace (m + 1) J) where
  toFun z r :=
    emCast (by omega : (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1)
      (suspEps (m + 2 ^ r.1) (suspMap (emProdProj m J r) z))
  continuous_toFun :=
    continuous_pi fun r =>
      (emCast (by omega : (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1)).continuous.comp
        ((suspEps _).continuous.comp (suspMap (emProdProj m J r)).continuous)

private lemma epsK_pole_zero (m J : ℕ) (y : KSpace m J) :
    epsK m J (Quot.mk (SuspRel (X := KSpace m J)) (y, 0)) = eBase (m + 1) J := by
  funext r
  dsimp only [epsK, ContinuousMap.coe_mk, suspMap, emProdProj, eBase]
  rw [suspEps_pole_zero, emCast_basepoint]

private lemma epsK_pole_one (m J : ℕ) (y : KSpace m J) :
    epsK m J (Quot.mk (SuspRel (X := KSpace m J)) (y, 1)) = eBase (m + 1) J := by
  funext r
  dsimp only [epsK, ContinuousMap.coe_mk, suspMap, emProdProj, eBase]
  rw [suspEps_pole_one, emCast_basepoint]

private lemma epsK_basepoint (m J : ℕ) (s : unitInterval) :
    epsK m J (Quot.mk (SuspRel (X := KSpace m J)) (eBase m J, s)) = eBase (m + 1) J := by
  funext r
  dsimp only [epsK, ContinuousMap.coe_mk, suspMap, emProdProj, eBase]
  rw [suspEps_basepoint (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega), emCast_basepoint]

/-- Coordinatewise homotopy `epsK ∘ Σ(kMap m) ≃ kMap (m + 1) ∘ suspEps m`. -/
private noncomputable def kMapSuspHomotopy
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (J m : ℕ) (hm : 1 ≤ m)
    (kMap : ∀ (n : ℕ) (_hn : 1 ≤ n), C(emSpace n, KSpace n J))
    (hkMap : ∀ (n : ℕ) (hn : 1 ≤ n) (r : Fin (J + 1)),
      cohomologyMap ((emProdProj n J r).comp (kMap n hn)) (n + 2 ^ r.1) (ι.ι (n + 2 ^ r.1)) =
        S.sq (2 ^ r.1) n (ι.ι n)) :
    ContinuousMap.Homotopy
      ((epsK m J).comp (suspMap (kMap m hm)))
      ((kMap (m + 1) (by omega)).comp (suspEps m)) := by
  have hm1 : 1 ≤ m + 1 := by omega
  have hcoord : ∀ r : Fin (J + 1),
      ContinuousMap.Homotopic
        ((emProdProj (m + 1) J r).comp ((epsK m J).comp (suspMap (kMap m hm))))
        ((emProdProj (m + 1) J r).comp ((kMap (m + 1) hm1).comp (suspEps m))) := by
    intro r
    apply emSuspHomotopicOfCohomEq ι m ((m + 1) + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
    have hdeg : (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1 := by omega
    have hLmap : (emProdProj (m + 1) J r).comp ((epsK m J).comp (suspMap (kMap m hm))) =
        (emCast hdeg).comp ((suspEps (m + 2 ^ r.1)).comp
          (suspMap ((emProdProj m J r).comp (kMap m hm)))) := by
      ext z; refine Quot.inductionOn z fun ⟨x, s⟩ => by
        dsimp only [emProdProj, epsK, suspMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have hRmap : (emProdProj (m + 1) J r).comp ((kMap (m + 1) hm1).comp (suspEps m)) =
        ((emProdProj (m + 1) J r).comp (kMap (m + 1) hm1)).comp (suspEps m) := rfl
    rw [hLmap, hRmap, cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_emCast_fund ι hdeg, cohomologyMap_cast,
      cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_pullback_eq_susp S σ ι (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega),
      ← hσ.natural ((emProdProj m J r).comp (kMap m hm)) (m + 2 ^ r.1)
        (by have := Nat.two_pow_pos r.1; omega) (ι.ι (m + 2 ^ r.1)),
      hkMap m hm r, hσ.props.susp_sq (2 ^ r.1) m hm (ι.ι m),
      cohomologyMap_comp, LinearMap.comp_apply, hkMap (m + 1) hm1 r,
      ← hS.natural (2 ^ r.1) (suspEps m) (m + 1) (ι.ι (m + 1)),
      suspEps_pullback_eq_susp S σ ι m hm]
  let Hr : ∀ r : Fin (J + 1),
      ContinuousMap.Homotopy
        ((emProdProj (m + 1) J r).comp ((epsK m J).comp (suspMap (kMap m hm))))
        ((emProdProj (m + 1) J r).comp ((kMap (m + 1) hm1).comp (suspEps m))) :=
    fun r => Classical.choice (hcoord r)
  exact
    { toFun := fun q r => Hr r q
      continuous_toFun := continuous_pi fun r => (Hr r).continuous
      map_zero_left := fun z => funext fun r => (Hr r).map_zero_left z
      map_one_left := fun z => funext fun r => (Hr r).map_one_left z }

/-- Basepoint-change conjugation preserves `loopClass`. -/
private lemma cohomologyMap_loopConj_loopClass
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (m J : ℕ) (hm : 1 ≤ m) {y₀ y₁ : KSpace m J} (p : Path y₀ y₁)
    (r : Fin (J + 1)) :
    cohomologyMap (loopConj p) (m + 2 ^ r.1 - 1) (loopClass S σ ι m J hm y₀ r) =
      loopClass S σ ι m J hm y₁ r := by
  have hr : 1 ≤ m + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
  apply (σ.susp (m + 2 ^ r.1 - 1) hr).injective
  rw [hσ.natural (loopConj p) (m + 2 ^ r.1 - 1) hr (loopClass S σ ι m J hm y₀ r)]
  unfold loopClass
  rw [(σ.susp (m + 2 ^ r.1 - 1) hr).apply_symm_apply,
      (σ.susp (m + 2 ^ r.1 - 1) hr).apply_symm_apply,
      cohomologyMap_cast]
  congr 1
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hhom : ContinuousMap.Homotopic
      ((emProdProj m J r).comp ((evalLoop (KSpace m J) y₀).comp (suspMap (loopConj p))))
      ((emProdProj m J r).comp (evalLoop (KSpace m J) y₁)) := by
    obtain ⟨H⟩ := evalLoop_comp_suspMap_loopConj_homotopic p
    exact ⟨{
      toFun := fun q => emProdProj m J r (H q)
      continuous_toFun := (emProdProj m J r).continuous.comp H.continuous
      map_zero_left := fun z => congrArg (emProdProj m J r) (H.map_zero_left z)
      map_one_left := fun z => congrArg (emProdProj m J r) (H.map_one_left z) }⟩
  obtain ⟨H'⟩ := hhom
  exact congrArg (fun L => L (ι.ι (m + 2 ^ r.1))) (homotopy_invariance H' (m + 2 ^ r.1))

/-- Basepoint-preserving fiber suspension map `Σ Ω(K_m, e₀) → Ω(K_{m+1}, e₁)`. -/
private noncomputable def suspFBase (m J : ℕ) :
    C(Suspension (BasedLoop (KSpace m J) (eBase m J)),
      BasedLoop (KSpace (m + 1) J) (eBase (m + 1) J)) where
  toFun := Quot.lift
    (fun p : BasedLoop (KSpace m J) (eBase m J) × unitInterval =>
      ⟨⟨fun t => epsK m J (Quot.mk (SuspRel (X := KSpace m J)) (p.1.1 t, p.2)),
        (epsK m J).continuous.comp (continuous_quot_mk.comp (p.1.1.continuous.prod_mk continuous_const))⟩,
       ⟨by simp only [ContinuousMap.coe_mk, p.1.2.1, epsK_basepoint],
        by simp only [ContinuousMap.coe_mk, p.1.2.2, epsK_basepoint]⟩⟩)
    (by
      intro a b hab
      cases hab with
      | zero γ₁ γ₂ =>
        apply Subtype.ext; apply ContinuousMap.ext; intro t
        simp only [ContinuousMap.coe_mk, epsK_pole_zero]
      | one γ₁ γ₂ =>
        apply Subtype.ext; apply ContinuousMap.ext; intro t
        simp only [ContinuousMap.coe_mk, epsK_pole_one])
  continuous_toFun := by
    apply continuous_quot_lift
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (epsK m J).continuous.comp (continuous_quot_mk.comp
      ((ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)).prod_mk
        (continuous_snd.comp continuous_fst)))

private lemma suspFBase_apply (m J : ℕ) (δ : BasedLoop (KSpace m J) (eBase m J))
    (s t : unitInterval) (r : Fin (J + 1)) :
    (suspFBase m J (Quot.mk (SuspRel (X := BasedLoop (KSpace m J) (eBase m J))) (δ, s))).1 t r =
      emCast (by omega : (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1)
        (suspEps (m + 2 ^ r.1) (Quot.mk (SuspRel (X := emSpace (m + 2 ^ r.1))) (δ.1 t r, s))) := by
  simp only [suspFBase, epsK, suspMap, emProdProj, ContinuousMap.coe_mk]
  rfl

/-- `suspFBase` pulls back `loopClass (m + 1) (eBase (m + 1))` to `σ (loopClass m (eBase m))`. -/
private lemma suspFBase_loopClass
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (m J : ℕ) (hm : 1 ≤ m) (r : Fin (J + 1)) :
    cohomologyMap (suspFBase m J) ((m + 1) + 2 ^ r.1 - 1)
        (loopClass S σ ι (m + 1) J (by omega) (eBase (m + 1) J) r) =
      cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
          (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
        (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
          (loopClass S σ ι m J hm (eBase m J) r)) := by
  have hr0 : 1 ≤ m + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
  have hr1 : 1 ≤ (m + 1) + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
  have hcast : (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1 := by
    have := Nat.two_pow_pos r.1; omega
  have hdeg : (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1 := by omega
  have hdeg2 : (m + 1) + 2 ^ r.1 = (m + 2 ^ r.1 - 1) + 2 := by
    have := Nat.two_pow_pos r.1; omega
  apply (σ.susp ((m + 1) + 2 ^ r.1 - 1) hr1).injective
  rw [hσ.natural (suspFBase m J) ((m + 1) + 2 ^ r.1 - 1) hr1]
  -- Left side: cohomologyMap (suspMap (suspFBase m J)) _ (σ.susp _ _ (loopClass (m+1) ...))
  have hLHS : cohomologyMap (suspMap (suspFBase m J)) (((m + 1) + 2 ^ r.1 - 1) + 1)
      (σ.susp ((m + 1) + 2 ^ r.1 - 1) hr1
        (loopClass S σ ι (m + 1) J (by omega) (eBase (m + 1) J) r)) =
      cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
          (m + 2 ^ r.1 - 1) + 2 = ((m + 1) + 2 ^ r.1 - 1) + 1)
        (cohomologyMap
          (((emProdProj (m + 1) J r).comp (evalLoop (KSpace (m + 1) J) (eBase (m + 1) J))).comp
            (suspMap (suspFBase m J)))
          ((m + 2 ^ r.1 - 1) + 2)
          (cohomologyCast hdeg2 (ι.ι ((m + 1) + 2 ^ r.1)))) := by
    unfold loopClass
    rw [(σ.susp ((m + 1) + 2 ^ r.1 - 1) hr1).apply_symm_apply,
      cohomologyMap_cast, cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp,
      cohomologyCast_trans]
  rw [hLHS]
  -- Build F on BasedLoop × I × I for doubleSusp_swap_cohomologyMap
  let X := BasedLoop (KSpace m J) (eBase m J)
  let Y := emSpace ((m + 1) + 2 ^ r.1)
  let y₀ : Y := Specs.SecOpsCosetModelSplit.emBasepoint ((m + 1) + 2 ^ r.1)
  let F : C(X × unitInterval × unitInterval, Y) :=
    { toFun := fun p =>
        emCast hdeg (suspEps (m + 2 ^ r.1)
          (Quot.mk (SuspRel (X := emSpace (m + 2 ^ r.1))) (p.1.1 p.2.2 r, p.2.1)))
      continuous_toFun :=
        (emCast hdeg).continuous.comp ((suspEps _).continuous.comp (continuous_quot_mk.comp
          (((continuous_apply r).comp (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp continuous_fst).prod_mk
              (continuous_snd.comp continuous_snd)))).prod_mk
            (continuous_fst.comp continuous_snd)))) }
  have hF : ∀ x s t, (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) → F (x, s, t) = y₀ := by
    intro x s t hb
    rcases hb with rfl | rfl | rfl | rfl
    · change emCast hdeg (suspEps _ (Quot.mk _ (x.1 t r, 0))) = y₀
      rw [suspEps_pole_zero, emCast_basepoint]
    · change emCast hdeg (suspEps _ (Quot.mk _ (x.1 t r, 1))) = y₀
      rw [suspEps_pole_one, emCast_basepoint]
    · change emCast hdeg (suspEps _ (Quot.mk _ (x.1 0 r, s))) = y₀
      rw [x.2.1]; change emCast hdeg (suspEps _ (Quot.mk _ (Specs.SecOpsCosetModelSplit.emBasepoint _, s))) = y₀
      rw [suspEps_basepoint (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega), emCast_basepoint]
    · change emCast hdeg (suspEps _ (Quot.mk _ (x.1 1 r, s))) = y₀
      rw [x.2.2]; change emCast hdeg (suspEps _ (Quot.mk _ (Specs.SecOpsCosetModelSplit.emBasepoint _, s))) = y₀
      rw [suspEps_basepoint (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega), emCast_basepoint]
  let Fswap : C(X × unitInterval × unitInterval, Y) :=
    { toFun := fun p => F (p.1, p.2.2, p.2.1)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prod_mk ((continuous_snd.comp continuous_snd).prod_mk
          (continuous_fst.comp continuous_snd))) }
  have hFswap : ∀ x s t, (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) → Fswap (x, s, t) = y₀ := fun x s t h => hF x t s (by tauto)
  have hL_eq : ((emProdProj (m + 1) J r).comp (evalLoop (KSpace (m + 1) J) (eBase (m + 1) J))).comp
      (suspMap (suspFBase m J)) = doubleSuspMap y₀ F hF := by
    ext z; refine Quot.inductionOn z fun ⟨v, t⟩ => Quot.inductionOn v fun ⟨δ, s⟩ => ?_
    calc (((emProdProj (m + 1) J r).comp (evalLoop (KSpace (m + 1) J) (eBase (m + 1) J))).comp
            (suspMap (suspFBase m J))) (Quot.mk SuspRel (Quot.mk SuspRel (δ, s), t))
        = (emProdProj (m + 1) J r) ((evalLoop (KSpace (m + 1) J) (eBase (m + 1) J))
            ((suspMap (suspFBase m J)) (Quot.mk SuspRel (Quot.mk SuspRel (δ, s), t)))) := rfl
      _ = (emProdProj (m + 1) J r) ((evalLoop (KSpace (m + 1) J) (eBase (m + 1) J))
            (Quot.mk SuspRel (suspFBase m J (Quot.mk SuspRel (δ, s)), t))) := by
          dsimp only [suspMap, ContinuousMap.coe_mk]
      _ = (suspFBase m J (Quot.mk SuspRel (δ, s))).1 t r := rfl
      _ = emCast hdeg (suspEps (m + 2 ^ r.1)
            (Quot.mk (SuspRel (X := emSpace (m + 2 ^ r.1))) (δ.1 t r, s))) :=
          suspFBase_apply m J δ s t r
      _ = (doubleSuspMap y₀ F hF) (Quot.mk SuspRel (Quot.mk SuspRel (δ, s), t)) := rfl
  have hR_eq : doubleSuspMap y₀ Fswap hFswap =
      (emCast hdeg).comp ((suspEps (m + 2 ^ r.1)).comp
        (suspMap ((emProdProj m J r).comp (evalLoop (KSpace m J) (eBase m J))))) := by
    ext z; refine Quot.inductionOn z fun ⟨v, s⟩ => Quot.inductionOn v fun ⟨δ, t⟩ => ?_
    calc (doubleSuspMap y₀ Fswap hFswap) (Quot.mk SuspRel (Quot.mk SuspRel (δ, t), s))
        = emCast hdeg (suspEps (m + 2 ^ r.1)
            (Quot.mk (SuspRel (X := emSpace (m + 2 ^ r.1))) (δ.1 t r, s))) := rfl
      _ = (emCast hdeg) ((suspEps (m + 2 ^ r.1))
            ((suspMap ((emProdProj m J r).comp (evalLoop (KSpace m J) (eBase m J))))
              (Quot.mk SuspRel (Quot.mk SuspRel (δ, t), s)))) := by
          dsimp only [suspMap, emProdProj, evalLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          try rfl
      _ = ((emCast hdeg).comp ((suspEps (m + 2 ^ r.1)).comp
            (suspMap ((emProdProj m J r).comp (evalLoop (KSpace m J) (eBase m J))))))
            (Quot.mk SuspRel (Quot.mk SuspRel (δ, t), s)) := rfl
  rw [hL_eq, doubleSusp_swap_cohomologyMap hσ ι y₀ F hF (m + 2 ^ r.1 - 1) hr0
      (cohomologyCast hdeg2 (ι.ι ((m + 1) + 2 ^ r.1)))]
  change cohomologyCast _ (cohomologyMap (doubleSuspMap y₀ Fswap hFswap) _ _) = _
  rw [hR_eq, ← cohomologyMap_cast, cohomologyCast_trans]
  have hcast_eq : (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
      (m + 1) + 2 ^ r.1 = ((m + 1) + 2 ^ r.1 - 1) + 1) (ι.ι ((m + 1) + 2 ^ r.1))) =
      cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
          (m + 2 ^ r.1) + 1 = ((m + 1) + 2 ^ r.1 - 1) + 1)
        (cohomologyCast hdeg.symm (ι.ι ((m + 1) + 2 ^ r.1))) := by
    rw [cohomologyCast_trans]
  have hPull : cohomologyMap ((emCast hdeg).comp ((suspEps (m + 2 ^ r.1)).comp
        (suspMap ((emProdProj m J r).comp (evalLoop (KSpace m J) (eBase m J))))))
      (((m + 1) + 2 ^ r.1 - 1) + 1)
      (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
        (m + 1) + 2 ^ r.1 = ((m + 1) + 2 ^ r.1 - 1) + 1) (ι.ι ((m + 1) + 2 ^ r.1))) =
      cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
        (m + 2 ^ r.1) + 1 = ((m + 1) + 2 ^ r.1 - 1) + 1)
        (σ.susp (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
          (cohomologyMap ((emProdProj m J r).comp (evalLoop (KSpace m J) (eBase m J)))
            (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))) := by
    rw [cohomologyMap_cast, cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_emCast_fund ι hdeg, cohomologyMap_cast,
      cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_pullback_eq_susp S σ ι (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega),
      ← hσ.natural _ (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega) (ι.ι (m + 2 ^ r.1)),
      cohomologyCast_trans]
  rw [hPull]
  -- Now compare with RHS: σ.susp ((m+1) + 2^r - 1) _ (cohomologyCast hcast (σ.susp (m + 2^r - 1) _ (loopClass m ...)))
  have hRHS : σ.susp ((m + 1) + 2 ^ r.1 - 1) hr1
      (cohomologyCast hcast (σ.susp (m + 2 ^ r.1 - 1) hr0
        (loopClass S σ ι m J hm (eBase m J) r))) =
      cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
        (m + 2 ^ r.1) + 1 = ((m + 1) + 2 ^ r.1 - 1) + 1)
        (σ.susp (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
          (cohomologyMap ((emProdProj m J r).comp (evalLoop (KSpace m J) (eBase m J)))
            (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))) := by
    unfold loopClass
    rw [(σ.susp (m + 2 ^ r.1 - 1) hr0).apply_symm_apply, cohomologyCast_trans]
    exact susp_cast S σ (by have := Nat.two_pow_pos r.1; omega)
      (by have := Nat.two_pow_pos r.1; omega) hr1 _
  exact hRHS.symm

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_SUSP`. -/
theorem kMapSuspTowerExistsK2 : KMapSuspTowerExistsK2 := by
  intro S α σ hS _hα hσ ι d kMap hkMap
  let H : ∀ (m : ℕ) (hm : 1 ≤ m),
      ContinuousMap.Homotopy
        ((epsK m d.J).comp (suspMap (kMap m hm)))
        ((kMap (m + 1) (by omega)).comp (suspEps m)) :=
    fun m hm => kMapSuspHomotopy S σ hS hσ ι d.J m hm kMap hkMap
  let Q : ∀ (m : ℕ) (hm : 1 ≤ m), unitInterval × unitInterval → KSpace (m + 1) d.J :=
    fun m hm q => H m hm (unitInterval.symm q.2,
      Quot.mk (SuspRel (X := emSpace m)) (Specs.SecOpsCosetModelSplit.emBasepoint m, q.1))
  have hQ_cont : ∀ m hm, Continuous (Q m hm) := fun m hm =>
    (H m hm).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prod_mk
        (continuous_quot_mk.comp (continuous_const.prod_mk continuous_fst)))
  have hQ0 : ∀ m hm s, Q m hm (s, 0) =
      kMap (m + 1) (by omega) (Specs.SecOpsCosetModelSplit.emBasepoint (m + 1)) := by
    intro m hm s
    change H m hm (unitInterval.symm 0, Quot.mk _ (Specs.SecOpsCosetModelSplit.emBasepoint m, s)) = _
    rw [unitInterval.symm_zero, (H m hm).apply_one]
    change kMap (m + 1) (by omega) (suspEps m (Quot.mk _ (Specs.SecOpsCosetModelSplit.emBasepoint m, s))) = _
    rw [suspEps_basepoint m hm s]
  have hQ1 : ∀ m hm s, Q m hm (s, 1) =
      epsK m d.J (Quot.mk (SuspRel (X := KSpace m d.J))
        (kMap m hm (Specs.SecOpsCosetModelSplit.emBasepoint m), s)) := by
    intro m hm s
    change H m hm (unitInterval.symm 1, Quot.mk _ (Specs.SecOpsCosetModelSplit.emBasepoint m, s)) = _
    rw [unitInterval.symm_one, (H m hm).apply_zero]
    simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
  let suspE : ∀ (m : ℕ) (hm : 1 ≤ m),
      C(Suspension (HomotopyFiber (kMap m hm) ((kMap m hm) (Specs.SecOpsCosetModelSplit.emBasepoint m))),
        HomotopyFiber (kMap (m + 1) (by omega))
          ((kMap (m + 1) (by omega)) (Specs.SecOpsCosetModelSplit.emBasepoint (m + 1)))) :=
    fun m hm =>
      { toFun := Quot.lift
          (fun p =>
            ⟨(suspEps m (Quot.mk (SuspRel (X := emSpace m)) (p.1.1.1, p.2)),
              ⟨fun t => seg3 (fun u => Q m hm (p.2, u))
                (fun u => epsK m d.J (Quot.mk (SuspRel (X := KSpace m d.J)) (p.1.1.2 u, p.2)))
                (fun u => H m hm (u, Quot.mk (SuspRel (X := emSpace m)) (p.1.1.1, p.2))) t, by
                have hc := continuous_seg3 (A := Unit)
                  (f₁ := fun q => Q m hm (p.2, q.2))
                  (f₂ := fun q => epsK m d.J (Quot.mk (SuspRel (X := KSpace m d.J)) (p.1.1.2 q.2, p.2)))
                  (f₃ := fun q => H m hm (q.2, Quot.mk (SuspRel (X := emSpace m)) (p.1.1.1, p.2)))
                  ((hQ_cont m hm).comp (continuous_const.prod_mk continuous_snd))
                  ((epsK m d.J).continuous.comp (continuous_quot_mk.comp
                    ((p.1.1.2.continuous.comp continuous_snd).prod_mk continuous_const)))
                  ((H m hm).continuous.comp (continuous_snd.prod_mk continuous_const))
                  (fun _ => by dsimp only; rw [hQ1 m hm, p.1.2.1])
                  (fun _ => by
                    dsimp only; rw [p.1.2.2, (H m hm).apply_zero]
                    simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk])
                exact hc.comp ((continuous_const (y := ())).prod_mk continuous_id)⟩),
             ⟨by simp only [ContinuousMap.coe_mk, seg3_zero, hQ0 m hm],
              by simp only [ContinuousMap.coe_mk, seg3_one]; rw [(H m hm).apply_one]; rfl⟩⟩)
          (by
            intro a b hab
            cases hab with
            | zero p₁ p₂ =>
              apply Subtype.ext; apply Prod.ext
              · exact (suspEps_pole_zero m p₁.1.1).trans (suspEps_pole_zero m p₂.1.1).symm
              · apply ContinuousMap.ext; intro t; simp only [ContinuousMap.coe_mk]
                congr 1
                · funext u; rw [epsK_pole_zero, epsK_pole_zero]
                · funext u; congr 2; exact Quot.sound (SuspRel.zero p₁.1.1 p₂.1.1)
            | one p₁ p₂ =>
              apply Subtype.ext; apply Prod.ext
              · exact (suspEps_pole_one m p₁.1.1).trans (suspEps_pole_one m p₂.1.1).symm
              · apply ContinuousMap.ext; intro t; simp only [ContinuousMap.coe_mk]
                congr 1
                · funext u; rw [epsK_pole_one, epsK_pole_one]
                · funext u; congr 2; exact Quot.sound (SuspRel.one p₁.1.1 p₂.1.1))
        continuous_toFun := by
          apply continuous_quot_lift
          refine Continuous.subtype_mk (Continuous.prod_mk ?_ ?_) _
          · exact (suspEps m).continuous.comp (continuous_quot_mk.comp
              (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prod_mk continuous_snd))
          · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            exact continuous_seg3
              (A := HomotopyFiber (kMap m hm) ((kMap m hm) (Specs.SecOpsCosetModelSplit.emBasepoint m)) × unitInterval)
              (f₁ := fun q => Q m hm (q.1.2, q.2))
              (f₂ := fun q => epsK m d.J (Quot.mk (SuspRel (X := KSpace m d.J)) (q.1.1.1.2 q.2, q.1.2)))
              (f₃ := fun q => H m hm (q.2, Quot.mk (SuspRel (X := emSpace m)) (q.1.1.1.1, q.1.2)))
              ((hQ_cont m hm).comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))
              ((epsK m d.J).continuous.comp (continuous_quot_mk.comp
                ((ContinuousEval.continuous_eval.comp
                  ((continuous_snd.comp (continuous_subtype_val.comp
                    (continuous_fst.comp continuous_fst))).prod_mk continuous_snd)).prod_mk
                  (continuous_snd.comp continuous_fst))))
              ((H m hm).continuous.comp (continuous_snd.prod_mk
                (continuous_quot_mk.comp
                  ((continuous_fst.comp (continuous_subtype_val.comp
                    (continuous_fst.comp continuous_fst))).prod_mk
                    (continuous_snd.comp continuous_fst)))))
              (fun z => by dsimp only; rw [hQ1 m hm, z.1.2.1])
              (fun z => by
                dsimp only; rw [z.1.2.2, (H m hm).apply_zero]
                simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]) }
  let suspF : ∀ (m : ℕ) (hm : 1 ≤ m),
      C(Suspension (BasedLoop (KSpace m d.J) ((kMap m hm) (Specs.SecOpsCosetModelSplit.emBasepoint m))),
        BasedLoop (KSpace (m + 1) d.J)
          ((kMap (m + 1) (by omega)) (Specs.SecOpsCosetModelSplit.emBasepoint (m + 1)))) :=
    fun m hm => seg3SymmMap (epsK m d.J) (epsK_pole_zero m d.J) (epsK_pole_one m d.J)
      (Q m hm) (hQ_cont m hm) (hQ0 m hm) (hQ1 m hm)
  refine ⟨suspE, suspF, ?_, ?_, ?_⟩
  · -- 1. hsuspE_proj
    intro m hm
    have hproj : (homotopyFiberProj _ _).comp (suspE m hm) =
        (suspEps m).comp (suspMap (homotopyFiberProj _ _)) := by
      ext z; refine Quot.inductionOn z fun ⟨p, s⟩ => by
        dsimp only [homotopyFiberProj, suspE, suspMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hproj, cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_pullback_eq_susp S σ ι m hm,
      ← hσ.natural (homotopyFiberProj _ _) m hm (ι.ι m)]
  · -- 2. hsusp_comm
    intro m hm q x
    have hcomm : (suspE m hm).comp
        (suspMap (homotopyFiberIncl (kMap m hm) (Specs.SecOpsCosetModelSplit.emBasepoint m))) =
        (homotopyFiberIncl (kMap (m + 1) (by omega))
          (Specs.SecOpsCosetModelSplit.emBasepoint (m + 1))).comp (suspF m hm) := by
      ext z; refine Quot.inductionOn z fun ⟨γ, s⟩ => ?_
      apply Subtype.ext; apply Prod.ext
      · dsimp only [suspE, suspF, homotopyFiberIncl, suspMap, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        exact suspEps_basepoint m hm s
      · apply ContinuousMap.ext; intro t
        dsimp only [suspE, suspF, seg3SymmMap, homotopyFiberIncl, suspMap, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        congr 1; funext u; change H m hm (u, _) = H m hm (unitInterval.symm (unitInterval.symm u), _)
        rw [unitInterval.symm_symm]
    exact congrArg (fun f => cohomologyMap f q x) hcomm
  · -- 3. hsuspF_loop
    intro m hm r
    have hconn : ∀ j : Fin (d.J + 1),
        Joined (Specs.SecOpsCosetModelSplit.emBasepoint (m + 2 ^ j.1))
          (kMap m hm (Specs.SecOpsCosetModelSplit.emBasepoint m) j) := fun j =>
      @PathConnectedSpace.joined _ _
        (SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy.1 (m + 2 ^ j.1)
          (by have := Nat.two_pow_pos j.1; omega)) _ _
    let αj : ∀ j : Fin (d.J + 1),
        Path (Specs.SecOpsCosetModelSplit.emBasepoint (m + 2 ^ j.1))
          (kMap m hm (Specs.SecOpsCosetModelSplit.emBasepoint m) j) :=
      fun j => (hconn j).somePath
    let α : Path (eBase m d.J) (kMap m hm (Specs.SecOpsCosetModelSplit.emBasepoint m)) :=
      { toFun := fun u j => αj j u
        continuous_toFun := continuous_pi fun j => (αj j).continuous
        source' := funext fun j => (αj j).source
        target' := funext fun j => (αj j).target }
    let R₀ : Path (kMap (m + 1) (by omega) (Specs.SecOpsCosetModelSplit.emBasepoint (m + 1)))
        (eBase (m + 1) d.J) :=
      { toFun := fun u => Q m hm (0, u)
        continuous_toFun := (hQ_cont m hm).comp (continuous_const.prod_mk continuous_id)
        source' := hQ0 m hm 0
        target' := (hQ1 m hm 0).trans (epsK_pole_zero m d.J _) }
    have hhom := suspF_homotopic_conj (epsK m d.J) (epsK_pole_zero m d.J) (epsK_pole_one m d.J)
      (epsK_basepoint m d.J) (Q m hm) (hQ_cont m hm) (hQ0 m hm) (hQ1 m hm) α (suspFBase m d.J)
      (fun δ s t => by dsimp only [suspFBase, ContinuousMap.coe_mk])
    obtain ⟨Hfact⟩ := hhom
    have hinv := congrArg (fun L => L (loopClass S σ ι (m + 1) d.J (by omega)
        ((kMap (m + 1) (by omega)) (Specs.SecOpsCosetModelSplit.emBasepoint (m + 1))) r))
      (homotopy_invariance Hfact ((m + 1) + 2 ^ r.1 - 1))
    dsimp only at hinv
    dsimp only [suspF]
    rw [hinv, cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_loopConj_loopClass S σ hσ ι (m + 1) d.J (by omega) R₀ r,
      cohomologyMap_comp, LinearMap.comp_apply,
      suspFBase_loopClass S σ hσ ι m d.J hm r,
      cohomologyMap_cast,
      ← hσ.natural (loopConj α) (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega),
      cohomologyMap_loopConj_loopClass S σ hσ ι m d.J hm α r]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.Basic
