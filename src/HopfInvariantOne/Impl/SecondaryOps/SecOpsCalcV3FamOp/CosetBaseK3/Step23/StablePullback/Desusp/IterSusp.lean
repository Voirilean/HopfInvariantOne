import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Iterated suspension and indeterminacy helpers for `Step23StablePullbackDesusp`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp

open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

lemma iterSuspEquiv_cast {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    (n : ℕ) {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a)
    (x : SingCohomology X a) :
    iterSuspEquiv S σ n b (h ▸ ha) (cohomologyCast h x) =
      cohomologyCast (congrArg (· + n) h) (iterSuspEquiv S σ n a ha x) := by
  subst h; rfl

lemma iterSuspEquiv_sq {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionProps S σ) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (i m : ℕ) (hm : 1 ≤ m)
      (x : SingCohomology X m),
      cohomologyCast (by omega : (m + i) + n = (m + n) + i)
        (iterSuspEquiv S σ n (m + i) (by omega) (S.sq i m x)) =
      S.sq i (m + n) (iterSuspEquiv S σ n m hm x)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, X, _, i, m, hm, x => by
    change cohomologyCast (by omega : ((m + i) + n) + 1 = ((m + n) + 1) + i)
        (σ.susp ((m + i) + n) (by omega) (iterSuspEquiv S σ n (m + i) (by omega) (S.sq i m x))) =
      S.sq i ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x))
    rw [← hσ.susp_sq i (m + n) (by omega), ← iterSuspEquiv_sq hσ n i m hm x,
      susp_cohomologyCast σ (by omega : (m + i) + n = (m + n) + i) (by omega),
      cohomologyCast_comp]

lemma iterSuspEquiv_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
      (m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m),
      cohomologyCast (by omega : (m + d) + n = (m + n) + d)
        (iterSuspEquiv S σ n (m + d) (by omega) (α.act d a m x)) =
      α.act d a (m + n) (iterSuspEquiv S σ n m hm x)
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, X, _, d, a, m, hm, x => by
    change cohomologyCast (by omega : ((m + d) + n) + 1 = ((m + n) + 1) + d)
        (σ.susp ((m + d) + n) (by omega) (iterSuspEquiv S σ n (m + d) (by omega) (α.act d a m x))) =
      α.act d a ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x))
    rw [← susp_act hα hσ d a (m + n) (by omega), ← iterSuspEquiv_act hα hσ n d a m hm x,
      susp_cohomologyCast σ (by omega : (m + d) + n = (m + n) + d) (by omega),
      cohomologyCast_comp]

lemma indet_susp_eq_bot {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    (hbot : indeterminacy S α z N hN (X := X) m = ⊥) :
    indeterminacy S α z N hN (X := Suspension X) (m + 1) = ⊥ := by
  rw [indeterminacy, Submodule.span_eq_bot]
  rintro y ⟨r, hr, w, rfl⟩
  have hr1 : 1 ≤ m + 2 ^ r - 1 := by have := Nat.two_pow_pos r; omega
  have hdeg : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1 := by
    have := Nat.two_pow_pos r; omega
  let v : SingCohomology X (m + 2 ^ r - 1) :=
    (σ.susp (m + 2 ^ r - 1) hr1).symm (cohomologyCast hdeg.symm w)
  have hw : w = cohomologyCast hdeg (σ.susp (m + 2 ^ r - 1) hr1 v) := by
    dsimp [v]
    rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]
    rfl
  have hv0 : coefActLow S α z N hN m r hr v = 0 := by
    have hmem : coefActLow S α z N hN m r hr v ∈ indeterminacy S α z N hN m :=
      Submodule.subset_span ⟨r, hr, v, rfl⟩
    rw [hbot] at hmem
    exact hmem
  rw [hw]
  unfold coefActLow
  rw [act_cohomologyCast α (N - 2 ^ r) ⟨z r, (hN r).2⟩ hdeg, cohomologyCast_comp,
    ← susp_act hα hσ (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) hr1 v, cohomologyCast_comp]
  have hv0' : α.act (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) v = 0 := by
    unfold coefActLow at hv0
    exact (cohomologyCast _).injective (by rw [hv0, map_zero])
  rw [hv0', map_zero, map_zero]

lemma indet_iterSusp_eq_bot {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    (hbot : indeterminacy S α z N hN (X := X) m = ⊥) :
    ∀ n : ℕ, indeterminacy S α z N hN (X := iterSusp n X) (m + n) = ⊥
  | 0 => hbot
  | n + 1 => indet_susp_eq_bot hα hσ (m := m + n) (by omega) (indet_iterSusp_eq_bot hα hσ hm hbot n)

lemma indet_counit_eq_bot {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ}
    (hbot : indeterminacy S α z N hN (X := X) m = ⊥) :
    indeterminacy S α z N hN (X := GeomReal (singSimpSet X)) m = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  let x : SingCohomology X (m + (N - 1)) := (counitEquiv X (m + (N - 1))).symm y
  have hxy : cohomologyMap (geomRealCounit X) (m + (N - 1)) x = y :=
    LinearEquiv.apply_symm_apply (counitEquiv X (m + (N - 1))) y
  have hx : x ∈ indeterminacy S α z N hN m :=
    mem_indet_of_counit hα (by rwa [hxy])
  rw [hbot] at hx
  rw [← hxy, hx, map_zero]

lemma inDomain_iterSusp {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionProps S σ) {J : ℕ} {X : Type} [TopologicalSpace X]
    {m : ℕ} (hm : 1 ≤ m) {u : SingCohomology X m} (hu : InDomain S J m u) (n : ℕ) :
    InDomain S J (m + n) (iterSuspEquiv S σ n m hm u) := by
  intro r hr
  rw [← iterSuspEquiv_sq hσ n (2 ^ r) m hm u, hu r hr, map_zero, map_zero]

lemma op_iterSusp_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (op : CosetSecondaryOp S α σ z N hN J)
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m) {u : SingCohomology X m}
    (hu : InDomain S J m u) (hbot : indeterminacy S α z N hN (X := X) m = ⊥) :
    ∀ n : ℕ,
      op.val (m + n) (iterSuspEquiv S σ n m hm u) =
        cohomologyCast (by omega : (m + (N - 1)) + n = (m + n) + (N - 1))
          (iterSuspEquiv S σ n (m + (N - 1)) (by omega) (op.val m u))
  | 0 => rfl
  | n + 1 => by
    have hstab := op.stable (m + n) (by omega) (iterSuspEquiv S σ n m hm u)
      (inDomain_iterSusp hσ hm hu n)
    rw [indet_susp_eq_bot hα hσ (m := m + n) (by omega) (indet_iterSusp_eq_bot hα hσ hm hbot n)] at hstab
    have heq := (sub_eq_zero.mp hstab).symm
    change op.val ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm u)) = _
    rw [heq, op_iterSusp_eq hα hσ op hm hu hbot n,
      susp_cohomologyCast σ (by omega : (m + (N - 1)) + n = (m + n) + (N - 1)) (by omega),
      cohomologyCast_comp]
    rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
