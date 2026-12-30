import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans

/-!
# Adams Theorem 3.7.2 (`k ≥ 3`): Stable Serre Cycle Lifting on `E''`

Proves `CosetSquaringStableSerreLift` for the universal `2(k + 1)`-stage Postnikov fibration
`F'' → E'' → K(ℤ₂, 3 · 2^{k+1})`: every homogeneous Steenrod relation
`∑ i, w i * Sq^{degC0'' k i} = 0` of internal degree `2 ≤ N ≤ 2^{k+2}` lifts along
`(homotopyFiberIncl k''.kMap (emBasepoint m))^*` to a class `ψ ∈ H^{m + (N - 1)}(E''; ℤ₂)`
restricting on `F''` to `∑ i, multiCoefAct ... w ... i (multiLoopClass ... i)`.

The proof constructs the base-target class `Z = ∑ i, (w i) · pr_i^*(ι_{m + degC0'' k i})` in
`H^{m + N}(K; ℤ₂)`, verifies `(k'')^* Z = 0` via naturality and the Steenrod left-action axioms,
applies `exact_fiber_of_evalSuspLoop`, and identifies `evalSuspLoop Z` with the target fiber sum
via `susp_act`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Lift.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

private lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap f n (cohomologyMap g n x) = cohomologyMap (g.comp f) n x := by
  rw [cohomologyMap_comp, LinearMap.comp_apply]

private lemma act_sum {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {ι : Type*} (s : Finset ι)
    (d : ℕ) (f : ι → ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d (∑ i ∈ s, f i) n x = ∑ i ∈ s, α.act d (f i) n x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using act_zero_elem hα d n x
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hα.act_add, ih]

private lemma act_deg_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (a₁ : ↥(steenrodDegreePiece d₁)) (a₂ : ↥(steenrodDegreePiece d₂))
    (ha : a₁.1 = a₂.1) :
    cohomologyCast (by omega : m + d₁ = m + d₂) (α.act d₁ a₁ m x) =
      α.act d₂ a₂ m x := by
  subst hd
  have hsub : a₁ = a₂ := Subtype.ext ha
  subst hsub
  simp [cohomologyCast]

private lemma evalSuspLoop_act_proj
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k m N : ℕ) (hm : 1 ≤ m) (hN_lo : 2 ≤ N)
    (b₀ : ∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j))
    (i : Fin (2 * (k + 1))) (hle : degC0'' k i ≤ N)
    (a : ↥(steenrodDegreePiece (N - degC0'' k i))) :
    evalSuspLoop S σ b₀ (m + (N - 1)) (by omega)
      (cohomologyCast
        (by have := degC0''_pos k i; omega :
          (m + degC0'' k i) + (N - degC0'' k i) = (m + (N - 1)) + 1)
        (α.act (N - degC0'' k i) a (m + degC0'' k i)
          (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i)
            (ι.ι (m + degC0'' k i))))) =
      cohomologyCast
        (by have := degC0''_pos k i; omega :
          (m + degC0'' k i - 1) + (N - degC0'' k i) = m + (N - 1))
        (α.act (N - degC0'' k i) a (m + degC0'' k i - 1)
          (multiLoopClass S σ ι k m hm b₀ i)) := by
  have hpos : 1 ≤ degC0'' k i := degC0''_pos k i
  have hm1 : 1 ≤ m + degC0'' k i - 1 := by omega
  have hq : 1 ≤ m + (N - 1) := by omega
  apply (σ.susp (m + (N - 1)) hq).injective
  change σ.susp _ hq ((σ.susp _ hq).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_comp_apply]
  rw [susp_cohomologyCast σ
    (by omega : (m + degC0'' k i - 1) + (N - degC0'' k i) = m + (N - 1))
    (by omega)]
  have hsusp := susp_act hα hσ.props (N - degC0'' k i) a (m + degC0'' k i - 1) hm1
    (multiLoopClass S σ ι k m hm b₀ i)
  have hloop : σ.susp (m + degC0'' k i - 1) hm1 (multiLoopClass S σ ι k m hm b₀ i) =
      cohomologyCast (by omega : m + degC0'' k i = (m + degC0'' k i - 1) + 1)
        (cohomologyMap
          ((emMultiProdProj k m i).comp
            (evalLoop (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) b₀))
          (m + degC0'' k i) (ι.ι (m + degC0'' k i))) := by
    unfold multiLoopClass
    exact (σ.susp (m + degC0'' k i - 1) hm1).apply_symm_apply _
  rw [hloop, act_cohomologyCast] at hsusp
  have hsusp' := congrArg
    (cohomologyCast
      (by omega : ((m + degC0'' k i - 1) + 1) + (N - degC0'' k i) = (m + (N - 1)) + 1))
    hsusp
  rw [cohomologyCast_comp, cohomologyCast_comp] at hsusp'
  exact hsusp'.symm

/-- Main target theorem (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE_LIFT`):
stable Serre cycle lifting on the `2(k + 1)`-stage Postnikov space `E''` for `2 ≤ N ≤ 2^(k+2)`. -/
theorem cosetSquaringStableSerreLift : CosetSquaringStableSerreLift := by
  intro S α σ hS hα hσ ι k _hk k'' N hN_lo _hN_hi w hw_deg hw_rel
  let m : ℕ := 3 * 2 ^ (k + 1)
  have hm : 1 ≤ m := by have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; dsimp only [m]; omega
  let K := ∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)
  let x₀ : emSpace m := emBasepoint m
  let b₀ : K := k''.kMap x₀
  let q : ℕ := m + (N - 1)
  have hq : 1 ≤ q := by omega
  let z : Fin (2 * (k + 1)) → SingCohomology K (q + 1) := fun i =>
    if hle : degC0'' k i ≤ N then
      cohomologyCast
        (by have := degC0''_pos k i; omega :
          (m + degC0'' k i) + (N - degC0'' k i) = q + 1)
        (α.act (N - degC0'' k i) ⟨w i, (hw_deg i).2⟩ (m + degC0'' k i)
          (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i)
            (ι.ι (m + degC0'' k i))))
    else 0
  have hmem : ∀ i : Fin (2 * (k + 1)),
      w i * Specs.SteenrodAlgebra.sq (degC0'' k i) ∈ steenrodDegreePiece N := by
    intro i
    by_cases hle : degC0'' k i ≤ N
    · have h1 := steenrodDegreePiece_mul_mem (hw_deg i).2 (sq_mem_degreePiece (degC0'' k i))
      rwa [Nat.sub_add_cancel hle] at h1
    · have hw0 : w i = 0 := (hw_deg i).1 (by omega)
      rw [hw0, zero_mul]
      exact Submodule.zero_mem _
  have hkz_term : ∀ i : Fin (2 * (k + 1)),
      cohomologyMap k''.kMap (q + 1) (z i) =
        cohomologyCast (by omega : m + N = q + 1)
          (α.act N ⟨w i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ m (ι.ι m)) := by
    intro i
    dsimp only [z]
    split_ifs with hle
    · rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_comp_apply,
        k''.hkMap i, ← hα.act_sq]
      have hmul_mem :
          w i * Specs.SteenrodAlgebra.sq (degC0'' k i) ∈
            steenrodDegreePiece ((N - degC0'' k i) + degC0'' k i) :=
        steenrodDegreePiece_mul_mem (hw_deg i).2 (sq_mem_degreePiece (degC0'' k i))
      rw [← hα.act_mul (N - degC0'' k i) (degC0'' k i)
        ⟨w i, (hw_deg i).2⟩ ⟨Specs.SteenrodAlgebra.sq (degC0'' k i), sq_mem_degreePiece _⟩
        m (ι.ι m) hmul_mem]
      rw [cohomologyCast_comp]
      have hdeg_eq := act_deg_eq (α := α) m (ι.ι m) (Nat.sub_add_cancel hle)
        ⟨w i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmul_mem⟩
        ⟨w i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ rfl
      rw [← hdeg_eq, cohomologyCast_comp]
    · have hw0 : w i = 0 := (hw_deg i).1 (by omega)
      have hzero_sub :
          (⟨w i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ :
            ↥(steenrodDegreePiece N)) = 0 := by
        ext; simp [hw0]
      rw [map_zero, hzero_sub, act_zero_elem hα, map_zero]
  have hkz : cohomologyMap k''.kMap (q + 1) (∑ i : Fin (2 * (k + 1)), z i) = 0 := by
    rw [map_sum]
    have hsum :
        (∑ i : Fin (2 * (k + 1)), cohomologyMap k''.kMap (q + 1) (z i)) =
          cohomologyCast (by omega : m + N = q + 1)
            (α.act N
              (∑ i : Fin (2 * (k + 1)),
                (⟨w i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ :
                  ↥(steenrodDegreePiece N)))
              m (ι.ι m)) := by
      rw [act_sum hα, map_sum]
      exact Finset.sum_congr rfl fun i _ => hkz_term i
    rw [hsum]
    have hrel_sub :
        (∑ i : Fin (2 * (k + 1)),
          (⟨w i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ :
            ↥(steenrodDegreePiece N))) = 0 := by
      ext
      simpa [AddSubmonoidClass.coe_finset_sum] using hw_rel
    rw [hrel_sub, act_zero_elem hα, map_zero]
  obtain ⟨ψ, hψ⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ k''.kMap x₀ hq
    (∑ i : Fin (2 * (k + 1)), z i) hkz
  refine ⟨ψ, ?_⟩
  rw [hψ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [z, multiCoefAct]
  split_ifs with hle
  · exact evalSuspLoop_act_proj S α σ hα hσ ι k m N hm hN_lo b₀ i hle ⟨w i, (hw_deg i).2⟩
  · exact map_zero _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Lift.Basic
