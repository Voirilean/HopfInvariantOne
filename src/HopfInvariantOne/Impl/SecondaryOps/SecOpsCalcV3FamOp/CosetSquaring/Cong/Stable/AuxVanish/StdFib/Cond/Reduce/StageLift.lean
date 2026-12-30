import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

/-!
# Two-stage classifying map and universal fiber lift for `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`

Given a homogeneous degree-`(2^r + 1)` Steenrod cycle `z` supported on `{0, ..., r}` and any
base degree `n ≥ 1`, constructs:
1. a two-stage classifying map `k_z : K(ℤ₂, n) → ∏_{j ≤ r} K(ℤ₂, n + 2^j)` realizing
   `(Sq^{2^0}, ..., Sq^{2^r})`;
2. a universal class `φ_z ∈ H^{n + (2^r + 1 - 1)}(E_z; ℤ₂)` restricting on the homotopy fiber
   to `∑_{j ≤ r} coefActLow z (loopClass j)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageLift

open scoped Classical
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

noncomputable section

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

private lemma evalSuspLoop_act_emProdProj
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (n r : ℕ) (hn : 1 ≤ n)
    (b₀ : ∀ j : Fin (r + 1), emSpace (n + 2 ^ j.1))
    (j : Fin (r + 1)) (a : ↥(steenrodDegreePiece (2 ^ r + 1 - 2 ^ j.1))) :
    evalSuspLoop S σ b₀ (n + (2 ^ r + 1 - 1)) (by omega)
      (cohomologyCast
        (by
          have hpos := Nat.two_pow_pos j.1
          have hle : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          omega : (n + 2 ^ j.1) + (2 ^ r + 1 - 2 ^ j.1) = (n + (2 ^ r + 1 - 1)) + 1)
        (α.act (2 ^ r + 1 - 2 ^ j.1) a (n + 2 ^ j.1)
          (cohomologyMap (emProdProj n r j) (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1))))) =
      cohomologyCast
        (by
          have hpos := Nat.two_pow_pos j.1
          have hle : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          omega : (n + 2 ^ j.1 - 1) + (2 ^ r + 1 - 2 ^ j.1) = n + (2 ^ r + 1 - 1))
        (α.act (2 ^ r + 1 - 2 ^ j.1) a (n + 2 ^ j.1 - 1)
          (loopClass S σ ι n r hn b₀ j)) := by
  have hpos : 1 ≤ 2 ^ j.1 := Nat.two_pow_pos j.1
  have hle : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have hm1 : 1 ≤ n + 2 ^ j.1 - 1 := by omega
  have hq : 1 ≤ n + (2 ^ r + 1 - 1) := by omega
  apply (σ.susp (n + (2 ^ r + 1 - 1)) hq).injective
  change σ.susp _ hq ((σ.susp _ hq).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_comp_apply]
  rw [susp_cohomologyCast σ
    (by omega : (n + 2 ^ j.1 - 1) + (2 ^ r + 1 - 2 ^ j.1) = n + (2 ^ r + 1 - 1))
    (by omega)]
  have hsusp := susp_act hα hσ.props (2 ^ r + 1 - 2 ^ j.1) a (n + 2 ^ j.1 - 1) hm1
    (loopClass S σ ι n r hn b₀ j)
  have hloop : σ.susp (n + 2 ^ j.1 - 1) hm1 (loopClass S σ ι n r hn b₀ j) =
      cohomologyCast (by omega : n + 2 ^ j.1 = (n + 2 ^ j.1 - 1) + 1)
        (cohomologyMap
          ((emProdProj n r j).comp
            (evalLoop (∀ j' : Fin (r + 1), emSpace (n + 2 ^ j'.1)) b₀))
          (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1))) := by
    unfold loopClass
    exact (σ.susp (n + 2 ^ j.1 - 1) hm1).apply_symm_apply _
  rw [hloop, act_cohomologyCast] at hsusp
  have hsusp' := congrArg
    (cohomologyCast
      (by omega : ((n + 2 ^ j.1 - 1) + 1) + (2 ^ r + 1 - 2 ^ j.1) = (n + (2 ^ r + 1 - 1)) + 1))
    hsusp
  rw [cohomologyCast_comp, cohomologyCast_comp] at hsusp'
  exact hsusp'.symm

/-- Constructs a two-stage classifying map `k_z` realizing `(Sq^{2^0}, ..., Sq^{2^r})` on
`K(ℤ₂, n)` together with a universal class `φ_z` lifting the homogeneous degree-`(2^r + 1)`
cycle `z`. -/
lemma build_twoStage_lift
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (n r : ℕ) (hn : 1 ≤ n)
    (z : ℕ →₀ SteenrodAlgebra) (hz_deg : FreeHomogDeg z (2 ^ r + 1))
    (hz_cyc : ∑ j : Fin (r + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1) = 0) :
    ∃ (k_z : C(emSpace n, ∀ j : Fin (r + 1), emSpace (n + 2 ^ j.1)))
      (_hk_z : ∀ j : Fin (r + 1),
        cohomologyMap ((emProdProj n r j).comp k_z) (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1)) =
          S.sq (2 ^ j.1) n (ι.ι n))
      (φ_z : SingCohomology (HomotopyFiber k_z (k_z (emBasepoint n))) (n + (2 ^ r + 1 - 1))),
      cohomologyMap (homotopyFiberIncl k_z (emBasepoint n)) (n + (2 ^ r + 1 - 1)) φ_z =
        ∑ j : Fin (r + 1),
          coefActLow S α z (2 ^ r + 1) hz_deg n j.1
            (by
              have hle : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
              omega)
            (loopClass S σ ι n r hn (k_z (emBasepoint n)) j) := by
  have hcoord : ∀ j : Fin (r + 1), ∃ f : C(emSpace n, emSpace (n + 2 ^ j.1)),
      cohomologyMap f (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1)) = S.sq (2 ^ j.1) n (ι.ι n) :=
    fun j => rep_on_emSpace ι (by have := Nat.two_pow_pos j.1; omega) (S.sq (2 ^ j.1) n (ι.ι n))
  choose f hf using hcoord
  let k_z : C(emSpace n, ∀ j : Fin (r + 1), emSpace (n + 2 ^ j.1)) :=
    ⟨fun x j => f j x, continuous_pi fun j => (f j).continuous⟩
  have hk_z : ∀ j : Fin (r + 1),
      cohomologyMap ((emProdProj n r j).comp k_z) (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1)) =
        S.sq (2 ^ j.1) n (ι.ι n) := fun j => by
    have hcomp : (emProdProj n r j).comp k_z = f j := by ext x; rfl
    rw [hcomp]
    exact hf j
  let K := ∀ j : Fin (r + 1), emSpace (n + 2 ^ j.1)
  let x₀ : emSpace n := emBasepoint n
  let b₀ : K := k_z x₀
  let q : ℕ := n + (2 ^ r + 1 - 1)
  have hq : 1 ≤ q := by omega
  let ζ : Fin (r + 1) → SingCohomology K (q + 1) := fun j =>
    cohomologyCast
      (by
        have hpos := Nat.two_pow_pos j.1
        have hle : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        omega : (n + 2 ^ j.1) + (2 ^ r + 1 - 2 ^ j.1) = q + 1)
      (α.act (2 ^ r + 1 - 2 ^ j.1) ⟨z j.1, (hz_deg j.1).2⟩ (n + 2 ^ j.1)
        (cohomologyMap (emProdProj n r j) (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1))))
  have hmem : ∀ j : Fin (r + 1),
      z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1) ∈ steenrodDegreePiece (2 ^ r + 1) := by
    intro j
    have hle : 2 ^ j.1 ≤ 2 ^ r + 1 := by
      have : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1 := steenrodDegreePiece_mul_mem (hz_deg j.1).2 (sq_mem_degreePiece (2 ^ j.1))
    rwa [Nat.sub_add_cancel hle] at h1
  have hkz_term : ∀ j : Fin (r + 1),
      cohomologyMap k_z (q + 1) (ζ j) =
        cohomologyCast (by have := Nat.two_pow_pos r; dsimp [q]; omega : n + (2 ^ r + 1) = q + 1)
          (α.act (2 ^ r + 1) ⟨z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hmem j⟩ n (ι.ι n)) := by
    intro j
    have hle : 2 ^ j.1 ≤ 2 ^ r + 1 := by
      have : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    dsimp only [ζ]
    rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_comp_apply, hk_z j, ← hα.act_sq]
    have hmul_mem :
        z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1) ∈
          steenrodDegreePiece ((2 ^ r + 1 - 2 ^ j.1) + 2 ^ j.1) :=
      steenrodDegreePiece_mul_mem (hz_deg j.1).2 (sq_mem_degreePiece (2 ^ j.1))
    rw [← hα.act_mul (2 ^ r + 1 - 2 ^ j.1) (2 ^ j.1)
      ⟨z j.1, (hz_deg j.1).2⟩ ⟨Specs.SteenrodAlgebra.sq (2 ^ j.1), sq_mem_degreePiece _⟩
      n (ι.ι n) hmul_mem, cohomologyCast_comp]
    have hdeg_eq := act_deg_eq (α := α) n (ι.ι n) (Nat.sub_add_cancel hle)
      ⟨z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hmul_mem⟩
      ⟨z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hmem j⟩ rfl
    rw [← hdeg_eq, cohomologyCast_comp]
  have hkz : cohomologyMap k_z (q + 1) (∑ j : Fin (r + 1), ζ j) = 0 := by
    rw [map_sum]
    have hsum :
        (∑ j : Fin (r + 1), cohomologyMap k_z (q + 1) (ζ j)) =
          cohomologyCast (by have := Nat.two_pow_pos r; dsimp [q]; omega : n + (2 ^ r + 1) = q + 1)
            (α.act (2 ^ r + 1)
              (∑ j : Fin (r + 1),
                (⟨z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hmem j⟩ :
                  ↥(steenrodDegreePiece (2 ^ r + 1))))
              n (ι.ι n)) := by
      rw [act_sum hα, map_sum]
      exact Finset.sum_congr rfl fun j _ => hkz_term j
    rw [hsum]
    have hrel_sub :
        (∑ j : Fin (r + 1),
          (⟨z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hmem j⟩ :
            ↥(steenrodDegreePiece (2 ^ r + 1)))) = 0 := by
      ext
      simpa [AddSubmonoidClass.coe_finset_sum] using hz_cyc
    rw [hrel_sub, act_zero_elem hα, map_zero]
  obtain ⟨φ_z, hφ_z⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ k_z x₀ hq
    (∑ j : Fin (r + 1), ζ j) hkz
  refine ⟨k_z, hk_z, φ_z, ?_⟩
  rw [hφ_z, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [ζ, coefActLow]
  exact evalSuspLoop_act_emProdProj S α σ hα hσ ι n r hn b₀ j ⟨z j.1, (hz_deg j.1).2⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageLift
