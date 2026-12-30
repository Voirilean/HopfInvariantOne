import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.PiKunneth
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.EMSpan
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.ActInj

/-!
# Inductive Step `TwoStageStdCycleVanishAt (r - 1) → MidDegPullbackVanishAt r`

Proves `AuxStdFibMidStep`: assuming `AuxStableEMSpan` and `TwoStageStdCycleVanishAt (r - 1)` for
`r ≥ 3`, every class `w ∈ H^{2·2^p + 2^{r-1}}(E₁)` on the two-stage Postnikov space over
`K(ℤ₂, 2·2^p)` with classifying map realizing `(Sq^{2^0}, ..., Sq^{2^{r-1}})` pulls back to `0`
along any lift `g₁ : |Sing(ℂP^∞)| → E₁` of `y^{2^p}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.PiKunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.EMSpan
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.ActInj

noncomputable section

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 u) = cohomologyCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cast' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (u : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h u) = cohomologyCast h (cohomologyMap f a u) := by
  subst h; rfl

private lemma act_cast' {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : SingCohomology X m₁) :
    α.act d a m₂ (cohomologyCast h u) =
      cohomologyCast (by omega : m₁ + d = m₂ + d) (α.act d a m₁ u) := by
  subst h; rfl

private lemma susp_cast' {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : SingCohomology X a) :
    σ.susp b hb (cohomologyCast h u) =
      cohomologyCast (by omega : a + 1 = b + 1) (σ.susp a ha u) := by
  subst h; rfl

private lemma isNConnected_mono {X : Type} [TopologicalSpace X] {a b : ℕ}
    (hle : a ≤ b) (h : IsNConnected b X) : IsNConnected a X :=
  ⟨h.1, fun k hk1 hk2 => h.2 k hk1 (le_trans hk2 hle)⟩

private lemma act_mul_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {d₁ d₂ d : ℕ} (hd : d₁ + d₂ = d)
    (a : ↥(steenrodDegreePiece d₁)) (b : ↥(steenrodDegreePiece d₂))
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hab : a.1 * b.1 ∈ steenrodDegreePiece d) :
    α.act d ⟨a.1 * b.1, hab⟩ m u =
      cohomologyCast (by omega : (m + d₂) + d₁ = m + d) (α.act d₁ a (m + d₂) (α.act d₂ b m u)) := by
  subst hd
  have hm := hα.act_mul d₁ d₂ a b m u hab
  have h2 := congrArg (cohomologyCast (by omega : (m + d₂) + d₁ = m + (d₁ + d₂))) hm
  rw [cohomologyCast_trans'] at h2
  exact h2

private lemma auxStdFibMidStep_aux
    (hEM : AuxStableEMSpan)
    (r : ℕ) (_hr : 3 ≤ r) (hIH : TwoStageStdCycleVanishAt (r - 1))
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveSpaceAxioms S CP)
    (p' : ℕ) (hp' : 2 ≤ p') (hrp' : r - 1 ≤ p')
    (m : ℕ) (hm_eq : m = 4 * 2 ^ p' + 0)
    (hm_cp : 2 * 2 ^ (p' + 1) = m)
    (k₁ : C(emSpace m, ∀ j : Fin ((r - 1) + 1), emSpace (m + 2 ^ j.1)))
    (hk₁ : ∀ j : Fin ((r - 1) + 1),
      cohomologyMap ((emProdProj m (r - 1) j).comp k₁) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) =
        S.sq (2 ^ j.1) m (ι.ι m))
    (g₁ : C(GeomReal (singSimpSet CP.space), HomotopyFiber k₁ (k₁ (emBasepoint m))))
    (hg₁ : cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
      cohomologyMap (geomRealCounit CP.space) m
        (cohomologyCast hm_cp (cupPowEven CP.y (2 ^ (p' + 1)))))
    (w : SingCohomology (HomotopyFiber k₁ (k₁ (emBasepoint m))) (m + 2 ^ (r - 1))) :
    cohomologyMap g₁ (m + 2 ^ (r - 1)) w = 0 := by
  subst hm_eq
  let m : ℕ := 4 * 2 ^ p' + 0
  let q : ℕ := m + 2 ^ (r - 1)
  have hp2_ge : 4 ≤ 2 ^ p' := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ p' := Nat.pow_le_pow_right (by omega) hp'
  have hr_pow_le : 2 ^ (r - 1) ≤ 2 ^ p' := Nat.pow_le_pow_right (by omega) hrp'
  have hr_pow_pos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
  have hm_ge : 16 ≤ m := by dsimp [m]; omega
  let B := emSpace m
  let K := ∀ j : Fin ((r - 1) + 1), emSpace (m + 2 ^ j.1)
  let x₀ : B := emBasepoint m
  let b₀ : K := k₁ x₀
  have hB : IsNConnected (m - 1) B := isNConnected_emSpace m (by omega)
  have hK : IsNConnected (m - 1) K := isNConnected_pi fun j => by
    have hj_pos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow _ _ (by omega)
    exact isNConnected_mono (by omega) (isNConnected_emSpace (m + 2 ^ j.1) (by omega))
  -- Step 1: Pull `i₁^* w` back along `evalSuspLoop` to `u ∈ H^{q+1}(K)` with `k₁^* u = 0`.
  have heval_bij := evalSuspLoop_bijective S σ hS hσ (m - 1) (by omega) hK b₀ (q := q)
    (by dsimp [q]; omega) (by dsimp [q, m]; omega)
  obtain ⟨u, hu⟩ := heval_bij.2 (cohomologyMap (homotopyFiberIncl k₁ x₀) q w)
  have hku : cohomologyMap k₁ (q + 1) u = 0 :=
    k_pullback_eq_zero_of_evalSuspLoop_eq_incl S σ hS hσ (m - 1) (by omega) hB hK k₁ x₀
      (by dsimp [q]; omega) (by dsimp [q, m]; omega) u w hu.symm
  -- Step 2: Künneth split `u = ∑ j, proj_j^* (u_j j)` and express each `u_j j` via `A_{d_j} · ι`.
  obtain ⟨u_j, hu_split⟩ := piCohomSplit_of_isNConnected (r - 1) (n := m - 1) (by omega)
    (fun j : Fin ((r - 1) + 1) => emSpace (m + 2 ^ j.1))
    (fun j => by
      have hj_pos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow _ _ (by omega)
      exact isNConnected_mono (by omega) (isNConnected_emSpace (m + 2 ^ j.1) (by omega)))
    (fun j => emBasepoint (m + 2 ^ j.1)) (q := q + 1)
    (by dsimp [q]; omega) (by dsimp [q, m]; omega) u
  have hspan_each : ∀ j : Fin ((r - 1) + 1),
      ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (2 ^ (r - 1) + 1 - 2 ^ j.1)),
        u_j j = cohomologyCast
          (by
            have hj_le : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            dsimp [q]; omega : (m + 2 ^ j.1) + (2 ^ (r - 1) + 1 - 2 ^ j.1) = q + 1)
          (α.act (2 ^ (r - 1) + 1 - 2 ^ j.1) ⟨a, ha⟩ (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1))) := by
    intro j
    have hj_pos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow _ _ (by omega)
    have hj_le : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdeg_eq : q + 1 = (m + 2 ^ j.1) + (2 ^ (r - 1) + 1 - 2 ^ j.1) := by dsimp [q]; omega
    obtain ⟨a, ha, hau⟩ := emSpace_stable_span hEM hS hα hσ ι
      (m := m + 2 ^ j.1) (d := 2 ^ (r - 1) + 1 - 2 ^ j.1)
      (by omega) (by omega) (by dsimp [m]; omega)
      (cohomologyCast hdeg_eq (u_j j))
    refine ⟨a, ha, ?_⟩
    have hcast := congrArg (cohomologyCast hdeg_eq.symm) hau
    rw [cohomologyCast_trans'] at hcast
    exact hcast
  choose z_j hz_j_mem hu_j_eq using hspan_each
  -- Step 3: Assemble `z : ℕ →₀ SteenrodAlgebra` and prove `hz_deg`, `hz_supp`, `hz_cyc`.
  let z : ℕ →₀ SteenrodAlgebra :=
    ∑ j : Fin ((r - 1) + 1), Finsupp.single j.1 (z_j j)
  have hz_eval : ∀ j : Fin ((r - 1) + 1), z j.1 = z_j j := by
    intro j
    dsimp only [z]
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single j]
    · exact Finsupp.single_eq_same
    · intro i _ hij
      exact Finsupp.single_eq_of_ne (fun h => hij (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ j) h
  have hz_supp : ∀ j : ℕ, r - 1 < j → z j = 0 := by
    intro j hj
    dsimp only [z]
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact Finsupp.single_eq_of_ne (by omega)
  have hz_deg : FreeHomogDeg z (2 ^ (r - 1) + 1) := by
    intro j
    by_cases hj : j < (r - 1) + 1
    · have hjeq : z j = z_j ⟨j, hj⟩ := hz_eval ⟨j, hj⟩
      have hj_le : 2 ^ j ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨fun hgt => by omega, ?_⟩
      rw [hjeq]; exact hz_j_mem ⟨j, hj⟩
    · have hz0 : z j = 0 := hz_supp j (by omega)
      rw [hz0]
      exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
  have hcyc_mem :
      (∑ j : Fin ((r - 1) + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1)) ∈
        steenrodDegreePiece (2 ^ (r - 1) + 1) := by
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj_le : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := steenrodDegreePiece_mul_mem (2 ^ (r - 1) + 1 - 2 ^ j.1) (2 ^ j.1)
      (hz_deg j.1).2 (sq_mem_degreePiece (2 ^ j.1))
    have heq : (2 ^ (r - 1) + 1 - 2 ^ j.1) + 2 ^ j.1 = 2 ^ (r - 1) + 1 := by omega
    rw [heq] at hmul; exact hmul
  have hact_sum :
      α.act (2 ^ (r - 1) + 1)
        ⟨∑ j : Fin ((r - 1) + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hcyc_mem⟩
        m (ι.ι m) = 0 := by
    have hsum_terms :
        α.act (2 ^ (r - 1) + 1)
          ⟨∑ j : Fin ((r - 1) + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hcyc_mem⟩
          m (ι.ι m) =
        ∑ j : Fin ((r - 1) + 1),
          cohomologyCast (by dsimp [q]; omega : q + 1 = m + (2 ^ (r - 1) + 1))
            (cohomologyMap k₁ (q + 1)
              (cohomologyMap (ContinuousMap.eval j) (q + 1) (u_j j))) := by
      have hsub_sum :
          (⟨∑ j : Fin ((r - 1) + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), hcyc_mem⟩ :
            ↥(steenrodDegreePiece (2 ^ (r - 1) + 1))) =
          ∑ j : Fin ((r - 1) + 1),
            ⟨z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1), by
              have hj_le : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have hmul := steenrodDegreePiece_mul_mem (2 ^ (r - 1) + 1 - 2 ^ j.1) (2 ^ j.1)
                (hz_deg j.1).2 (sq_mem_degreePiece (2 ^ j.1))
              have heq : (2 ^ (r - 1) + 1 - 2 ^ j.1) + 2 ^ j.1 = 2 ^ (r - 1) + 1 := by omega
              rw [heq] at hmul; exact hmul⟩ := by
        ext; simp [AddSubmonoidClass.coe_finset_sum]
      rw [hsub_sum]
      have hact_finset : ∀ (s : Finset (Fin ((r - 1) + 1)))
          (f : Fin ((r - 1) + 1) → ↥(steenrodDegreePiece (2 ^ (r - 1) + 1))),
          α.act (2 ^ (r - 1) + 1) (∑ j ∈ s, f j) m (ι.ι m) =
            ∑ j ∈ s, α.act (2 ^ (r - 1) + 1) (f j) m (ι.ι m) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp [act_zero' hα]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hα.act_add, ih]
      rw [hact_finset]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_le : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have heq_deg : (2 ^ (r - 1) + 1 - 2 ^ j.1) + 2 ^ j.1 = 2 ^ (r - 1) + 1 := by omega
      have hact_j := act_mul_eq hα heq_deg
        ⟨z j.1, (hz_deg j.1).2⟩ ⟨Specs.SteenrodAlgebra.sq (2 ^ j.1), sq_mem_degreePiece _⟩
        m (ι.ι m) (by
          have hmul := steenrodDegreePiece_mul_mem (2 ^ (r - 1) + 1 - 2 ^ j.1) (2 ^ j.1)
            (hz_deg j.1).2 (sq_mem_degreePiece (2 ^ j.1))
          rw [heq_deg] at hmul; exact hmul)
      rw [hα.act_sq] at hact_j
      rw [hact_j, hu_j_eq j, cohomologyMap_cast', cohomologyMap_cast', cohomologyCast_trans']
      conv_rhs => rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      change _ = cohomologyCast _ (cohomologyMap ((emProdProj m (r - 1) j).comp k₁) _ _)
      rw [← hα.act_natural, hk₁ j]
      have hz_sub : (⟨z j.1, (hz_deg j.1).2⟩ : ↥(steenrodDegreePiece (2 ^ (r - 1) + 1 - 2 ^ j.1))) =
          ⟨z_j j, hz_j_mem j⟩ := Subtype.ext (hz_eval j)
      rw [hz_sub]
    rw [hsum_terms, ← map_sum, ← map_sum, ← hu_split, hku, map_zero]
  have hz_cyc : ∑ j : Fin ((r - 1) + 1), z j.1 * Specs.SteenrodAlgebra.sq (2 ^ j.1) = 0 := by
    have h0 := em_act_injective hS hα ι (m := m) (d := 2 ^ (r - 1) + 1)
      (by omega) (by dsimp [m]; omega) _ hact_sum
    exact congrArg Subtype.val h0
  -- Step 4: Identify `i₁^* w = ∑ j, coefActLow z (loopClass j)`.
  have hw_fiber :
      cohomologyMap (homotopyFiberIncl k₁ x₀) (m + (2 ^ (r - 1) + 1 - 1)) w =
        ∑ j : Fin ((r - 1) + 1),
          coefActLow S α z (2 ^ (r - 1) + 1) hz_deg m j.1
            (by
              have hle : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega)
            (loopClass S σ ι m (r - 1) (by omega) b₀ j) := by
    change cohomologyMap (homotopyFiberIncl k₁ x₀) q w = _
    rw [← hu, hu_split, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_pos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow _ _ (by omega)
    have hj_le : 2 ^ j.1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    apply (σ.susp q (by dsimp [q]; omega)).injective
    change σ.susp q (by dsimp [q]; omega)
        ((σ.susp q (by dsimp [q]; omega)).symm
          (cohomologyMap (evalLoop K b₀) (q + 1)
            (cohomologyMap (ContinuousMap.eval j) (q + 1) (u_j j)))) = _
    rw [(σ.susp q (by dsimp [q]; omega)).apply_symm_apply]
    have hsc :
        σ.susp q (by dsimp [q]; omega)
          (coefActLow S α z (2 ^ (r - 1) + 1) hz_deg m j.1
            (by omega) (loopClass S σ ι m (r - 1) (by omega) b₀ j)) =
        cohomologyCast (by dsimp [q]; omega : (m + 2 ^ j.1 - 1 + (2 ^ (r - 1) + 1 - 2 ^ j.1)) + 1 = q + 1)
          (σ.susp (m + 2 ^ j.1 - 1 + (2 ^ (r - 1) + 1 - 2 ^ j.1)) (by omega)
            (α.act (2 ^ (r - 1) + 1 - 2 ^ j.1) ⟨z j.1, (hz_deg j.1).2⟩ (m + 2 ^ j.1 - 1)
              (loopClass S σ ι m (r - 1) (by omega) b₀ j))) :=
      susp_cast' (σ := σ) (by dsimp [q]; omega) (by omega) (by dsimp [q]; omega) _
    rw [hsc]
    have hsusp_act := susp_act hS hα hσ.props (2 ^ (r - 1) + 1 - 2 ^ j.1)
      ⟨z j.1, (hz_deg j.1).2⟩ (m + 2 ^ j.1 - 1) (by omega)
      (loopClass S σ ι m (r - 1) (by omega) b₀ j)
    have hloop_susp :
        σ.susp (m + 2 ^ j.1 - 1) (by omega) (loopClass S σ ι m (r - 1) (by omega) b₀ j) =
          cohomologyCast (by omega : m + 2 ^ j.1 = (m + 2 ^ j.1 - 1) + 1)
            (cohomologyMap ((emProdProj m (r - 1) j).comp (evalLoop K b₀))
              (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1))) := by
      unfold loopClass
      exact (σ.susp (m + 2 ^ j.1 - 1) (by omega)).apply_symm_apply _
    have hrhs :
        cohomologyCast (by dsimp [q]; omega : (m + 2 ^ j.1 - 1 + (2 ^ (r - 1) + 1 - 2 ^ j.1)) + 1 = q + 1)
          (σ.susp (m + 2 ^ j.1 - 1 + (2 ^ (r - 1) + 1 - 2 ^ j.1)) (by omega)
            (α.act (2 ^ (r - 1) + 1 - 2 ^ j.1) ⟨z j.1, (hz_deg j.1).2⟩ (m + 2 ^ j.1 - 1)
              (loopClass S σ ι m (r - 1) (by omega) b₀ j))) =
        cohomologyCast (by dsimp [q]; omega : (m + 2 ^ j.1) + (2 ^ (r - 1) + 1 - 2 ^ j.1) = q + 1)
          (α.act (2 ^ (r - 1) + 1 - 2 ^ j.1) ⟨z j.1, (hz_deg j.1).2⟩ (m + 2 ^ j.1)
            (cohomologyMap ((emProdProj m (r - 1) j).comp (evalLoop K b₀))
              (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)))) := by
      have h1 := congrArg (cohomologyCast (by dsimp [q]; omega :
          (m + 2 ^ j.1 - 1 + 1) + (2 ^ (r - 1) + 1 - 2 ^ j.1) = q + 1)) hsusp_act
      rw [cohomologyCast_trans'] at h1
      rw [← h1, hloop_susp, act_cast', cohomologyCast_trans']
    rw [hrhs, hα.act_natural, ← cohomologyMap_cast', hu_j_eq j]
    have hz_sub : (⟨z j.1, (hz_deg j.1).2⟩ : ↥(steenrodDegreePiece (2 ^ (r - 1) + 1 - 2 ^ j.1))) =
        ⟨z_j j, hz_j_mem j⟩ := Subtype.ext (hz_eval j)
    rw [hz_sub, ← LinearMap.comp_apply, ← cohomologyMap_comp]
    rfl
  -- Step 5: Apply `TwoStageStdCycleVanishAt (r - 1)` at `p' = p - 1`, `s = 0`.
  obtain ⟨η, hη⟩ := (counit_cohomology_bijective CP.space q).2 (cohomologyMap g₁ q w)
  have hη_zero : η = 0 :=
    hIH S α σ hS hα hσ ι CP hCP p' hp' hrp' 0 z hz_deg hz_supp hz_cyc k₁ hk₁ w hw_fiber g₁
      (by simpa [iterSuspEquiv] using hg₁)
      η (by simpa [iterSuspEquiv] using hη.symm)
  rw [← hη, hη_zero, map_zero]

/-- Child 4 (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_MIDSTEP`): inductive step from `r - 1` to `r`
for all `r ≥ 3`. -/
theorem auxStdFibMidStep : AuxStdFibMidStep := by
  intro hEM r hr hIH S α σ hS hα hσ ι CP hCP p hp hrp k₁ hk₁ g₁ hg₁ w
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hp' : 2 ≤ p' := by omega
  have hrp' : r - 1 ≤ p' := by omega
  have hm_eq : 2 * 2 ^ (p' + 1) = 4 * 2 ^ p' + 0 := by rw [Nat.pow_succ]; ring
  exact auxStdFibMidStep_aux hEM r hr hIH S α σ hS hα hσ ι CP hCP p' hp' hrp'
    (2 * 2 ^ (p' + 1)) hm_eq rfl k₁ hk₁ g₁ hg₁ w

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.Basic
