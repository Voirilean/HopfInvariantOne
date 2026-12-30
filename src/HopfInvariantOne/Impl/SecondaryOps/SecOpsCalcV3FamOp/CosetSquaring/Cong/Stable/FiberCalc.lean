import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

/-!
# Fiber-level cancellation for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE`

Proves that the universal difference class `D ∈ H^{5·2^{k+1}}(E''; ℤ₂)` built from
`maps.f₃^* φ₂`, `a0k · maps.f₁^* φ₁`, `a0k' · maps.f₂^* φ₁`, and `∑ j, b_j · ψ_univ j`
restricts to `0` on the fiber `F'' = Ω(∏_{i < 2(k+1)} K(ℤ₂, 3·2^{k+1} + degC0'' k i))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.FiberCalc

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

private lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h; rfl

private lemma cohomologyCast_trans_apply {X : Type} [TopologicalSpace X]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma act_cast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] {d m n : ℕ} (h : m = n)
    (a : ↥(steenrodDegreePiece d)) (x : SingCohomology X m) :
    α.act d a n (cohomologyCast h x) =
      cohomologyCast (congrArg (· + d) h) (α.act d a m x) := by
  subst h; rfl

private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (d n : ℕ) (x : SingCohomology X n) :
    α.act d (0 : ↥(steenrodDegreePiece d)) n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  exact (add_left_eq_self).mp h.symm

private lemma act_sum_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (d n : ℕ) (f : ι → ↥(steenrodDegreePiece d))
    (x : SingCohomology X n) :
    α.act d (∑ j ∈ s, f j) n x = ∑ j ∈ s, α.act d (f j) n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero_elem hα]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hα.act_add, ih, Finset.sum_insert ha]

private lemma act_congr_val {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] {d n : ℕ}
    {a b : ↥(steenrodDegreePiece d)} (h : (a : SteenrodAlgebra) = (b : SteenrodAlgebra))
    (x : SingCohomology X n) :
    α.act d a n x = α.act d b n x := by
  have hab : a = b := Subtype.ext h
  rw [hab]

private lemma act_multiCoefAct_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (k m N d_a M_tot n_tot : ℕ) (hN : 1 ≤ N)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d_a)
    (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hw : ∀ i : Fin (2 * (k + 1)),
      (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i))
    (i : Fin (2 * (k + 1))) (y : SingCohomology X (m + degC0'' k i - 1))
    (hM_deg : degC0'' k i ≤ M_tot)
    (hN_d : N + d_a = M_tot)
    (h1 : (m + (N - 1)) + d_a = n_tot)
    (h2 : (m + degC0'' k i - 1) + (M_tot - degC0'' k i) = n_tot)
    (haw : a * w i ∈ steenrodDegreePiece (M_tot - degC0'' k i)) :
    cohomologyCast h1 (α.act d_a ⟨a, ha⟩ (m + (N - 1))
      (multiCoefAct S α k m N hN w hw i y)) =
    cohomologyCast h2
      (α.act (M_tot - degC0'' k i) ⟨a * w i, haw⟩ (m + degC0'' k i - 1) y) := by
  unfold multiCoefAct
  split_ifs with hle
  · rw [act_cast, cohomologyCast_trans_apply]
    have hsum : d_a + (N - degC0'' k i) = M_tot - degC0'' k i := by omega
    have hmul := hα.act_mul d_a (N - degC0'' k i) ⟨a, ha⟩ ⟨w i, (hw i).2⟩
      (m + degC0'' k i - 1) y (steenrodDegreePiece_mul_mem ha (hw i).2)
    rw [← hmul, cohomologyCast_trans_apply]
    have hdeg_eq : M_tot - degC0'' k i = d_a + (N - degC0'' k i) := hsum.symm
    revert haw h2
    rw [hdeg_eq]
    intro haw h2
    rfl
  · have hlt : N < degC0'' k i := by omega
    have hw0 : w i = 0 := (hw i).1 hlt
    rw [map_zero, map_zero]
    have haw0 : (⟨a * w i, haw⟩ : ↥(steenrodDegreePiece (M_tot - degC0'' k i))) = 0 := by
      ext; simp [hw0]
    rw [haw0, act_zero_elem hα, map_zero]

private lemma act_cast_mul_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {d_a d_w d_aw m n_mid n_tot : ℕ}
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d_a)
    (w : SteenrodAlgebra) (hw : w ∈ steenrodDegreePiece d_w)
    (haw : a * w ∈ steenrodDegreePiece d_aw)
    (hd : d_a + d_w = d_aw)
    (h_mid : m + d_w = n_mid)
    (h1 : n_mid + d_a = n_tot)
    (h2 : m + d_aw = n_tot)
    (y : SingCohomology X m) :
    cohomologyCast h1 (α.act d_a ⟨a, ha⟩ n_mid (cohomologyCast h_mid (α.act d_w ⟨w, hw⟩ m y))) =
    cohomologyCast h2 (α.act d_aw ⟨a * w, haw⟩ m y) := by
  rw [act_cast, cohomologyCast_trans_apply]
  have hmul := hα.act_mul d_a d_w ⟨a, ha⟩ ⟨w, hw⟩ m y (steenrodDegreePiece_mul_mem ha hw)
  rw [← hmul, cohomologyCast_trans_apply]
  subst hd
  rfl

private lemma a0k_iotaK_mem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} {d₁ : StdCycle S α k} {a0k : SteenrodAlgebra}
    (ha0k : a0k ∈ steenrodDegreePiece (3 * 2 ^ k)) (i : Fin (2 * (k + 1))) :
    a0k * iotaK k d₁.z i ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - degC0'' k i) := by
  by_cases hlt : 2 ^ k + 1 < degC0'' k i
  · rw [(iotaK_deg d₁ i).1 hlt, mul_zero]; exact Submodule.zero_mem _
  · have hm := steenrodDegreePiece_mul_mem ha0k (iotaK_deg d₁ i).2
    have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    have heq : 3 * 2 ^ k + (2 ^ k + 1 - degC0'' k i) =
        2 ^ (k + 2) + 1 - degC0'' k i := by omega
    rw [heq] at hm; exact hm

private lemma a0k'_rhoK_mem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} {M : AdemRightMulMatrix k} {d₁ : StdCycle S α k} {a0k' : SteenrodAlgebra}
    (ha0k' : a0k' ∈ steenrodDegreePiece (2 ^ k)) (i : Fin (2 * (k + 1))) :
    a0k' * rhoK k M d₁.z i ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - degC0'' k i) := by
  have hm := steenrodDegreePiece_mul_mem ha0k' (rhoK_deg M d₁ i)
  have hle := degC0''_le k i
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  have heq : 2 ^ k + (3 * 2 ^ k + 1 - degC0'' k i) =
      2 ^ (k + 2) + 1 - degC0'' k i := by omega
  rw [heq] at hm; exact hm

private lemma aux_prod_mem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} {hk : 3 ≤ k} {d₁ : StdCycle S α k} {d₂ : StdCycle S α (k + 1)}
    (alg : SquaringAlgData S α k hk d₁ d₂) (j : Fin alg.numAux) (i : Fin (2 * (k + 1))) :
    alg.b j * alg.w j i ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - degC0'' k i) := by
  have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
  by_cases hlt : alg.N j < degC0'' k i
  · rw [(alg.hw_deg j i).1 hlt, mul_zero]; exact Submodule.zero_mem _
  · have hm := steenrodDegreePiece_mul_mem (alg.hb j) (alg.hw_deg j i).2
    have heq : (2 ^ (k + 2) + 1 - alg.N j) + (alg.N j - degC0'' k i) =
        2 ^ (k + 2) + 1 - degC0'' k i := by omega
    rw [heq] at hm; exact hm

private lemma aux_sum_mem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} {hk : 3 ≤ k} {d₁ : StdCycle S α k} {d₂ : StdCycle S α (k + 1)}
    (alg : SquaringAlgData S α k hk d₁ d₂) (i : Fin (2 * (k + 1))) :
    (∑ j : Fin alg.numAux, alg.b j * alg.w j i) ∈
      steenrodDegreePiece (2 ^ (k + 2) + 1 - degC0'' k i) :=
  Submodule.sum_mem _ fun j _ => aux_prod_mem alg j i

private lemma deg_target_eq (k : ℕ) (i : Fin (2 * (k + 1))) :
    (3 * 2 ^ (k + 1) + degC0'' k i - 1) + (2 ^ (k + 2) + 1 - degC0'' k i) =
      5 * 2 ^ (k + 1) := by
  have h1 := degC0''_pos k i
  have h2 := degC0''_le k i
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  omega

private lemma term1_fiber
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
    (u₁ : UniversalCosetOp S α σ ι k hk d₁)
    (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂)
    (alg : SquaringAlgData S α k hk d₁ d₂)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (maps : MultiStageFibrationMaps S α σ ι k hk hk1 alg.M d₁ d₂ u₁ u₂ k'')
    (hdeg1 : (3 * 2 ^ (k + 1) + 2 ^ k) + 3 * 2 ^ k = 5 * 2 ^ (k + 1))
    (hdeg1' : 3 * 2 ^ (k + 1) + (d₁.N - 1) = 3 * 2 ^ (k + 1) + 2 ^ k) :
    cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (5 * 2 ^ (k + 1))
      (cohomologyCast hdeg1
        (α.act (3 * 2 ^ k) ⟨alg.a0k, alg.ha0k⟩ (3 * 2 ^ (k + 1) + 2 ^ k)
          (cohomologyCast hdeg1'
            (cohomologyMap maps.f₁ (3 * 2 ^ (k + 1) + (d₁.N - 1))
              (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)))) =
    ∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨alg.a0k * iotaK k d₁.z i, a0k_iotaK_mem alg.ha0k i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1)
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
            (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) := by
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_cast, maps.hf₁_fiber,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact act_multiCoefAct_eq hα k (3 * 2 ^ (k + 1)) (2 ^ k + 1) (3 * 2 ^ k)
    (2 ^ (k + 2) + 1) (5 * 2 ^ (k + 1)) (Nat.succ_pos _)
    alg.a0k alg.ha0k (iotaK k d₁.z) (iotaK_deg d₁) i _
    (by have := degC0''_le k i; omega) (by omega) hdeg1 (deg_target_eq k i)
    (a0k_iotaK_mem alg.ha0k i)

private lemma term2_fiber
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
    (u₁ : UniversalCosetOp S α σ ι k hk d₁)
    (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂)
    (alg : SquaringAlgData S α k hk d₁ d₂)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (maps : MultiStageFibrationMaps S α σ ι k hk hk1 alg.M d₁ d₂ u₁ u₂ k'')
    (hdeg2 : (4 * 2 ^ (k + 1) + 2 ^ k) + 2 ^ k = 5 * 2 ^ (k + 1))
    (hdeg2' : 4 * 2 ^ (k + 1) + (d₁.N - 1) = 4 * 2 ^ (k + 1) + 2 ^ k) :
    cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (5 * 2 ^ (k + 1))
      (cohomologyCast hdeg2
        (α.act (2 ^ k) ⟨alg.a0k', alg.ha0k'⟩ (4 * 2 ^ (k + 1) + 2 ^ k)
          (cohomologyCast hdeg2'
            (cohomologyMap maps.f₂ (4 * 2 ^ (k + 1) + (d₁.N - 1))
              (u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)))) =
    ∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨alg.a0k' * rhoK k alg.M d₁.z i, a0k'_rhoK_mem alg.ha0k' i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1)
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
            (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) := by
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  rw [cohomologyMap_cast, ← hα.act_natural, cohomologyMap_cast, maps.hf₂_fiber,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact act_cast_mul_eq hα alg.a0k' alg.ha0k' (rhoK k alg.M d₁.z i) (rhoK_deg alg.M d₁ i)
    (a0k'_rhoK_mem alg.ha0k' i) (by have := degC0''_le k i; omega) _ hdeg2
    (deg_target_eq k i) _

private lemma aux_term_fiber
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
    (alg : SquaringAlgData S α k hk d₁ d₂)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (ψ_univ : (j : Fin alg.numAux) →
      SingCohomology
        (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1) + (alg.N j - 1)))
    (hψ_fiber : ∀ j : Fin alg.numAux,
      cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j) =
        ∑ i : Fin (2 * (k + 1)),
          multiCoefAct S α k (3 * 2 ^ (k + 1)) (alg.N j)
            (by have := algN_bounds k hk (alg.N j) (alg.hN_range j); omega)
            (alg.w j) (alg.hw_deg j) i
            (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
              (by have := Nat.two_pow_pos (k + 1); omega)
              (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) :
    cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (5 * 2 ^ (k + 1))
      (∑ j : Fin alg.numAux,
        cohomologyCast
          (by
            have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
            have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
            omega :
            (3 * 2 ^ (k + 1) + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
              5 * 2 ^ (k + 1))
          (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
            (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j))) =
    ∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨∑ j : Fin alg.numAux, alg.b j * alg.w j i, aux_sum_mem alg i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1)
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
            (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) := by
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  rw [map_sum]
  have hstep :
      (∑ j : Fin alg.numAux,
        cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (5 * 2 ^ (k + 1))
          (cohomologyCast
            (by
              have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
              omega :
              (3 * 2 ^ (k + 1) + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
                5 * 2 ^ (k + 1))
            (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
              (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j)))) =
      ∑ j : Fin alg.numAux, ∑ i : Fin (2 * (k + 1)),
        cohomologyCast (deg_target_eq k i)
          (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
            ⟨alg.b j * alg.w j i, aux_prod_mem alg j i⟩
            (3 * 2 ^ (k + 1) + degC0'' k i - 1)
            (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
              (by have := Nat.two_pow_pos (k + 1); omega)
              (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cohomologyMap_cast, ← hα.act_natural, hψ_fiber j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
    exact act_multiCoefAct_eq hα k (3 * 2 ^ (k + 1)) (alg.N j)
      (2 ^ (k + 2) + 1 - alg.N j) (2 ^ (k + 2) + 1) (5 * 2 ^ (k + 1)) (by omega)
      (alg.b j) (alg.hb j) (alg.w j) (alg.hw_deg j) i _
      (by have := degC0''_le k i; omega) (by omega) _ (deg_target_eq k i)
      (aux_prod_mem alg j i)
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sum, ← act_sum_elem hα]
  congr 1
  exact act_congr_val (by simp [AddSubmonoidClass.coe_finset_sum]) _

private lemma fiber_sum_cancel
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {k : ℕ} {hk : 3 ≤ k} {d₁ : StdCycle S α k} {d₂ : StdCycle S α (k + 1)}
    (alg : SquaringAlgData S α k hk d₁ d₂)
    (y : (i : Fin (2 * (k + 1))) → SingCohomology X (3 * 2 ^ (k + 1) + degC0'' k i - 1)) :
    (∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨rhoKSucc k alg.M d₂.z i, rhoKSucc_deg alg.M d₂ i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1) (y i))) -
    (∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨alg.a0k * iotaK k d₁.z i, a0k_iotaK_mem alg.ha0k i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1) (y i))) -
    (∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨alg.a0k' * rhoK k alg.M d₁.z i, a0k'_rhoK_mem alg.ha0k' i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1) (y i))) -
    (∑ i : Fin (2 * (k + 1)),
      cohomologyCast (deg_target_eq k i)
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i)
          ⟨∑ j : Fin alg.numAux, alg.b j * alg.w j i, aux_sum_mem alg i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1) (y i))) = 0 := by
  rw [sub_sub, sub_sub, sub_eq_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add, ← map_add, ← hα.act_add, ← hα.act_add]
  congr 1
  exact act_congr_val (by simpa [add_assoc] using alg.hdecomp i) (y i)

theorem fiber_diff_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
    (u₁ : UniversalCosetOp S α σ ι k hk d₁)
    (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂)
    (alg : SquaringAlgData S α k hk d₁ d₂)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (maps : MultiStageFibrationMaps S α σ ι k hk hk1 alg.M d₁ d₂ u₁ u₂ k'')
    (ψ_univ : (j : Fin alg.numAux) →
      SingCohomology
        (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1) + (alg.N j - 1)))
    (hψ_fiber : ∀ j : Fin alg.numAux,
      cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j) =
        ∑ i : Fin (2 * (k + 1)),
          multiCoefAct S α k (3 * 2 ^ (k + 1)) (alg.N j)
            (by have := algN_bounds k hk (alg.N j) (alg.hN_range j); omega)
            (alg.w j) (alg.hw_deg j) i
            (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
              (by have := Nat.two_pow_pos (k + 1); omega)
              (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) :
    cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (5 * 2 ^ (k + 1))
      (cohomologyCast
          (by rw [d₂.hNk]; simp only [Nat.add_sub_cancel]; omega :
            4 * 2 ^ (k + 1) + (d₂.N - 1) = 5 * 2 ^ (k + 1))
        (cohomologyMap maps.f₃ (4 * 2 ^ (k + 1) + (d₂.N - 1))
          (u₂.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ) -
      cohomologyCast
          (by
            have _ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            omega : (3 * 2 ^ (k + 1) + 2 ^ k) + 3 * 2 ^ k = 5 * 2 ^ (k + 1))
        (α.act (3 * 2 ^ k) ⟨alg.a0k, alg.ha0k⟩ (3 * 2 ^ (k + 1) + 2 ^ k)
          (cohomologyCast
            (by rw [d₁.hNk]; simp : 3 * 2 ^ (k + 1) + (d₁.N - 1) = 3 * 2 ^ (k + 1) + 2 ^ k)
            (cohomologyMap maps.f₁ (3 * 2 ^ (k + 1) + (d₁.N - 1))
              (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ))) -
      cohomologyCast
          (by
            have _ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            omega : (4 * 2 ^ (k + 1) + 2 ^ k) + 2 ^ k = 5 * 2 ^ (k + 1))
        (α.act (2 ^ k) ⟨alg.a0k', alg.ha0k'⟩ (4 * 2 ^ (k + 1) + 2 ^ k)
          (cohomologyCast
            (by rw [d₁.hNk]; simp : 4 * 2 ^ (k + 1) + (d₁.N - 1) = 4 * 2 ^ (k + 1) + 2 ^ k)
            (cohomologyMap maps.f₂ (4 * 2 ^ (k + 1) + (d₁.N - 1))
              (u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ))) -
      (∑ j : Fin alg.numAux,
        cohomologyCast
          (by
            have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
            have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
            omega :
            (3 * 2 ^ (k + 1) + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
              5 * 2 ^ (k + 1))
          (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
            (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j)))) = 0 := by
  rw [map_sub, map_sub, map_sub]
  rw [cohomologyMap_cast, maps.hf₃_fiber]
  rw [term1_fiber hα ι k hk hk1 d₁ d₂ u₁ u₂ alg k'' maps]
  rw [term2_fiber hα ι k hk hk1 d₁ d₂ u₁ u₂ alg k'' maps]
  rw [aux_term_fiber hα ι k hk d₁ d₂ alg k'' ψ_univ hψ_fiber]
  exact fiber_sum_cancel hα alg _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.FiberCalc
