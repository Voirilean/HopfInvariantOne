import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER`

Assembles `UniversalTowerK2Exists` from the three flat parallel children:
1. `KMapTowerK2Exists` (`KMap.Basic.kMapTowerK2Exists`),
2. `StablePhiK2Exists` (`StablePhi.Basic.stablePhiK2Exists`),
3. `StablePhiK2Props` (`StableProps.Basic.stablePhiK2Props`),
by descending suspension induction from the stable range `m ≥ 6` down to all `m ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
open HopfInvariantOne.Specs.ConeRelAux

private theorem cohomologyCast_comp {X : Type} [TopologicalSpace X]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem cohomologyCast_rfl {X : Type} [TopologicalSpace X]
    {a : ℕ} (x : SingCohomology X a) :
    cohomologyCast (rfl : a = a) x = x := rfl

private theorem cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private theorem susp_cohomologyCast {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a)
    (x : SingCohomology X a) :
    σ.susp b (h ▸ ha) (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

private theorem act_cohomologyCast {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d : ℕ} (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    α.act d a n (cohomologyCast h x) =
      cohomologyCast (congrArg (· + d) h) (α.act d a m x) := by
  subst h; rfl

private theorem act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {d : ℕ} {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  have h' : α.act d 0 n x + 0 = α.act d 0 n x + α.act d 0 n x := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private theorem susp_act_sqMonomial {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X] :
    ∀ (I : List ℕ) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology X n),
      cohomologyCast (by omega : (n + I.sum) + 1 = (n + 1) + I.sum)
        (σ.susp (n + I.sum) (by omega)
          (α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ n x)) =
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (n + 1) (σ.susp n hn x)
  | [], n, hn, x => by
    have h0 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by
      ext; simp [sqMonomial, sq_zero]
    change cohomologyCast (by omega : (n + 0) + 1 = (n + 1) + 0)
        (σ.susp (n + 0) (by omega)
          (α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ n x)) =
      α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ (n + 1) (σ.susp n hn x)
    rw [h0, hα.act_sq, hα.act_sq]
    exact hσ.susp_sq 0 n hn x
  | k :: rest, n, hn, x => by
    have hsum : (k :: rest).sum = k + rest.sum := List.sum_cons
    have hmon : sqMonomial (k :: rest) = Specs.SteenrodAlgebra.sq k * sqMonomial rest := by
      simp [sqMonomial]
    have hmem : Specs.SteenrodAlgebra.sq k * sqMonomial rest ∈ steenrodDegreePiece (k + rest.sum) := by
      rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (k :: rest)
    have hmul_lhs := hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x hmem
    have hmul_rhs := hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (n + 1) (σ.susp n hn x) hmem
    have hcast_eq :
        (⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ :
          ↥(steenrodDegreePiece (k + rest.sum))) =
        ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩ := by
      ext; exact hmon
    have h1 :
        cohomologyCast (by omega : (n + (k + rest.sum)) + 1 = ((n + rest.sum) + k) + 1)
          (σ.susp (n + (k + rest.sum)) (by omega)
            (α.act (k + rest.sum) ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩ n x)) =
        σ.susp ((n + rest.sum) + k) (by omega)
          (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ (n + rest.sum)
            (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x)) := by
      rw [← hmul_lhs]
      exact (susp_cohomologyCast σ (by omega : n + (k + rest.sum) = (n + rest.sum) + k)
        (by omega) _).symm
    have h2 :
        cohomologyCast (by omega : ((n + rest.sum) + k) + 1 = ((n + rest.sum) + 1) + k)
          (σ.susp ((n + rest.sum) + k) (by omega)
            (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ (n + rest.sum)
              (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x))) =
        α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((n + rest.sum) + 1)
          (σ.susp (n + rest.sum) (by omega)
            (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x)) := by
      rw [hα.act_sq, hα.act_sq]
      exact hσ.susp_sq k (n + rest.sum) (by omega) _
    have h3 :
        cohomologyCast (by omega : ((n + rest.sum) + 1) + k = ((n + 1) + rest.sum) + k)
          (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((n + rest.sum) + 1)
            (σ.susp (n + rest.sum) (by omega)
              (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x))) =
        α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((n + 1) + rest.sum)
          (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (n + 1)
            (σ.susp n hn x)) := by
      rw [← susp_act_sqMonomial hα hσ rest n hn x, act_cohomologyCast]
    have hcomb := congrArg
      (cohomologyCast (by omega : ((n + rest.sum) + 1) + k = ((n + 1) + rest.sum) + k)) h2
    rw [← h1, cohomologyCast_comp, cohomologyCast_comp, h3, ← hmul_rhs] at hcomb
    have hfinal := congrArg
      (cohomologyCast (by omega : ((n + 1) + rest.sum) + k = (n + 1) + (k + rest.sum))) hcomb
    rw [cohomologyCast_comp, cohomologyCast_comp] at hfinal
    change cohomologyCast (by omega : (n + (k + rest.sum)) + 1 = (n + 1) + (k + rest.sum))
        (σ.susp (n + (k + rest.sum)) (by omega)
          (α.act (k + rest.sum) ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ n x)) =
      α.act (k + rest.sum) ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ (n + 1)
        (σ.susp n hn x)
    rw [hcast_eq]
    simpa [cohomologyCast] using hfinal

private theorem susp_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X]
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology X n) :
    cohomologyCast (by omega : (n + d) + 1 = (n + 1) + d)
      (σ.susp (n + d) (by omega) (α.act d a n x)) =
    α.act d a (n + 1) (σ.susp n hn x) := by
  rcases a with ⟨a, ha⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨I, rfl, rfl⟩
    exact susp_act_sqMonomial hα hσ I n hn x
  · change cohomologyCast _ (σ.susp (n + d) _ (α.act d 0 n x)) = α.act d 0 (n + 1) (σ.susp n hn x)
    rw [act_zero_elem hα, act_zero_elem hα, map_zero, map_zero]
  · intro u v hu hv ihu ihv
    have hadd : (⟨u + v, (steenrodDegreePiece d).add_mem hu hv⟩ : ↥(steenrodDegreePiece d)) =
        ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, hα.act_add, hα.act_add, map_add, map_add, ihu, ihv]
  · intro c u hu ihu
    fin_cases c
    · change cohomologyCast _ (σ.susp (n + d) _ (α.act d (0 • ⟨u, hu⟩) n x)) =
        α.act d (0 • ⟨u, hu⟩) (n + 1) (σ.susp n hn x)
      rw [zero_smul, act_zero_elem hα, act_zero_elem hα, map_zero, map_zero]
    · change cohomologyCast _ (σ.susp (n + d) _ (α.act d (1 • ⟨u, hu⟩) n x)) =
        α.act d (1 • ⟨u, hu⟩) (n + 1) (σ.susp n hn x)
      rw [one_smul]; exact ihu

private theorem mem_indeterminacy_of_susp {S : SteenrodSquareOperations}
    {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + (N - 1))}
    (hy : cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
      (σ.susp (m + (N - 1)) (by omega) y) ∈ indeterminacy S α z N hN (m + 1)) :
    y ∈ indeterminacy S α z N hN m := by
  have hmain : ∀ u : SingCohomology (Suspension X) ((m + 1) + (N - 1)),
      u ∈ indeterminacy S α z N hN (m + 1) →
      (σ.susp (m + (N - 1)) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + (N - 1) = (m + (N - 1)) + 1) u) ∈
        indeterminacy S α z N hN m := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨r, hr, w', rfl⟩
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hw_ge : 1 ≤ m + 2 ^ r - 1 := by omega
      let w : SingCohomology X (m + 2 ^ r - 1) :=
        (σ.susp (m + 2 ^ r - 1) hw_ge).symm
          (cohomologyCast (by omega : (m + 1) + 2 ^ r - 1 = (m + 2 ^ r - 1) + 1) w')
      have hw' : w' = cohomologyCast (by omega : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1)
          (σ.susp (m + 2 ^ r - 1) hw_ge w) := by
        dsimp only [w]
        rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp, cohomologyCast_rfl]
      have hcoef : coefActLow S α z N hN (m + 1) r hr w' =
          cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (coefActLow S α z N hN m r hr w)) := by
        rw [hw']
        simp only [coefActLow]
        rw [susp_cohomologyCast σ (by omega) (by omega), cohomologyCast_comp, act_cohomologyCast,
          ← susp_act hα hσ (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) hw_ge w,
          cohomologyCast_comp, cohomologyCast_comp]
      rw [hcoef, cohomologyCast_comp, cohomologyCast_rfl, LinearEquiv.symm_apply_apply]
      exact Submodule.subset_span ⟨r, hr, w, rfl⟩
    · rw [map_zero, map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ iha ihb; rw [map_add, map_add]; exact Submodule.add_mem _ iha ihb
    · intro c a _ iha; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c iha
  have hres := hmain _ hy
  rw [cohomologyCast_comp, cohomologyCast_rfl, LinearEquiv.symm_apply_apply] at hres
  exact hres

private noncomputable def phiRec
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T) :
    ∀ (step : ℕ) (m : ℕ) (hm : 1 ≤ m), 6 ≤ m + step →
      SingCohomology (HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m))) (m + (d.N - 1))
  | 0, m, _hm, h6 => P.φ m (by omega)
  | step + 1, m, hm, h6 =>
      if h6' : 6 ≤ m then P.φ m h6'
      else
        (σ.susp (m + (d.N - 1)) (by omega)).symm
          (cohomologyCast (by omega : (m + 1) + (d.N - 1) = (m + (d.N - 1)) + 1)
            (cohomologyMap (T.suspE m hm) ((m + 1) + (d.N - 1))
              (phiRec T P step (m + 1) (by omega) (by omega))))

private noncomputable def phiAll
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    (m : ℕ) (hm : 1 ≤ m) :
    SingCohomology (HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m))) (m + (d.N - 1)) :=
  phiRec T P (6 - m) m hm (by omega)

private theorem phiRec_congr_step
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) (m : ℕ) (hm : 1 ≤ m) (h1 : 6 ≤ m + s₁) (h2 : 6 ≤ m + s₂) :
    phiRec T P s₁ m hm h1 = phiRec T P s₂ m hm h2 := by
  subst hs; rfl

private theorem phiRec_of_ge
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    (step m : ℕ) (hm : 1 ≤ m) (h6 : 6 ≤ m + step) (hge : 6 ≤ m) :
    phiRec T P step m hm h6 = P.φ m hge := by
  cases step with
  | zero => rfl
  | succ s => simp [phiRec, hge]

private theorem phiAll_of_ge
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    (m : ℕ) (hm : 1 ≤ m) (hge : 6 ≤ m) :
    phiAll T P m hm = P.φ m hge :=
  phiRec_of_ge T P (6 - m) m hm (by omega) hge

private theorem phiAll_of_lt
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : m < 6) :
    phiAll T P m hm =
      (σ.susp (m + (d.N - 1)) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + (d.N - 1) = (m + (d.N - 1)) + 1)
          (cohomologyMap (T.suspE m hm) ((m + 1) + (d.N - 1))
            (phiAll T P (m + 1) (by omega)))) := by
  have hnot : ¬ (6 ≤ m) := by omega
  rw [phiAll, phiRec_congr_step T P (by omega : 6 - m = (6 - (m + 1)) + 1) m hm (by omega) (by omega)]
  simp only [phiRec, hnot, ↓reduceDIte, phiAll]

private theorem suspE_phiAll_of_lt
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : m < 6) :
    cohomologyMap (T.suspE m hm) ((m + 1) + (d.N - 1)) (phiAll T P (m + 1) (by omega)) =
      cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
        (σ.susp (m + (d.N - 1)) (by omega) (phiAll T P m hm)) := by
  rw [phiAll_of_lt T P m hm hlt, LinearEquiv.apply_symm_apply, cohomologyCast_comp, cohomologyCast_rfl]

private theorem phiAll_fiber
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T) :
    ∀ (step m : ℕ) (hm : 1 ≤ m), 6 - m = step →
      cohomologyMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m)) (m + (d.N - 1))
        (phiAll T P m hm) =
      ∑ r : Fin (d.J + 1),
        coefActLow S α d.z d.N d.hN m r.1
          (by
            have hle : r.1 ≤ 2 := by
              have hr := Nat.lt_succ_iff.mp r.2
              have hJk := d.hJk
              omega
            have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
            have hNk := d.hNk
            omega)
          (loopClass S σ ι m d.J hm ((T.kMap m hm) (emBasepoint m)) r) := by
  intro step
  induction step with
  | zero =>
    intro m hm h0
    have hge : 6 ≤ m := by omega
    rw [phiAll_of_ge T P m hm hge]
    exact P.hφ_fiber m hge
  | succ s ih =>
    intro m hm hs
    have hlt : m < 6 := by omega
    have hnext := ih (m + 1) (by omega) (by omega)
    apply (σ.susp (m + (d.N - 1)) (by omega)).injective
    apply (cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))).injective
    rw [hσ.natural, ← cohomologyMap_cohomologyCast]
    have hlhs :
        cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m)))
            ((m + 1) + (d.N - 1))
            (cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
              (σ.susp (m + (d.N - 1)) (by omega) (phiAll T P m hm))) =
        cohomologyMap ((T.suspE m hm).comp (suspMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m))))
            ((m + 1) + (d.N - 1)) (phiAll T P (m + 1) (by omega)) := by
      rw [← suspE_phiAll_of_lt T P m hm hlt, cohomologyMap_comp]; rfl
    rw [hlhs, T.hsusp_comm m hm ((m + 1) + (d.N - 1)) (phiAll T P (m + 1) (by omega)),
      cohomologyMap_comp]
    change cohomologyMap (T.suspF m hm) ((m + 1) + (d.N - 1))
        (cohomologyMap (homotopyFiberIncl (T.kMap (m + 1) (by omega)) (emBasepoint (m + 1)))
          ((m + 1) + (d.N - 1)) (phiAll T P (m + 1) (by omega))) = _
    rw [hnext, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpos : 0 < 2 ^ r.1 := Nat.two_pow_pos r.1
    have hw_ge : 1 ≤ m + 2 ^ r.1 - 1 := by omega
    have hrN : 2 ^ r.1 ≤ d.N := by
      have hle : r.1 ≤ 2 := by
        have hr := Nat.lt_succ_iff.mp r.2
        have hJk := d.hJk
        omega
      have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
      have hNk := d.hNk
      omega
    simp only [coefActLow]
    rw [cohomologyMap_cohomologyCast, ← hα.act_natural, T.hsuspF_loop m hm r,
      act_cohomologyCast, cohomologyCast_comp,
      susp_cohomologyCast σ (by omega) (by omega), cohomologyCast_comp,
      ← susp_act hα hσ.props (d.N - 2 ^ r.1) ⟨d.z r.1, (d.hN r.1).2⟩ (m + 2 ^ r.1 - 1) hw_ge
        (loopClass S σ ι m d.J hm ((T.kMap m hm) (emBasepoint m)) r),
      cohomologyCast_comp]

private theorem suspE_proj_comp
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (m : ℕ) (hm : 1 ≤ m)
    {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))) :
    cohomologyMap ((homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g)))
      (m + 1) (ι.ι (m + 1)) =
    σ.susp m hm (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) := by
  rw [show (homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g)) =
      ((homotopyFiberProj _ _).comp (T.suspE m hm)).comp (suspMap g) by rfl,
    cohomologyMap_comp]
  change cohomologyMap (suspMap g) (m + 1)
    (cohomologyMap ((homotopyFiberProj _ _).comp (T.suspE m hm)) (m + 1) (ι.ι (m + 1))) = _
  rw [T.hsuspE_proj m hm, ← hσ.natural, cohomologyMap_comp]; rfl

private theorem suspE_phiAll_comp_of_lt
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : m < 6)
    {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))) :
    cohomologyMap ((T.suspE m hm).comp (suspMap g)) ((m + 1) + (d.N - 1))
      (phiAll T P (m + 1) (by omega)) =
    cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
      (σ.susp (m + (d.N - 1)) (by omega) (cohomologyMap g (m + (d.N - 1)) (phiAll T P m hm))) := by
  rw [cohomologyMap_comp]
  change cohomologyMap (suspMap g) ((m + 1) + (d.N - 1))
    (cohomologyMap (T.suspE m hm) ((m + 1) + (d.N - 1)) (phiAll T P (m + 1) (by omega))) = _
  rw [suspE_phiAll_of_lt T P m hm hlt, cohomologyMap_cohomologyCast, ← hσ.natural]

private theorem phiAll_lift_unique_mod
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T) :
    ∀ (step m : ℕ) (hm : 1 ≤ m), 6 - m = step →
      ∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
        cohomologyMap g₁ (m + (d.N - 1)) (phiAll T P m hm) -
          cohomologyMap g₂ (m + (d.N - 1)) (phiAll T P m hm) ∈
          indeterminacy S α d.z d.N d.hN m := by
  intro step
  induction step with
  | zero =>
    intro m hm h0 Y _ g₁ g₂ heq
    have hge : 6 ≤ m := by omega
    rw [phiAll_of_ge T P m hm hge]
    exact (StableProps.Basic.stablePhiK2Props S α σ hS hα hσ ι d T m hge
      (P.φ m hge) (P.hφ_fiber m hge)).1 g₁ g₂ heq
  | succ s ih =>
    intro m hm hs Y _ g₁ g₂ heq
    have hlt : m < 6 := by omega
    have hproj :
        cohomologyMap ((homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g₁)))
          (m + 1) (ι.ι (m + 1)) =
        cohomologyMap ((homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g₂)))
          (m + 1) (ι.ι (m + 1)) := by
      rw [suspE_proj_comp hσ T m hm g₁, suspE_proj_comp hσ T m hm g₂, heq]
    have hdiff := ih (m + 1) (by omega) (by omega)
      ((T.suspE m hm).comp (suspMap g₁)) ((T.suspE m hm).comp (suspMap g₂)) hproj
    rw [suspE_phiAll_comp_of_lt hσ T P m hm hlt g₁,
      suspE_phiAll_comp_of_lt hσ T P m hm hlt g₂, ← map_sub, ← map_sub] at hdiff
    exact mem_indeterminacy_of_susp hα hσ.props hm hdiff

private theorem phiAll_add_exists
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {d : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d) (P : StablePhiK2 S α σ ι d T) :
    ∀ (step m : ℕ) (hm : 1 ≤ m), 6 - m = step →
      ∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))),
        ∃ g₃ : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
              cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
          cohomologyMap g₃ (m + (d.N - 1)) (phiAll T P m hm) -
            (cohomologyMap g₁ (m + (d.N - 1)) (phiAll T P m hm) +
              cohomologyMap g₂ (m + (d.N - 1)) (phiAll T P m hm)) ∈
            indeterminacy S α d.z d.N d.hN m := by
  intro step
  induction step with
  | zero =>
    intro m hm h0 Y _ g₁ g₂
    have hge : 6 ≤ m := by omega
    obtain ⟨g₃, hg₃_proj, hg₃_phi⟩ :=
      (StableProps.Basic.stablePhiK2Props S α σ hS hα hσ ι d T m hge
        (P.φ m hge) (P.hφ_fiber m hge)).2 g₁ g₂
    refine ⟨g₃, hg₃_proj, ?_⟩
    rw [phiAll_of_ge T P m hm hge]
    exact hg₃_phi
  | succ s ih =>
    intro m hm hs Y _ g₁ g₂
    have hlt : m < 6 := by omega
    obtain ⟨g₃, hg₃_proj⟩ := T.base_add_exists m hm g₁ g₂
    refine ⟨g₃, hg₃_proj, ?_⟩
    obtain ⟨h₃', hh₃'_proj, hh₃'_phi⟩ := ih (m + 1) (by omega) (by omega)
      ((T.suspE m hm).comp (suspMap g₁)) ((T.suspE m hm).comp (suspMap g₂))
    have hh₃_eq :
        cohomologyMap ((homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g₃)))
          (m + 1) (ι.ι (m + 1)) =
        cohomologyMap ((homotopyFiberProj _ _).comp h₃') (m + 1) (ι.ι (m + 1)) := by
      rw [hh₃'_proj, suspE_proj_comp hσ T m hm g₃, suspE_proj_comp hσ T m hm g₁,
        suspE_proj_comp hσ T m hm g₂, hg₃_proj, map_add]
    have huniq := phiAll_lift_unique_mod hS hα hσ T P s (m + 1) (by omega) (by omega)
      ((T.suspE m hm).comp (suspMap g₃)) h₃' hh₃_eq
    have hsum_mem :
        cohomologyMap ((T.suspE m hm).comp (suspMap g₃)) ((m + 1) + (d.N - 1))
          (phiAll T P (m + 1) (by omega)) -
        (cohomologyMap ((T.suspE m hm).comp (suspMap g₁)) ((m + 1) + (d.N - 1))
          (phiAll T P (m + 1) (by omega)) +
         cohomologyMap ((T.suspE m hm).comp (suspMap g₂)) ((m + 1) + (d.N - 1))
          (phiAll T P (m + 1) (by omega))) ∈
        indeterminacy S α d.z d.N d.hN (m + 1) := by
      have hadd := Submodule.add_mem _ huniq hh₃'_phi
      rwa [sub_add_sub_cancel] at hadd
    rw [suspE_phiAll_comp_of_lt hσ T P m hm hlt g₃,
      suspE_phiAll_comp_of_lt hσ T P m hm hlt g₁,
      suspE_phiAll_comp_of_lt hσ T P m hm hlt g₂,
      ← map_add, ← map_add, ← map_sub, ← map_sub] at hsum_mem
    exact mem_indeterminacy_of_susp hα hσ.props hm hsum_mem

theorem universalTowerK2Exists : UniversalTowerK2Exists := by
  intro S α σ hS hα hσ ι d
  obtain ⟨T⟩ := KMap.Basic.kMapTowerK2Exists S α σ hS hα hσ ι d
  obtain ⟨P⟩ := StablePhi.Basic.stablePhiK2Exists S α σ hS hα hσ ι d T
  refine ⟨{
    univ := fun m hm => {
      kMap := T.kMap m hm
      hkMap := T.hkMap m hm
      φ := phiAll T P m hm
      hφ_fiber := phiAll_fiber hα hσ T P (6 - m) m hm rfl
    }
    lift_exists := fun m hm {_} _ u hu => T.lift_exists m hm u hu
    lift_unique_mod := fun m hm {_} _ g₁ g₂ heq =>
      phiAll_lift_unique_mod hS hα hσ T P (6 - m) m hm rfl g₁ g₂ heq
    add_exists := fun m hm {_} _ g₁ g₂ =>
      phiAll_add_exists hS hα hσ T P (6 - m) m hm rfl g₁ g₂
    susp_map := fun m hm => by
      dsimp only
      refine ⟨T.suspE m hm, T.hsuspE_proj m hm, ?_⟩
      by_cases hge : 6 ≤ m
      · rw [phiAll_of_ge T P (m + 1) (by omega) (by omega), phiAll_of_ge T P m hm hge]
        exact P.hsusp_compat m hge
      · have hlt : m < 6 := by omega
        rw [suspE_phiAll_of_lt T P m hm hlt, sub_self]
        exact Submodule.zero_mem _
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.Basic
