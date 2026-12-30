import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethIndep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.LiftUniq

/-!
# Künneth Expansion and Diagonal Vanishing (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_CUPSQ`)

Factors out Steps 6–8 of `auxStdFibCupSquareStep`: given a symmetric class
`W = (g₁' × g₁')^* W₀ ∈ H^D(CP' × CP')` whose left/right slices vanish, uses
`E₁'` connectivity, `H^{odd}(CP') = 0`, `MidDegPullbackVanishAt r`, and
`diag_eq_zero_of_sym_offdiag` to conclude `diagMap^* W = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethVanish

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
open HopfInvariantOne.Impl.Cohomology.Main (cupProduct_natural cupProduct_one)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethIndep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.LiftUniq

noncomputable section

def prodInl {X : Type} [TopologicalSpace X] (x₀ : X) : C(X, X × X) :=
  (ContinuousMap.id X).prodMk (ContinuousMap.const X x₀)

def prodInr {X : Type} [TopologicalSpace X] (x₀ : X) : C(X, X × X) :=
  (ContinuousMap.const X x₀).prodMk (ContinuousMap.id X)

private lemma basisSpan_expand {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (eL eR : M) (S : Finset ℕ) (f : ℕ → M) {w : M}
    (hw : w ∈ Submodule.span (ZMod 2) ({eL, eR} ∪ { y | ∃ a ∈ S, y = f a })) :
    ∃ (cL cR : ZMod 2) (c : ℕ → ZMod 2),
      w = cL • eL + cR • eR + ∑ a ∈ S, c a • f a := by
  refine Submodule.span_induction ?_
    ⟨0, 0, fun _ => 0, by simp only [zero_smul, Finset.sum_const_zero, add_zero]⟩
    (fun x y _ _ ⟨cL₁, cR₁, c₁, hx⟩ ⟨cL₂, cR₂, c₂, hy⟩ =>
      ⟨cL₁ + cL₂, cR₁ + cR₂, fun a => c₁ a + c₂ a, by
        rw [hx, hy]; simp only [add_smul, Finset.sum_add_distrib]; abel⟩)
    (fun r₀ x _ ⟨cL, cR, c, hx⟩ =>
      ⟨r₀ * cL, r₀ * cR, fun a => r₀ * c a, by
        rw [hx, smul_add, smul_add, Finset.smul_sum]; simp only [mul_smul]⟩) hw
  rintro y ((rfl | rfl) | ⟨a₀, ha₀, rfl⟩)
  · exact ⟨1, 0, fun _ => 0, by simp only [one_smul, zero_smul, Finset.sum_const_zero, add_zero]⟩
  · exact ⟨0, 1, fun _ => 0, by
      simp only [one_smul, zero_smul, Finset.sum_const_zero, zero_add, add_zero]⟩
  · refine ⟨0, 0, fun a => if a = a₀ then 1 else 0, ?_⟩
    simp only [zero_smul, zero_add]
    rw [Finset.sum_eq_single a₀]
    · simp only [↓reduceIte, one_smul]
    · intro a _ hne; simp only [if_neg hne, zero_smul]
    · intro h; exact absurd ha₀ h

private lemma sliceL_crossProd_zero {X : Type} [TopologicalSpace X] (x₀ : X)
    {D a b : ℕ} (hab : a + b = D) (hb : 1 ≤ b)
    (u : SingCohomology X a) (v : SingCohomology X b) :
    cohomologyMap (prodInl x₀) D (cohomologyCast hab (crossProd a b u v)) = 0 := by
  rw [cohomologyMap_cast, crossProd, cupProduct_natural, ← cohomologyMap_comp, ← cohomologyMap_comp]
  have hsnd : ContinuousMap.snd.comp (prodInl x₀) = ContinuousMap.const X x₀ := by ext x; rfl
  rw [hsnd, cohomologyMap_const_eq_zero x₀ b hb v, map_zero, map_zero]

private lemma sliceR_crossProd_zero {X : Type} [TopologicalSpace X] (x₀ : X)
    {D a b : ℕ} (hab : a + b = D) (ha : 1 ≤ a)
    (u : SingCohomology X a) (v : SingCohomology X b) :
    cohomologyMap (prodInr x₀) D (cohomologyCast hab (crossProd a b u v)) = 0 := by
  rw [cohomologyMap_cast, crossProd, cupProduct_natural, ← cohomologyMap_comp, ← cohomologyMap_comp]
  have hfst : ContinuousMap.fst.comp (prodInr x₀) = ContinuousMap.const X x₀ := by ext x; rfl
  rw [hfst, cohomologyMap_const_eq_zero x₀ a ha u, map_zero, LinearMap.zero_apply, map_zero]

/-- If `W = (g₁' × g₁')^* W₀ ∈ H^D(CP' × CP')` is symmetric and vanishes on both slices,
then `diagMap^* W = 0`. -/
theorem kunneth_diag_vanish {r : ℕ} (hr : 2 ≤ r) (hMid : MidDegPullbackVanishAt r)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveSpaceAxioms S CP)
    {p : ℕ} (hp : 2 ≤ p) (hrp : r ≤ p)
    (k₁' : C(emSpace (2 * 2 ^ p), ∀ j : Fin (r + 1), emSpace (2 * 2 ^ p + 2 ^ j.1)))
    (hk₁' : ∀ j : Fin (r + 1),
      cohomologyMap ((emProdProj (2 * 2 ^ p) r j).comp k₁') (2 * 2 ^ p + 2 ^ j.1)
        (ι.ι (2 * 2 ^ p + 2 ^ j.1)) = S.sq (2 ^ j.1) (2 * 2 ^ p) (ι.ι (2 * 2 ^ p)))
    (g₁' : C(GeomReal (singSimpSet CP.space),
      HomotopyFiber k₁' (k₁' (emBasepoint (2 * 2 ^ p)))))
    (hg₁' : cohomologyMap ((homotopyFiberProj k₁' (k₁' (emBasepoint (2 * 2 ^ p)))).comp g₁')
        (2 * 2 ^ p) (ι.ι (2 * 2 ^ p)) =
      cohomologyMap (geomRealCounit CP.space) (2 * 2 ^ p) (cupPowEven CP.y (2 ^ p)))
    (W₀ : SingCohomology
      (HomotopyFiber k₁' (k₁' (emBasepoint (2 * 2 ^ p))) ×
        HomotopyFiber k₁' (k₁' (emBasepoint (2 * 2 ^ p))))
      (4 * 2 ^ p + 2 ^ r))
    (x₀ : GeomReal (singSimpSet CP.space))
    (hW_sym : cohomologyMap (swapMap (GeomReal (singSimpSet CP.space))) (4 * 2 ^ p + 2 ^ r)
        (cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + 2 ^ r) W₀) =
      cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + 2 ^ r) W₀)
    (hW_sliceL : cohomologyMap (prodInl x₀) (4 * 2 ^ p + 2 ^ r)
        (cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + 2 ^ r) W₀) = 0)
    (hW_sliceR : cohomologyMap (prodInr x₀) (4 * 2 ^ p + 2 ^ r)
        (cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + 2 ^ r) W₀) = 0) :
    cohomologyMap (diagMap (GeomReal (singSimpSet CP.space))) (4 * 2 ^ p + 2 ^ r)
      (cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + 2 ^ r) W₀) = 0 := by
  have h2p_ge4 : 4 ≤ 2 ^ p := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hp; norm_num at this; exact this
  have h2r_le_2p : 2 ^ r ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hrp
  have h2r_ge4 : 4 ≤ 2 ^ r := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr; norm_num at this; exact this
  have h2r_half : 2 * 2 ^ (r - 1) = 2 ^ r := by
    (conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]); ring
  let m₁ := 2 * 2 ^ p
  let D := 4 * 2 ^ p + 2 ^ r
  have hm₁_ge : 8 ≤ m₁ := by dsimp only [m₁]; omega
  have hD_ge : 1 ≤ D := by dsimp only [D]; omega
  have hD_even : D % 2 = 0 := by dsimp only [D]; omega
  let CP' := GeomReal (singSimpSet CP.space)
  let qCP : C(CP', CP.space) := geomRealCounit CP.space
  let E₁' := HomotopyFiber k₁' (k₁' (emBasepoint m₁))
  let W : SingCohomology (CP' × CP') D := cohomologyMap (ContinuousMap.prodMap g₁' g₁') D W₀
  let uCP : ∀ k : ℕ, SingCohomology CP' k := fun k =>
    if hk : k % 2 = 0 then
      cohomologyCast (by omega : 2 * (k / 2) = k)
        (cohomologyMap qCP (2 * (k / 2)) (cupPowEven CP.y (k / 2)))
    else 0
  have huCP_ne : ∀ k : ℕ, k % 2 = 0 → uCP k ≠ 0 := by
    intro k hk hzero
    simp only [uCP, dif_pos hk] at hzero
    have h1 : cohomologyMap qCP (2 * (k / 2)) (cupPowEven CP.y (k / 2)) = 0 :=
      (cohomologyCast _).injective (by rw [hzero, map_zero])
    exact hCP.pow_ne_zero (k / 2) ((counit_bijective CP.space (2 * (k / 2))).1 (by rw [h1, map_zero]))
  let S_off : Finset ℕ :=
    (Finset.Icc m₁ (m₁ + 2 ^ r)).filter (fun a => a % 2 = 0 ∧ a ≠ m₁ + 2 ^ (r - 1))
  have hS_off : ∀ a ∈ S_off, 1 ≤ a ∧ a < D ∧ a ≠ D - a ∧ D - a ∈ S_off := by
    intro a ha
    simp only [S_off, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    refine ⟨by omega, by dsimp only [D, m₁] at *; omega,
      by dsimp only [D, m₁] at *; omega, ⟨⟨by dsimp only [D, m₁] at *; omega,
        by dsimp only [D, m₁] at *; omega⟩, by omega, by dsimp only [D, m₁] at *; omega⟩⟩
  let eL : SingCohomology (CP' × CP') D :=
    cohomologyCast (Nat.add_zero D) (crossProd D 0 (uCP D) (cohomologyOne CP'))
  let eR : SingCohomology (CP' × CP') D :=
    cohomologyCast (Nat.zero_add D) (crossProd 0 D (cohomologyOne CP') (uCP D))
  have hW_mem : W ∈ Submodule.span (ZMod 2) ({eL, eR} ∪ { y | ∃ a ∈ S_off, y = crossTerm D uCP a }) := by
    have hW₀_span : W₀ ∈ crossProdSpan E₁' E₁' D := by
      rw [twoStage_kunnethSpan (by omega) k₁']; exact Submodule.mem_top
    have hConn : IsNConnected (m₁ - 1) E₁' := isNConnected_twoStage (by omega) k₁'
    have hE1_van : ∀ q, 1 ≤ q → q ≤ m₁ - 1 → Subsingleton (SingCohomology E₁' q) := fun q hq1 hq2 =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic.connectedCohomologyVanishing
        (m₁ - 1) E₁' hConn q hq1 hq2
    have hMid_E1' : ∀ u : SingCohomology E₁' (m₁ + 2 ^ (r - 1)),
        cohomologyMap g₁' (m₁ + 2 ^ (r - 1)) u = 0 := by
      intro u
      have h2r1_ge2 : 2 ≤ 2 ^ (r - 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ r - 1); simpa using this
      obtain ⟨u', hu'⟩ := forgetLast_cohomology_surj (m := m₁) (r := r) (q := m₁ + 2 ^ (r - 1))
        (by omega) (by omega) (by omega) (by omega) (by dsimp only [m₁]; omega) k₁' u
      rw [← hu', ← cohomologyMap_comp]
      exact hMid S α σ hS hα hσ ι CP hCP p hp hrp (dropLastKMap (by omega) k₁')
        (dropLastKMap_spec (by omega) k₁' hk₁') ((forgetLast (by omega) k₁').comp g₁')
        (by rw [← ContinuousMap.comp_assoc, forgetLast_proj]; exact hg₁') u'
    dsimp only [W]
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hW₀_span
    rintro _ ⟨a, b, hab, u, v, rfl⟩
    rw [cohomologyMap_cast, crossProd_natural]
    by_cases hav : 1 ≤ a ∧ a ≤ m₁ - 1
    · haveI := hE1_van a hav.1 hav.2
      rw [Subsingleton.elim u 0, map_zero]
      simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
    · by_cases hbv : 1 ≤ b ∧ b ≤ m₁ - 1
      · haveI := hE1_van b hbv.1 hbv.2
        rw [Subsingleton.elim v 0, map_zero]
        simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
      · by_cases ha_odd : a % 2 = 1
        · haveI : Subsingleton (SingCohomology CP' a) := by
            rw [show a = 2 * (a / 2) + 1 by omega]; exact cp'_odd_subsingleton hCP _
          rw [Subsingleton.elim (cohomologyMap g₁' a u) 0]
          simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
        · by_cases hb_odd : b % 2 = 1
          · haveI : Subsingleton (SingCohomology CP' b) := by
              rw [show b = 2 * (b / 2) + 1 by omega]; exact cp'_odd_subsingleton hCP _
            rw [Subsingleton.elim (cohomologyMap g₁' b v) 0]
            simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
          · have hcp_dich : ∀ {k : ℕ} (hk : k % 2 = 0) (x : SingCohomology CP' k),
                x = 0 ∨ x = uCP k := by
              intro k hk x
              have h2k : 2 * (k / 2) = k := by omega
              rcases cp'_even_dichotomy hCP (k / 2) (cohomologyCast h2k.symm x) with h0 | h1
              · left; exact (cohomologyCast h2k.symm).injective (by rw [h0, map_zero])
              · right
                have := congrArg (cohomologyCast h2k) h1
                rw [cohomologyCast_trans, cohomologyCast_rfl] at this
                simpa [uCP, dif_pos hk] using this
            have hcp_zero : ∀ x : SingCohomology CP' 0, x = 0 ∨ x = cohomologyOne CP' := by
              intro x
              rcases cp'_even_dichotomy hCP 0 x with h0 | h1
              · exact Or.inl h0
              · right; rw [h1]; exact cohomologyMap_one qCP
            by_cases ha0 : a = 0
            · subst ha0
              have hbD : b = D := by omega
              subst hbD
              rcases hcp_zero (cohomologyMap g₁' 0 u) with hu0 | hu1
              · rw [hu0]; simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
              · rcases hcp_dich (by omega) (cohomologyMap g₁' D v) with hv0 | hv1
                · rw [hv0]; simp only [crossProd, map_zero, Submodule.zero_mem]
                · rw [hu1, hv1]; exact Submodule.subset_span (Set.mem_union_left _ (Or.inr rfl))
            · by_cases hb0 : b = 0
              · subst hb0
                have haD : a = D := by omega
                subst haD
                rcases hcp_dich (by omega) (cohomologyMap g₁' D u) with hu0 | hu1
                · rw [hu0]; simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
                · rcases hcp_zero (cohomologyMap g₁' 0 v) with hv0 | hv1
                  · rw [hv0]; simp only [crossProd, map_zero, Submodule.zero_mem]
                  · rw [hu1, hv1]; exact Submodule.subset_span (Set.mem_union_left _ (Or.inl rfl))
              · by_cases hamid : a = m₁ + 2 ^ (r - 1)
                · subst hamid; rw [hMid_E1' u]
                  simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
                · have ha_mem : a ∈ S_off := by
                    simp only [S_off, Finset.mem_filter, Finset.mem_Icc]
                    exact ⟨⟨by omega, by dsimp only [D, m₁] at *; omega⟩, by omega, hamid⟩
                  have hb_eq : b = D - a := by omega
                  subst hb_eq
                  rcases hcp_dich (by omega) (cohomologyMap g₁' a u) with hu0 | hu1
                  · rw [hu0]; simp only [crossProd, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
                  · rcases hcp_dich (by omega) (cohomologyMap g₁' (D - a) v) with hv0 | hv1
                    · rw [hv0]; simp only [crossProd, map_zero, Submodule.zero_mem]
                    · rw [hu1, hv1]
                      have hle : a ≤ D := le_of_lt (hS_off a ha_mem).2.1
                      exact Submodule.subset_span (Set.mem_union_right _ ⟨a, ha_mem, by
                        simp only [crossTerm, dif_pos hle]; rfl⟩)
  obtain ⟨cL, cR, c, hW_eq⟩ := basisSpan_expand eL eR S_off (crossTerm D uCP) hW_mem
  have hcL : cL = 0 := by
    have h1 : cohomologyMap (prodInl x₀) D W = 0 := hW_sliceL
    rw [hW_eq, map_add, map_add, map_smul, map_smul, map_sum] at h1
    have hR0 : cohomologyMap (prodInl x₀) D eR = 0 :=
      sliceL_crossProd_zero x₀ (Nat.zero_add D) hD_ge _ _
    have hS0 : (∑ a ∈ S_off, cohomologyMap (prodInl x₀) D (c a • crossTerm D uCP a)) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hle : a ≤ D := le_of_lt (hS_off a ha).2.1
        simp only [crossTerm, dif_pos hle, map_smul]
        rw [sliceL_crossProd_zero x₀ _ (by have := (hS_off a ha).2.1; omega), smul_zero]
    have hL1 : cohomologyMap (prodInl x₀) D eL = uCP D := by
      dsimp only [eL]
      rw [cohomologyMap_cast, crossProd, cupProduct_natural, ← cohomologyMap_comp, ← cohomologyMap_comp]
      have hfst : ContinuousMap.fst.comp (prodInl x₀) = ContinuousMap.id CP' := by ext x; rfl
      have hsnd : ContinuousMap.snd.comp (prodInl x₀) = ContinuousMap.const CP' x₀ := by ext x; rfl
      rw [hfst, hsnd, cohomologyMap_id, cohomologyMap_one, (cupProduct_one CP' D (uCP D)).2]
      rfl
    rw [hL1, hR0, hS0, smul_zero, add_zero, add_zero] at h1
    fin_cases cL
    · rfl
    · simp only [Fin.mk_one, one_smul] at h1; exact absurd h1 (huCP_ne D hD_even)
  have hcR : cR = 0 := by
    have h1 : cohomologyMap (prodInr x₀) D W = 0 := hW_sliceR
    rw [hW_eq, hcL, zero_smul, zero_add, map_add, map_smul, map_sum] at h1
    have hS0 : (∑ a ∈ S_off, cohomologyMap (prodInr x₀) D (c a • crossTerm D uCP a)) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hle : a ≤ D := le_of_lt (hS_off a ha).2.1
        simp only [crossTerm, dif_pos hle, map_smul]
        rw [sliceR_crossProd_zero x₀ _ (hS_off a ha).1, smul_zero]
    have hR1 : cohomologyMap (prodInr x₀) D eR = uCP D := by
      dsimp only [eR]
      rw [cohomologyMap_cast, crossProd, cupProduct_natural, ← cohomologyMap_comp, ← cohomologyMap_comp]
      have hfst : ContinuousMap.fst.comp (prodInr x₀) = ContinuousMap.const CP' x₀ := by ext x; rfl
      have hsnd : ContinuousMap.snd.comp (prodInr x₀) = ContinuousMap.id CP' := by ext x; rfl
      rw [hfst, hsnd, cohomologyMap_id, cohomologyMap_one, (cupProduct_one CP' D (uCP D)).1,
        cohomologyCast_trans, cohomologyCast_rfl]
    rw [hR1, hS0, add_zero] at h1
    fin_cases cR
    · rfl
    · simp only [Fin.mk_one, one_smul] at h1; exact absurd h1 (huCP_ne D hD_even)
  have hW_off : W = ∑ a ∈ S_off, c a • crossTerm D uCP a := by
    rw [hW_eq, hcL, hcR, zero_smul, zero_smul, zero_add, zero_add]
  exact diag_eq_zero_of_sym_offdiag D S_off hS_off uCP
    (fun a ha => huCP_ne a (Finset.mem_filter.mp ha).2.1) c W hW_off hW_sym

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethVanish
