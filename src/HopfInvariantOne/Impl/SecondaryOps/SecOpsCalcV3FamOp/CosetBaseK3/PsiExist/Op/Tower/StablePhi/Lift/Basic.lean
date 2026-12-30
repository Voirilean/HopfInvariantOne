import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.ConeTrans

/-!
# Stable-Range Serre Fiber Lifting for `k = 2` Standard Cycles (`StableSerreLiftK2`)

Proves `HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit.StableSerreLiftK2` directly
without invoking a Serre spectral sequence:
1. Forms the total relation class `U ∈ H^{m + d₂.N}(K; ℤ₂)` on the product space
   `K = ∏_{r ≤ d₂.J} K(ℤ₂, m + 2^r)` and lifts it uniquely to `U_rel ∈ H^{m + d₂.N}(K, {b₀}; ℤ₂)`.
2. Verifies `(evalLoop K b₀)^* U = σ.susp w` (where `w` is the target fiber class) using
   naturality of the Steenrod action and `susp_act`.
3. Verifies `k^* U = 0` on `B = emSpace m` using `T.hkMap`, `d₂.hcut`, and `d₂.hrel`, hence
   `k^* U_rel = 0` in `H^{m + d₂.N}(B, {x₀}; ℤ₂)`.
4. Pulls back the exact path-fibration transgression identity `connectingMap_pathSpace_eq_pathEval`
   along the canonical map `(E, F) → (P_{b₀} K, Ω_{b₀, b₀} K)` to conclude `δ(fiberToLoop^* w) = 0`
   in `H^{m + d₂.N}(E, F; ℤ₂)`.
5. Applies exactness of the pair sequence `range(i^*) = ker(δ)` (`PairLES.range_pullback_eq_ker_connectingMap`)
   to obtain `φ ∈ H^{m + (d₂.N - 1)}(E; ℤ₂)` restricting to `w` on the homotopy fiber.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift

noncomputable section

private lemma pow_le_N_of_fin {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₂ : StdCycle S α 2) (r : Fin (d₂.J + 1)) : 2 ^ r.1 ≤ d₂.N := by
  have hle : r.1 ≤ 2 := by
    have hr := Nat.lt_succ_iff.mp r.2
    have hJk := d₂.hJk
    omega
  have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
  have hNk := d₂.hNk
  omega

/-- Adams §§3.3–3.6: stable-range fiber lifting of the `k = 2` cycle class on `E_m` (`m ≥ 6`). -/
theorem stableSerreLiftK2 : StableSerreLiftK2 := by
  intro S α σ _hS hα hσ ι d₂ T m hm
  have hm1 : 1 ≤ m := by omega
  have hN_eq : d₂.N = 5 := by have := d₂.hNk; norm_num at this; omega
  have hdeg : m + d₂.N = (m + (d₂.N - 1)) + 1 := by omega
  let q : ℕ := m + (d₂.N - 1)
  have hq1 : 1 ≤ q := by omega
  let B := emSpace m
  let x₀ : B := emBasepoint m
  let K := ∀ r : Fin (d₂.J + 1), emSpace (m + 2 ^ r.1)
  let k : C(B, K) := T.kMap m hm1
  let b₀ : K := k x₀
  let E := HomotopyFiber k b₀
  let p : C(E, B) := homotopyFiberProj k b₀
  let F : Set E := p ⁻¹' ({x₀} : Set B)
  let w : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) q :=
    ∑ r : Fin (d₂.J + 1),
      coefActLow S α d₂.z d₂.N d₂.hN m r.1 (pow_le_N_of_fin d₂ r)
        (loopClass S σ ι m d₂.J hm1 b₀ r)
  -- Step 1: Build the total relation class U ∈ H^{q+1}(K; ℤ₂) and its relative lift U_rel
  let U : SingCohomology K (q + 1) :=
    cohomologyCast hdeg
      (∑ r : Fin (d₂.J + 1),
        coefActHigh S α d₂.z d₂.N d₂.hN m r.1 (pow_le_N_of_fin d₂ r)
          (cohomologyMap (emProdProj m d₂.J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))
  obtain ⟨U_rel, hU_rel⟩ := (relToAbsMap_singleton_bijective b₀ q hq1).2 U
  -- Step 2: Verify (evalLoop K b₀)^* U = σ.susp q hq1 w
  have hU_eval : cohomologyMap (evalLoop K b₀) (q + 1)
      (relToAbsMap K ({b₀} : Set K) (q + 1) U_rel) = σ.susp q hq1 w := by
    rw [hU_rel]
    dsimp only [U, w]
    rw [cohomologyMap_cast, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr := pow_le_N_of_fin d₂ r
    have hpow_pos : 0 < 2 ^ r.1 := Nat.two_pow_pos r.1
    have h1 : 1 ≤ m + 2 ^ r.1 - 1 := by omega
    -- Compute LHS term: cohomologyCast hdeg ((evalLoop)^* (coefActHigh ...))
    unfold coefActHigh coefActLow
    rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
    rw [susp_cohomologyCast σ (by omega : (m + 2 ^ r.1 - 1) + (d₂.N - 2 ^ r.1) = q) (by omega)]
    -- Relate (evalLoop)^* ((emProdProj)^* ι) to σ.susp (loopClass r)
    have hloop : cohomologyMap (evalLoop K b₀) (m + 2 ^ r.1)
        (cohomologyMap (emProdProj m d₂.J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) =
        cohomologyCast (by omega : (m + 2 ^ r.1 - 1) + 1 = m + 2 ^ r.1)
          (σ.susp (m + 2 ^ r.1 - 1) h1 (loopClass S σ ι m d₂.J hm1 b₀ r)) := by
      unfold loopClass
      rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      rfl
    rw [hloop, act_cohomologyCast α (d₂.N - 2 ^ r.1) ⟨d₂.z r.1, (d₂.hN r.1).2⟩
      (by omega : (m + 2 ^ r.1 - 1) + 1 = m + 2 ^ r.1), cohomologyCast_comp]
    have hs := susp_act hα hσ.props (d₂.N - 2 ^ r.1) ⟨d₂.z r.1, (d₂.hN r.1).2⟩
      (m + 2 ^ r.1 - 1) h1 (loopClass S σ ι m d₂.J hm1 b₀ r)
    rw [← hs, cohomologyCast_comp]
  -- Step 3: Verify k^* U = 0 using T.hkMap, d₂.hcut, and d₂.hrel
  have hU_k : cohomologyMap k (q + 1) U = 0 := by
    dsimp only [U]
    rw [cohomologyMap_cast, map_sum]
    have hsum_zero :
        ∑ r : Fin (d₂.J + 1),
          cohomologyMap k (m + d₂.N)
            (coefActHigh S α d₂.z d₂.N d₂.hN m r.1 (pow_le_N_of_fin d₂ r)
              (cohomologyMap (emProdProj m d₂.J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))) = 0 := by
      have hterm : ∀ r : Fin (d₂.J + 1),
          cohomologyMap k (m + d₂.N)
            (coefActHigh S α d₂.z d₂.N d₂.hN m r.1 (pow_le_N_of_fin d₂ r)
              (cohomologyMap (emProdProj m d₂.J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))) =
          relTerm S α d₂.z d₂.N d₂.hN m r.1 (ι.ι m) := by
        intro r
        have hr := pow_le_N_of_fin d₂ r
        unfold relTerm
        rw [dif_pos hr]
        unfold coefActHigh
        rw [cohomologyMap_cast, ← hα.act_natural]
        rw [show cohomologyMap k (m + 2 ^ r.1)
            (cohomologyMap (emProdProj m d₂.J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) =
            cohomologyMap ((emProdProj m d₂.J r).comp k) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) from by
          rw [cohomologyMap_comp, LinearMap.comp_apply]]
        rw [T.hkMap m hm1 r]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun r => relTerm S α d₂.z d₂.N d₂.hN m r (ι.ι m))]
      have hsub : d₂.z.support ⊆ Finset.range (d₂.J + 1) := by
        intro r hr
        rw [Finset.mem_range]
        by_contra hlt
        have hgt : d₂.J < r := by omega
        exact (Finsupp.mem_support_iff.mp hr) (d₂.hcut r hgt)
      rw [← Finset.sum_subset hsub]
      · exact d₂.hrel m (ι.ι m)
      · intro r _ hr_not
        have hz0 : d₂.z r = 0 := Finsupp.not_mem_support_iff.mp hr_not
        unfold relTerm
        split_ifs with hle
        · unfold coefActHigh
          have hzero_elem : (⟨d₂.z r, (d₂.hN r).2⟩ : ↥(steenrodDegreePiece (d₂.N - 2 ^ r))) = 0 :=
            Subtype.ext hz0
          rw [hzero_elem, act_zero_elem hα, map_zero]
        · rfl
    rw [hsum_zero, map_zero]
  -- Deduce relCohomologyMap k _ (q + 1) U_rel = 0
  have hk_maps : Set.MapsTo k ({x₀} : Set B) ({b₀} : Set K) := by
    intro x hx; rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]
  have hU_k_rel : relCohomologyMap k hk_maps (q + 1) U_rel = 0 := by
    apply (relToAbsMap_singleton_bijective x₀ q hq1).1
    rw [relToAbsMap_natural, hU_rel, hU_k, map_zero]
  -- Step 4: Pull back connectingMap_pathSpace_eq_pathEval along qE : (E, F) → (P_{b₀} K, Ω_{b₀, b₀} K)
  let qE : C(E, PathSpace K b₀) :=
    { toFun := fun e => ⟨e.1.2, e.2.1⟩
      continuous_toFun :=
        (continuous_snd.comp continuous_subtype_val).subtype_mk _ }
  have hqE_maps : Set.MapsTo qE F (PathFiber K b₀ b₀) := by
    intro e he
    have he' : e.1.1 = x₀ := he
    change e.1.2 1 = k x₀
    rw [e.2.2, he']
  have hp_maps : Set.MapsTo p F ({x₀} : Set B) := fun _ he => he
  have hcomm_p : (pathEval K b₀).comp qE = k.comp p :=
    ContinuousMap.ext fun e => e.2.2
  let fiberToLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) :=
    (⟨pathFiberToLoop K b₀, (pathFiberToLoop K b₀).continuous⟩ :
      C(PathFiber K b₀ b₀, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀)).comp
        (restrictPair qE hqE_maps)
  have htrans := connectingMap_pathSpace_eq_pathEval hσ b₀ q hq1 w U_rel hU_eval
  have hdelta_zero : connectingMap E F q (cohomologyMap fiberToLoop q w) = 0 := by
    have h1 := congrArg (relCohomologyMap qE hqE_maps (q + 1)) htrans
    rw [connectingMap_natural] at h1
    have h2 : cohomologyMap fiberToLoop q w =
        cohomologyMap (restrictPair qE hqE_maps) q
          (cohomologyMap (⟨pathFiberToLoop K b₀, (pathFiberToLoop K b₀).continuous⟩ :
            C(PathFiber K b₀ b₀, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) q w) := by
      dsimp only [fiberToLoop]
      rw [cohomologyMap_comp, LinearMap.comp_apply]
    change connectingMap E F q
        (cohomologyMap (restrictPair qE hqE_maps) q
          (cohomologyMap (⟨pathFiberToLoop K b₀, (pathFiberToLoop K b₀).continuous⟩ :
            C(PathFiber K b₀ b₀, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀)) q w)) =
      relCohomologyMap qE hqE_maps (q + 1)
        (relCohomologyMap (pathEval K b₀) (pathEval_mapsTo K b₀ b₀) (q + 1) U_rel) at h1
    have hcongr : relCohomologyMap ((pathEval K b₀).comp qE)
        (fun e he => pathEval_mapsTo K b₀ b₀ (hqE_maps he)) (q + 1) =
        relCohomologyMap (k.comp p)
          (fun e he => hk_maps (hp_maps he)) (q + 1) :=
      (fun {f g : C(E, K)} (h : f = g)
        (hf : Set.MapsTo f F ({b₀} : Set K)) (hg : Set.MapsTo g F ({b₀} : Set K)) =>
        show relCohomologyMap f hf (q + 1) = relCohomologyMap g hg (q + 1) from by
          cases h; rfl) hcomm_p _ _
    rw [h2, h1, ← LinearMap.comp_apply, ← relCohomologyMap_comp, hcongr,
      relCohomologyMap_comp k hk_maps p hp_maps, LinearMap.comp_apply, hU_k_rel, map_zero]
  -- Step 5: Exactness of the pair sequence for (E, F) yields φ ∈ H^q(E; ℤ₂)
  have hmem : cohomologyMap fiberToLoop q w ∈
      LinearMap.range (cohomologyMap (subtypeIncl F) q) := by
    rw [range_pullback_eq_ker_connectingMap, LinearMap.mem_ker]
    exact hdelta_zero
  obtain ⟨φ, hφ⟩ := hmem
  let loopToFiber : C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀, ↥F) :=
    { toFun := fun γ => ⟨homotopyFiberIncl k x₀ γ, rfl⟩
      continuous_toFun := (homotopyFiberIncl k x₀).continuous.subtype_mk _ }
  have hfl : fiberToLoop.comp loopToFiber =
      ContinuousMap.id (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) := by
    ext γ; rfl
  have hincl : (subtypeIncl F).comp loopToFiber = homotopyFiberIncl k x₀ := by
    ext γ; rfl
  refine ⟨φ, ?_⟩
  have hres := congrArg (cohomologyMap loopToFiber q) hφ
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp, ← cohomologyMap_comp,
    hincl, hfl, cohomologyMap_id, LinearMap.id_apply] at hres
  exact hres

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.Basic
