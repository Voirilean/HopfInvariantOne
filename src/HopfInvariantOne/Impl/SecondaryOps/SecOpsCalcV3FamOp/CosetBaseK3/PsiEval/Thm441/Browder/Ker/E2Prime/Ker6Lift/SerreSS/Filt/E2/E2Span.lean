import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.E2SpanAux

/-!
# `E_2^{m, n}` Tensor Spanning for `emPathPullbackDGA φ`

Proves `pullbackE2_span`: every element of `filtPage (emPathPullbackDGA φ) 2 m n` lies in the
`ZMod 2`-linear span of products `e2Mul (pullbackE2Base φ m b) (pullbackE2Fiber φ hφ0 n f)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

set_option maxHeartbeats 800000 in
/-- `E_2^{m, n}` is spanned over `ZMod 2` by products of base-edge and fiber-edge classes. -/
theorem pullbackE2_span (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m)
    (m n : ℕ) (x : filtPage (emPathPullbackDGA φ) 2 m n) :
    x ∈ Submodule.span (ZMod 2)
      { z | ∃ (b : SingCohomology (emSpace 2) m) (f : SingCohomology (emSpace 2) n),
        z = filtPageCast (emPathPullbackDGA φ) (Nat.add_zero m) (Nat.zero_add n)
          (e2Mul (emPathPullbackDGA φ) m 0 0 n (pullbackE2Base φ m b) (pullbackE2Fiber φ hφ0 n f)) } := by
  cases m with
  | zero => exact pullbackE2_span_zero φ hφ0 n x
  | succ p' =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hmn : (p' + 1) + n = p' + n + 1 := by omega
    let w : SimpCochain (emPathPullbackSimp φ) (p' + n + 1) := simpCochainCast hmn z.1
    have hw_filt : w ∈ skelFilt (emPathPullbackProj φ) (p' + 1) (p' + n + 1) := by
      have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) hmn z.2.1
      rwa [cochainCastDGA_eq_simpCochainCast] at h1
    have hdw_filt : simpCoboundary (emPathPullbackSimp φ) (p' + n + 1) w ∈
        skelFilt (emPathPullbackProj φ) (p' + 3) (p' + n + 2) := by
      have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) (congrArg (· + 1) hmn) z.2.2
      rw [cochainCastDGA_eq_simpCochainCast] at h1
      simpa only [w, simpCoboundary_cast] using h1
    haveI : Finite (SimpCohomology (emSimpSet 2) n) := finite_simpCohomology_em2 n
    haveI : Fintype (SimpCohomology (emSimpSet 2) n) := Fintype.ofFinite _
    haveI : Module.Finite (ZMod 2) (SimpCohomology (emSimpSet 2) n) :=
      ⟨⟨Finset.univ, Submodule.eq_top_iff'.mpr fun u => Submodule.subset_span (Finset.mem_univ u)⟩⟩
    let B := Module.finBasis (ZMod 2) (SimpCohomology (emSimpSet 2) n)
    let d := Module.finrank (ZMod 2) (SimpCohomology (emSimpSet 2) n)
    let f_bas : Fin d → SingCohomology (emSpace 2) n := fun i =>
      (geomRealUnitCohomEquiv (emSimpSet 2) n).symm (B i)
    have hy_ex : ∀ i : Fin d, ∃ y : filtZ (emPathPullbackDGA φ) 2 0 n,
        mkFiltPage (emPathPullbackDGA φ) 2 0 n y = pullbackE2Fiber φ hφ0 n (f_bas i) :=
      fun i => Submodule.Quotient.mk_surjective _ (pullbackE2Fiber φ hφ0 n (f_bas i))
    let y_bas : Fin d → filtZ (emPathPullbackDGA φ) 2 0 n := fun i => (hy_ex i).choose
    have hy_eq : ∀ i : Fin d, mkFiltPage (emPathPullbackDGA φ) 2 0 n (y_bas i) =
        pullbackE2Fiber φ hφ0 n (f_bas i) := fun i => (hy_ex i).choose_spec
    have hy_fib : ∀ i : Fin d,
        simpToCohomologyClass (emSimpSet 2) n (fiberRestrictCocycle φ hφ0 n (y_bas i)) = B i := fun i => by
      have h1 := congrArg (e2FiberToSimp φ hφ0 n) (hy_eq i)
      have h2 : e2FiberToSimp φ hφ0 n (pullbackE2Fiber φ hφ0 n (f_bas i)) =
          (geomRealUnitCohomEquiv (emSimpSet 2) n) ((geomRealUnitCohomEquiv (emSimpSet 2) n).symm (B i)) :=
        (LinearEquiv.ofBijective (e2FiberToSimp φ hφ0 n) (e2FiberToSimp_bijective φ hφ0 n)).apply_symm_apply _
      rw [h2, (geomRealUnitCohomEquiv (emSimpSet 2) n).apply_symm_apply] at h1
      exact h1
    have hlin_fib : ∀ (r : Fin d → ZMod 2)
        (hker : simpCoboundary (emSimpSet 2) n
          (∑ i : Fin d, r i • (fiberRestrictCocycle φ hφ0 n (y_bas i)).1) = 0),
        simpToCohomologyClass (emSimpSet 2) n
          ⟨∑ i : Fin d, r i • (fiberRestrictCocycle φ hφ0 n (y_bas i)).1, hker⟩ =
        ∑ i : Fin d, r i • B i := fun r hker => by
      have hkeq : (⟨∑ i : Fin d, r i • (fiberRestrictCocycle φ hφ0 n (y_bas i)).1, hker⟩ :
          LinearMap.ker (simpCoboundary (emSimpSet 2) n)) =
          ∑ i : Fin d, r i • fiberRestrictCocycle φ hφ0 n (y_bas i) :=
        Subtype.ext (by simp [Submodule.coe_sum])
      rw [hkeq, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hy_fib i]
    have hdecomp : ∀ β : (emSimpSet 2).obj (p' + 1),
        ∃ (c : SimpCochain (emSimpSet 2) n)
          (η0 : SimpCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + n)),
          simpCoboundary (emSimpSet 2) n c = 0 ∧
          IsRelCochain (p' + 1) (emSimpSet 2) (p' + n) η0 ∧
          simpCochainPullback (trivMap φ (p' + 1) β) (p' + n + 1) w =
            simpCochainCast hmn
              (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) n
                (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
                (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) n c)) +
            simpCoboundary (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + n) η0 := by
      intro β
      apply relKunneth_decomp p' n (emSimpSet 2)
      · exact isRelCochain_pullback_trivMap φ β w hw_filt
      · rw [simpCoboundary_pullback]; funext ⟨α, f⟩; exact hdw_filt _ ⟨p' + 1, α, β, by omega, rfl⟩
    let c_fn := fun β => (hdecomp β).choose
    let η0_fn := fun β => (hdecomp β).choose_spec.choose
    have hc_fn := fun β => (hdecomp β).choose_spec.choose_spec.1
    have hη0_fn := fun β => (hdecomp β).choose_spec.choose_spec.2.1
    have hweq_fn := fun β => (hdecomp β).choose_spec.choose_spec.2.2
    let a : Fin d → NormSimpCochain (emSimpSet 2) (p' + 1) := fun i =>
      ⟨fun β => if IsDegenerate (emSimpSet 2) β then 0 else
          B.repr (simpToCohomologyClass (emSimpSet 2) n ⟨c_fn β, hc_fn β⟩) i,
       fun β hβ => by simp [hβ]⟩
    have hη_ex : ∀ (β : (emSimpSet 2).obj (p' + 1)) (_ : ¬ IsDegenerate (emSimpSet 2) β),
        ∃ ηβ : SimpCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + n),
          IsRelCochain (p' + 1) (emSimpSet 2) (p' + n) ηβ ∧
          simpCochainPullback (trivMap φ (p' + 1) β) (p' + n + 1) w =
            (∑ i : Fin d, (a i).1 β • simpCochainCast hmn
              (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) n
                (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
                (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) n
                  (fiberRestrictCocycle φ hφ0 n (y_bas i)).1))) +
            simpCoboundary (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + n) ηβ := by
      intro β hβ
      have hker_sum : simpCoboundary (emSimpSet 2) n
          (∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 n (y_bas i)).1) = 0 := by
        rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by
          rw [map_smul, (fiberRestrictCocycle φ hφ0 n (y_bas i)).2, smul_zero]
      have hclass : simpToCohomologyClass (emSimpSet 2) n ⟨c_fn β, hc_fn β⟩ =
          simpToCohomologyClass (emSimpSet 2) n
            ⟨∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 n (y_bas i)).1, hker_sum⟩ := by
        rw [hlin_fib _ hker_sum]
        simpa [a, hβ] using (B.sum_repr (simpToCohomologyClass (emSimpSet 2) n ⟨c_fn β, hc_fn β⟩)).symm
      have hcup_sum :
          simpCochainCast hmn
            (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) n
              (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
              (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) n
                (∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 n (y_bas i)).1))) =
          ∑ i : Fin d, (a i).1 β • simpCochainCast hmn
            (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) n
              (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
              (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) n
                (fiberRestrictCocycle φ hφ0 n (y_bas i)).1)) := by
        simp only [map_sum, map_smul]
      cases n with
      | zero =>
        have hceq : (hdecomp β).choose = ∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 0 (y_bas i)).1 :=
          congrArg Subtype.val hclass
        refine ⟨η0_fn β, hη0_fn β, ?_⟩
        rw [hweq_fn β]; congr 1; rw [hceq, hcup_sum]
      | succ n' =>
        have hker_add : simpCoboundary (emSimpSet 2) (n' + 1)
            (c_fn β + ∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 (n' + 1) (y_bas i)).1) = 0 := by
          rw [map_add, hc_fn β, zero_add, hker_sum]
        have hq0 : Submodule.Quotient.mk (p := LinearMap.range (simpCoboundaryToKer (emSimpSet 2) n'))
            ⟨c_fn β + ∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 (n' + 1) (y_bas i)).1, hker_add⟩ = 0 := by
          have hsub : (⟨c_fn β, hc_fn β⟩ : LinearMap.ker (simpCoboundary (emSimpSet 2) (n' + 1))) -
              ⟨∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 (n' + 1) (y_bas i)).1, hker_sum⟩ =
              ⟨c_fn β + ∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 (n' + 1) (y_bas i)).1, hker_add⟩ := by
            apply Subtype.ext; funext s; change c_fn β s - _ = c_fn β s + _; rw [sub_eq_add_neg, CharTwo.neg_eq]
          rw [← hsub, Submodule.Quotient.mk_sub, sub_eq_zero]; exact hclass
        obtain ⟨bβ, hbβ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq0
        have hbβ' : simpCoboundary (emSimpSet 2) n' bβ =
            c_fn β + ∑ i : Fin d, (a i).1 β • (fiberRestrictCocycle φ hφ0 (n' + 1) (y_bas i)).1 :=
          congrArg Subtype.val hbβ
        let corr := simpCochainCast (by omega : (p' + 1) + n' = p' + (n' + 1))
          (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) n'
            (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
            (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) n' bβ))
        refine ⟨η0_fn β + corr, fun α f hns => by
            change (hdecomp β).choose_spec.choose (α, f) + corr (α, f) = 0
            rw [hη0_fn β α f hns, zero_add]; exact isRelCochain_cup_delta p' n' (emSimpSet 2) bβ α f hns, ?_⟩
        have hdcorr : simpCoboundary (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + (n' + 1)) corr =
            simpCochainCast hmn
              (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (n' + 1)
                (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
                (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) (n' + 1)
                  (simpCoboundary (emSimpSet 2) n' bβ))) := by
          rw [simpCoboundary_cast, simpCoboundary_simpCupCochain, simpCoboundary_pullback,
            deltaIdSimp_cocycle, map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_add,
            simpCoboundary_pullback]
          funext s; simp [simpCochainCast]
        rw [map_add, hdcorr, hbβ', map_add, map_add, map_add, hcup_sum, hweq_fn β]
        have hz2' : ∀ (u v r : ZMod 2), u + v = r + (v + (u + r)) := by decide
        funext s; exact hz2' _ _ _
    let η : SimpCochain (emPathPullbackSimp φ) (p' + n) :=
      glueRelCochain φ p' (p' + n) (fun β hβ => (hη_ex β hβ).choose)
    have hη_filt : η ∈ skelFilt (emPathPullbackProj φ) (p' + 1) (p' + n) :=
      glueRelCochain_mem_filt φ p' (p' + n) _
    let sumTerms : SimpCochain (emPathPullbackSimp φ) (p' + n + 1) :=
      ∑ i : Fin d, simpCochainCast hmn
        (simpCup (emPathPullbackSimp φ) (p' + 1) n
          (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
          (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1))
    let w' : SimpCochain (emPathPullbackSimp φ) (p' + n + 1) :=
      w + sumTerms + simpCoboundary (emPathPullbackSimp φ) (p' + n) η
    have hw'_filt : w' ∈ skelFilt (emPathPullbackProj φ) (p' + 2) (p' + n + 1) := by
      intro σ hσ
      by_cases hsk : InSkel (emSimpSet 2) p' σ.1.1
      · change w σ + sumTerms σ + simpCoboundary (emPathPullbackSimp φ) (p' + n) η σ = 0
        have hs0 : sumTerms σ = 0 := by
          have hmem : sumTerms ∈ skelFilt (emPathPullbackProj φ) (p' + 1) (p' + n + 1) :=
            Submodule.sum_mem _ fun i _ => by
              have h1 := (emPathPullbackDGA φ).mul_filt (p' + 1) 0 (p' + 1) n
                (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
                (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1)
                (normCochain_pullback_mem_filt φ (a i)) trivial
              have h2 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) hmn h1
              rwa [cochainCastDGA_eq_simpCochainCast] at h2
          exact hmem σ hsk
        have hdη0 : simpCoboundary (emPathPullbackSimp φ) (p' + n) η σ = 0 :=
          (emPathPullbackDGA φ).d_filt (p' + 1) (p' + n) η hη_filt σ hsk
        rw [hw_filt σ hsk, hs0, hdη0, add_zero, add_zero]
      · obtain ⟨α, β, _, hβ, hEq⟩ := ez_exists_surj_nondeg (emSimpSet 2) σ.1.1 hσ hsk
        obtain ⟨f, hf, _⟩ := trivMap_fiber_unique φ β α σ hEq.symm
        rw [← hf]
        change simpCochainPullback (trivMap φ (p' + 1) β) (p' + n + 1) w' (α, f) = 0
        have hpull : simpCochainPullback (trivMap φ (p' + 1) β) (p' + n + 1) w' = 0 := by
          simp only [w', map_add, sumTerms, map_sum, ← simpCoboundary_pullback, η,
            pullback_trivMap_glueRelCochain φ p' (p' + n) _ (fun β' hβ' => (hη_ex β' hβ').choose_spec.1) β hβ]
          have hcup_i : ∀ i : Fin d,
              simpCochainPullback (trivMap φ (p' + 1) β) (p' + n + 1)
                (simpCochainCast hmn (simpCup (emPathPullbackSimp φ) (p' + 1) n
                  (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
                  (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1))) =
              (a i).1 β • simpCochainCast hmn
                (simpCupCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) n
                  (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) (emSimpSet 2)) (p' + 1) (deltaIdSimp (p' + 1)))
                  (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) (emSimpSet 2)) n
                    (fiberRestrictCocycle φ hφ0 n (y_bas i)).1)) := fun i =>
            pullback_trivMap_cup φ hφ0 p' n β (a i) _
          simp only [hcup_i]
          have hcancel : ∀ {x y z : SimpCochain (simpProd (stdSimp (p' + 1)) (emSimpSet 2)) (p' + n + 1)},
              x = y + z → x + y + z = 0 := by
            intro x y z h; rw [h]; funext s
            exact (by decide : ∀ u v : ZMod 2, (u + v) + u + v = 0) (y s) (z s)
          exact hcancel (hη_ex β hβ).choose_spec.2
        rw [hpull]; rfl
    have ha_coc : ∀ i : Fin d, normSimpCoboundary (emSimpSet 2) (p' + 1) (a i) = 0 := by
      let w'' : SimpCochain (emPathPullbackSimp φ) ((p' + 1) + n) := simpCochainCast hmn.symm w'
      have hw''_filt : w'' ∈ skelFilt (emPathPullbackProj φ) (p' + 2) ((p' + 1) + n) := by
        have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) hmn.symm hw'_filt
        rwa [cochainCastDGA_eq_simpCochainCast] at h1
      have hpoint : ∀ (γ : (emSimpSet 2).obj (p' + 2)) (i : Fin d),
          (normSimpCoboundary (emSimpSet 2) (p' + 1) (a i)).1 γ = 0 := by
        intro γ
        by_cases hγ : IsDegenerate (emSimpSet 2) γ
        · intro i; exact (normSimpCoboundary (emSimpSet 2) (p' + 1) (a i)).2 γ hγ
        · have hpull_dw' : simpCoboundary (simpProd (stdSimp (p' + 2)) (emSimpSet 2)) ((p' + 1) + n)
              (simpCochainPullback (trivMap φ (p' + 2) γ) ((p' + 1) + n) w'') =
            simpCochainCast (by omega : (p' + 2) + n = (p' + 1) + n + 1)
              (simpCupCochain (simpProd (stdSimp (p' + 2)) (emSimpSet 2)) (p' + 2) n
                (simpCochainPullback (simpProdFst (stdSimp (p' + 2)) (emSimpSet 2)) (p' + 2) (deltaIdSimp (p' + 2)))
                (simpCochainPullback (simpProdSnd (stdSimp (p' + 2)) (emSimpSet 2)) n
                  (∑ i : Fin d, (normSimpCoboundary (emSimpSet 2) (p' + 1) (a i)).1 γ •
                    (fiberRestrictCocycle φ hφ0 n (y_bas i)).1))) := by
            rw [simpCoboundary_pullback]
            have hdw''_eq : simpCoboundary (emPathPullbackSimp φ) ((p' + 1) + n) w'' =
                simpCochainCast (congrArg (· + 1) hmn.symm)
                  (simpCoboundary (emPathPullbackSimp φ) (p' + n + 1) w) +
                ∑ i : Fin d, simpCoboundary (emPathPullbackSimp φ) ((p' + 1) + n)
                  (simpCup (emPathPullbackSimp φ) (p' + 1) n
                    (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
                    (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1)) := by
              have hdd : simpCoboundary (emPathPullbackSimp φ) (p' + n + 1)
                  (simpCoboundary (emPathPullbackSimp φ) (p' + n) η) = 0 :=
                LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emPathPullbackSimp φ) (p' + n)) η
              have hcast_cancel : ∀ (g : SimpCochain (emPathPullbackSimp φ) ((p' + 1) + n + 1)),
                  simpCochainCast (congrArg (· + 1) hmn.symm) (simpCochainCast (congrArg (· + 1) hmn) g) = g :=
                fun g => by
                  funext s; change g ((emPathPullbackSimp φ).map _ ((emPathPullbackSimp φ).map _ s)) = g s
                  rw [← (emPathPullbackSimp φ).map_comp, eqToHom_trans, eqToHom_refl, (emPathPullbackSimp φ).map_id]
              dsimp only [w'']; rw [simpCoboundary_cast]
              simp only [w', map_add, sumTerms, map_sum, hdd, map_zero, add_zero, simpCoboundary_cast, hcast_cancel]
            rw [hdw''_eq, map_add, map_sum]
            have hdw0 : simpCochainPullback (trivMap φ (p' + 2) γ) ((p' + 1) + n + 1)
                (simpCochainCast (congrArg (· + 1) hmn.symm)
                  (simpCoboundary (emPathPullbackSimp φ) (p' + n + 1) w)) = 0 := by
              have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) (congrArg (· + 1) hmn.symm) hdw_filt
              rw [cochainCastDGA_eq_simpCochainCast] at h1
              funext ⟨α, f⟩; exact h1 _ ⟨p' + 2, α, γ, le_rfl, rfl⟩
            rw [hdw0, zero_add]; simp only [map_sum, map_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [simpCup_eq_simpCupCochain, simpCoboundary_simpCupCochain, map_add, simpCoboundary_pullback]
            have hterm2 : simpCochainPullback (trivMap φ (p' + 2) γ) ((p' + 1) + n + 1)
                (simpCupCochain (emPathPullbackSimp φ) (p' + 1) (n + 1)
                  (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
                  (simpCoboundary (emPathPullbackSimp φ) n
                    (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1))) = 0 := by
              have hdy : simpCoboundary (emPathPullbackSimp φ) n
                  (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1) ∈
                  skelFilt (emPathPullbackProj φ) 2 (n + 1) := by
                have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ)
                  (congrArg (· + 1) (Nat.zero_add n)) (y_bas i).2.2
                rw [← d_cochainCastDGA] at h1; exact h1
              have hmul := (emPathPullbackDGA φ).mul_filt (p' + 1) 2 (p' + 1) (n + 1)
                (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
                (simpCoboundary (emPathPullbackSimp φ) n
                  (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1))
                (normCochain_pullback_mem_filt φ (a i)) hdy
              funext ⟨α, f⟩; exact hmul _ ⟨p' + 2, α, γ, le_rfl, rfl⟩
            rw [hterm2, add_zero, ← simpCup_eq_simpCupCochain]
            exact pullback_trivMap_cup φ hφ0 (p' + 1) n γ (normSimpCoboundary (emSimpSet 2) (p' + 1) (a i)) _
          have hc_coc : simpCoboundary (emSimpSet 2) n
              (∑ i : Fin d, (normSimpCoboundary (emSimpSet 2) (p' + 1) (a i)).1 γ •
                (fiberRestrictCocycle φ hφ0 n (y_bas i)).1) = 0 := by
            rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by
              rw [map_smul, (fiberRestrictCocycle φ hφ0 n (y_bas i)).2, smul_zero]
          have hinj := relKunneth_inj (p' + 1) n (emSimpSet 2) _ hc_coc
            (simpCochainPullback (trivMap φ (p' + 2) γ) ((p' + 1) + n) w'')
            (isRelCochain_pullback_trivMap φ γ w'' hw''_filt) hpull_dw'.symm
          have hsum0 : ∑ i : Fin d, (normSimpCoboundary (emSimpSet 2) (p' + 1) (a i)).1 γ • B i = 0 := by
            rw [← hinj, hlin_fib _ hc_coc]
          intro i
          have hrep := congrArg (fun u => B.repr u i) hsum0
          simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
            Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
            Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrep
          exact hrep
      intro i; apply Subtype.ext; funext γ; exact hpoint γ i
    let b_bas : Fin d → SingCohomology (emSpace 2) (p' + 1) := fun i =>
      (geomRealUnitCohomEquiv (emSimpSet 2) (p' + 1)).symm
        (simpToCohomologyClass (emSimpSet 2) (p' + 1) ⟨(a i).1, congrArg Subtype.val (ha_coc i)⟩)
    have hb_eq : ∀ i : Fin d,
        mkFiltPage (emPathPullbackDGA φ) 2 (p' + 1) 0 (pullbackBaseZ2 φ (p' + 1) ⟨a i, ha_coc i⟩) =
          pullbackE2Base φ (p' + 1) (b_bas i) := fun i =>
      pullbackE2Base_canon φ (p' + 1) (b_bas i) ⟨a i, ha_coc i⟩
        ((geomRealUnitCohomEquiv (emSimpSet 2) (p' + 1)).apply_symm_apply
          (simpToCohomologyClass (emSimpSet 2) (p' + 1) ⟨(a i).1, congrArg Subtype.val (ha_coc i)⟩))
    have hdiff_zero : mkFiltPage (emPathPullbackDGA φ) 2 (p' + 1) n z +
        ∑ i : Fin d, filtPageCast (emPathPullbackDGA φ) (Nat.add_zero (p' + 1)) (Nat.zero_add n)
          (e2Mul (emPathPullbackDGA φ) (p' + 1) 0 0 n
            (pullbackE2Base φ (p' + 1) (b_bas i)) (pullbackE2Fiber φ hφ0 n (f_bas i))) = 0 := by
      let t_z : Fin d → filtZ (emPathPullbackDGA φ) 2 (p' + 1) n := fun i =>
        let m := filtZ2Mul (emPathPullbackDGA φ) (p' + 1) 0 0 n
          (pullbackBaseZ2 φ (p' + 1) ⟨a i, ha_coc i⟩) (y_bas i)
        ⟨cochainCastDGA (emPathPullbackDGA φ) (by omega) m.1,
          cochainCastDGA_mem_filt (emPathPullbackDGA φ) (by omega) m.2.1,
          by
            have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ)
              (show (p' + 1 + 0) + (0 + n) + 1 = (p' + 1) + n + 1 by omega) m.2.2
            rw [cochainCastDGA_eq_simpCochainCast] at h1 ⊢
            change simpCoboundary (emPathPullbackSimp φ) _ (simpCochainCast _ m.1) ∈ _
            rw [simpCoboundary_cast]; exact h1⟩
      have hterm : ∀ i : Fin d,
          filtPageCast (emPathPullbackDGA φ) (Nat.add_zero (p' + 1)) (Nat.zero_add n)
            (e2Mul (emPathPullbackDGA φ) (p' + 1) 0 0 n
              (pullbackE2Base φ (p' + 1) (b_bas i)) (pullbackE2Fiber φ hφ0 n (f_bas i))) =
          mkFiltPage (emPathPullbackDGA φ) 2 (p' + 1) n (t_z i) := fun i => by
        rw [← hb_eq i, ← hy_eq i]; exact filtPageCast_mk _ _ _ _
      simp_rw [hterm]; rw [← map_sum, ← map_add]
      change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
      let u : (emPathPullbackDGA φ).cochain ((p' + 1) + n) := simpCochainCast hmn.symm w'
      let v : (emPathPullbackDGA φ).cochain ((p' + 1) + n) :=
        simpCochainCast hmn.symm (simpCoboundary (emPathPullbackSimp φ) (p' + n) η)
      have ht_eq : ∀ i : Fin d, (t_z i).1 = simpCup (emPathPullbackSimp φ) (p' + 1) n
          (simpCochainPullback (emPathPullbackProj φ) (p' + 1) (a i).1)
          (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) (y_bas i).1) := fun i => by
        have hgen : ∀ (q : ℕ) (hq : q = n) (y : SimpCochain (emPathPullbackSimp φ) q)
            (x : SimpCochain (emPathPullbackSimp φ) (p' + 1)),
            cochainCastDGA (emPathPullbackDGA φ) (by omega : (p' + 1 + 0) + q = (p' + 1) + n)
              (cochainCastDGA (emPathPullbackDGA φ) (by omega : (p' + 1 + 0) + q = (p' + 1 + 0) + q)
                (simpCup (emPathPullbackSimp φ) (p' + 1 + 0) q x y)) =
            simpCup (emPathPullbackSimp φ) (p' + 1) n x (cochainCastDGA (emPathPullbackDGA φ) hq y) := by
          intro q hq y x; subst hq; rfl
        exact hgen (0 + n) (Nat.zero_add n) (y_bas i).1 _
      have huv : u + v = (z + ∑ i : Fin d, t_z i).1 := by
        have hcast_id : ∀ (c : SimpCochain (emPathPullbackSimp φ) ((p' + 1) + n)),
            simpCochainCast hmn.symm (simpCochainCast hmn c) = c := fun c => by
          rw [← cochainCastDGA_eq_simpCochainCast, ← cochainCastDGA_eq_simpCochainCast]
          have hgen : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : (emPathPullbackDGA φ).cochain m₁),
              cochainCastDGA (emPathPullbackDGA φ) h.symm (cochainCastDGA (emPathPullbackDGA φ) h x) = x := by
            intro m₁ m₂ h x; subst h; rfl
          exact hgen hmn c
        have hcast_add : ∀ (c₁ c₂ : SimpCochain (emPathPullbackSimp φ) (p' + n + 1)),
            simpCochainCast hmn.symm (c₁ + c₂) =
              simpCochainCast hmn.symm c₁ + simpCochainCast hmn.symm c₂ :=
          fun _ _ => rfl
        have hcast_sum : ∀ (f : Fin d → SimpCochain (emPathPullbackSimp φ) (p' + n + 1)),
            simpCochainCast hmn.symm (∑ i : Fin d, f i) =
              ∑ i : Fin d, simpCochainCast hmn.symm (f i) :=
          fun f => by funext s; simp [simpCochainCast, Finset.sum_apply]
        have hw'v : w' + simpCoboundary (emPathPullbackSimp φ) (p' + n) η = w + sumTerms := by
          funext s
          change (w s + sumTerms s + _) + _ = _
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl
        change simpCochainCast hmn.symm w' +
          simpCochainCast hmn.symm (simpCoboundary (emPathPullbackSimp φ) (p' + n) η) = _
        rw [← hcast_add, hw'v, hcast_add, show simpCochainCast hmn.symm w = z.1 from hcast_id z.1]
        have hsum : simpCochainCast hmn.symm sumTerms = ∑ i : Fin d, (t_z i).1 := by
          rw [show sumTerms = ∑ i : Fin d, simpCochainCast hmn (t_z i).1 by
            refine Finset.sum_congr rfl fun i _ => congrArg (simpCochainCast hmn) (ht_eq i).symm]
          rw [hcast_sum]
          exact Finset.sum_congr rfl fun i _ => hcast_id (t_z i).1
        rw [hsum]; simp [Submodule.coe_sum]
      rw [filtDenom, Submodule.mem_comap]
      change (z + ∑ i : Fin d, t_z i).1 ∈ _
      rw [← huv]; apply Submodule.add_mem
      · apply Submodule.mem_sup_left
        have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) hmn.symm hw'_filt
        rwa [cochainCastDGA_eq_simpCochainCast] at h1
      · apply Submodule.mem_sup_right
        have hv_filt : v ∈ (emPathPullbackDGA φ).filt (p' + 1) ((p' + 1) + n) := by
          have h1 := cochainCastDGA_mem_filt (emPathPullbackDGA φ) hmn.symm
            ((emPathPullbackDGA φ).d_filt (p' + 1) (p' + n) η hη_filt)
          rwa [cochainCastDGA_eq_simpCochainCast] at h1
        refine ⟨hv_filt, fun h0 => by omega, fun k hk => ?_⟩
        have hkeq : k = p' + n := by omega
        subst hkeq
        exact ⟨η, filt_mono (emPathPullbackDGA φ) (by omega) _ hη_filt,
          cochainCastDGA_eq_simpCochainCast _ _ _⟩
    have hxeq : mkFiltPage (emPathPullbackDGA φ) 2 (p' + 1) n z =
        ∑ i : Fin d, filtPageCast (emPathPullbackDGA φ) (Nat.add_zero (p' + 1)) (Nat.zero_add n)
          (e2Mul (emPathPullbackDGA φ) (p' + 1) 0 0 n
            (pullbackE2Base φ (p' + 1) (b_bas i)) (pullbackE2Fiber φ hφ0 n (f_bas i))) := by
      have h1 := eq_neg_of_add_eq_zero_left hdiff_zero
      rw [h1, ← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 from rfl, one_smul]
    change mkFiltPage (emPathPullbackDGA φ) 2 (p' + 1) n z ∈ _
    rw [hxeq]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨b_bas i, f_bas i, rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2
