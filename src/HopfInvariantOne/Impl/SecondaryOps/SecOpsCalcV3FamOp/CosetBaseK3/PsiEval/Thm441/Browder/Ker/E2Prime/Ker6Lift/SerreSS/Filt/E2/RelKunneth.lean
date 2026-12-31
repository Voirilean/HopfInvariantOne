import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.RelKunnethBase

/-!
# Relative Künneth Decomposition and Injectivity for `(Δ^p, ∂Δ^p) × F`

Proves `relKunneth_decomp` and `relKunneth_inj` for any simplicial set `F` and `p = p' + 1 ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

private lemma tensorVanishesOnNone_eval_delta' {p' q n : ℕ} (hpq : (p' + 1) + q = n) (F : SimpSet)
    (c : SimpCochain F q) :
    TensorVanishesOnNone (p' + 1) F n (simpTensorEval hpq (deltaIdQuot (p' + 1)) c) := by
  rintro ⟨⟨a, ha⟩, ⟨σ, τ⟩⟩ hσ
  dsimp only at hσ; subst hσ
  simp only [simpTensorEval, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · subst h; simp [deltaIdQuot, idQuot]
  · rfl

/-- Tensor-level Künneth decomposition for reduced tensor cocycles on `(Δ^{p'+1}/∂) ⊗ F`. -/
private lemma tensor_kunneth_decomp (p' q : ℕ) (F : SimpSet)
    (Ψ : SimpTensorChain (stdSimpQuot (p' + 1)) F (p' + q + 1) →ₗ[ZMod 2] ZMod 2)
    (hΨ : TensorVanishesOnNone (p' + 1) F (p' + q + 1) Ψ)
    (hΨz : ∀ c, Ψ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q + 1) c) = 0) :
    ∃ (c : SimpCochain F q) (Φ : SimpTensorChain (stdSimpQuot (p' + 1)) F (p' + q) →ₗ[ZMod 2] ZMod 2),
      simpCoboundary F q c = 0 ∧
      TensorVanishesOnNone (p' + 1) F (p' + q) Φ ∧
      ∀ x, Ψ x + Φ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q) x) =
        simpTensorEval (by omega : (p' + 1) + q = p' + q + 1) (deltaIdQuot (p' + 1)) c x := by
  let D := redSplitData p'
  let c : SimpCochain F q := fun τ =>
    D.π (tensorSlice Ψ hΨ (p' + 1) (by omega) (simpSimplexCast (by omega : q = (p' + q + 1) - (p' + 1)) τ))
  let Φ : SimpTensorChain (stdSimpQuot (p' + 1)) F (p' + q) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun s =>
      (D.s s.1.1 (tensorSlice Ψ hΨ (s.1.1 + 1) (by omega)
        (simpSimplexCast (by omega : (p' + q) - s.1.1 = (p' + q + 1) - (s.1.1 + 1)) s.2.2))).1 s.2.1
  have hc : simpCoboundary F q c = 0 := by
    funext τ
    change ∑ j : Fin (q + 2), D.π (tensorSlice Ψ hΨ (p' + 1) (by omega)
      (simpSimplexCast (by omega) (F.map (SimplexCategory.δ j) τ))) = 0
    rw [← map_sum, ← tensorSlice_cocycle_eq hΨ hΨz (by omega : p' + (q + 1) = p' + q + 1) τ, D.π_diff]
  have hΦ : TensorVanishesOnNone (p' + 1) F (p' + q) Φ := by
    intro s hσ; simp only [Φ, Finsupp.linearCombination_single, one_smul, hσ]
    exact (D.s s.1.1 _).2
  refine ⟨c, Φ, hc, hΦ, ?_⟩
  suffices Ψ + Φ.comp (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q)) =
      simpTensorEval (by omega : (p' + 1) + q = p' + q + 1) (deltaIdQuot (p' + 1)) c from
    fun x => LinearMap.congr_fun this x
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  rcases s with ⟨⟨a, ha⟩, ⟨σ, τ⟩⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
  cases a with
  | zero =>
    have hσ0 : σ = none := stdSimpQuot_obj_zero (Nat.succ_pos p') σ
    subst hσ0
    have h1 : Ψ (Finsupp.single ⟨⟨0, ha⟩, (none, τ)⟩ 1) = 0 := hΨ _ rfl
    have h2 : Φ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q)
        (Finsupp.single ⟨⟨0, ha⟩, (none, τ)⟩ 1)) = 0 := by
      have hpt : Finsupp.single (⟨⟨0, ha⟩, (none, τ)⟩ : SimpTensorSimplex (stdSimpQuot (p' + 1)) F (p' + q + 1)) (1 : ZMod 2) =
          simpTensorChainMap (stdSimpQuotPt (p' + 1)) (relSimpMapId F) (p' + q + 1)
            (Finsupp.single ⟨⟨0, ha⟩, (ptSimplex 0, τ)⟩ 1) := by
        simp [simpTensorChainMap, stdSimpQuotPt, relSimpMapId]
      rw [hpt, simpTensorBoundary_chainMap]
      exact tensor_eval_map_pt_eq_zero hΦ _
    have h3 : simpTensorEval (by omega : (p' + 1) + q = p' + q + 1) (deltaIdQuot (p' + 1)) c
        (Finsupp.single ⟨⟨0, ha⟩, (none, τ)⟩ 1) = 0 :=
      tensorVanishesOnNone_eval_delta' (by omega) F c _ rfl
    rw [h1, h2, h3, add_zero]
  | succ k =>
    set x := tensorSlice Ψ hΨ (k + 1) (by omega) τ
    have hΦbd : Φ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q)
        (Finsupp.single ⟨⟨k + 1, ha⟩, (σ, τ)⟩ 1)) =
        (redDiff (p' + 1) k (D.s k x) + D.s (k + 1) (redDiff (p' + 1) (k + 1) x)).1 σ := by
      by_cases htop : k + 1 = p' + q + 1
      · have hkn : k = p' + q := by omega
        subst hkn
        have hτ0 : (p' + q + 1) - (p' + q + 1) = 0 := by omega
        have hbd := tensorBoundary_single_succ_zero (S := stdSimpQuot (p' + 1)) (T := F) (n := p' + q)
          σ (simpSimplexCast hτ0 τ)
        have hcast : (⟨⟨p' + q + 1, ha⟩, (σ, τ)⟩ : SimpTensorSimplex (stdSimpQuot (p' + 1)) F (p' + q + 1)) =
            ⟨⟨p' + q + 1, by omega⟩, (σ, simpSimplexCast (by omega : 0 = (p' + q + 1) - (p' + q + 1)) (simpSimplexCast hτ0 τ))⟩ := by
          congr 1; simp [simpSimplexCast_trans]
        rw [hcast, hbd, map_sum]
        have hdx0 : redDiff (p' + 1) (p' + q + 1) x = 0 := by
          simpa [x] using tensorSlice_cocycle_top hΨ hΨz τ
        rw [hdx0, map_zero, add_zero]
        simp only [Φ, Finsupp.linearCombination_single, one_smul, redDiff, simpCoboundary, x]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 3; simp [simpSimplexCast_trans]
      · set b := (p' + q + 1) - (k + 1) - 1
        have hab : (k + 1) + (b + 1) = (p' + q) + 1 := by omega
        have hτb : (p' + q + 1) - (k + 1) = b + 1 := by omega
        have hbd := tensorBoundary_single_succ_succ (S := stdSimpQuot (p' + 1)) (T := F) hab
          σ (simpSimplexCast hτb τ)
        have hcast : (⟨⟨k + 1, ha⟩, (σ, τ)⟩ : SimpTensorSimplex (stdSimpQuot (p' + 1)) F (p' + q + 1)) =
            ⟨⟨k + 1, by omega⟩, (σ, simpSimplexCast (by omega : b + 1 = (p' + q + 1) - (k + 1)) (simpSimplexCast hτb τ))⟩ := by
          congr 1; simp [simpSimplexCast_trans]
        rw [hcast, hbd, map_add, map_sum, map_sum]
        have hterm1 : (∑ i : Fin (k + 2), Φ (Finsupp.single ⟨⟨k, by omega⟩,
            ((stdSimpQuot (p' + 1)).map (SimplexCategory.δ i) σ,
              simpSimplexCast (by omega : b + 1 = (p' + q) - k) (simpSimplexCast hτb τ))⟩ 1)) =
            (redDiff (p' + 1) k (D.s k x)).1 σ := by
          simp only [Φ, Finsupp.linearCombination_single, one_smul, redDiff, simpCoboundary, x]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 3; simp [simpSimplexCast_trans]
        have hterm2 : (∑ j : Fin (b + 2), Φ (Finsupp.single ⟨⟨k + 1, by omega⟩,
            (σ, simpSimplexCast (by omega : b = (p' + q) - (k + 1))
              (F.map (SimplexCategory.δ j) (simpSimplexCast hτb τ)))⟩ 1)) =
            (D.s (k + 1) (redDiff (p' + 1) (k + 1) x)).1 σ := by
          have hcoc := tensorSlice_cocycle_eq hΨ hΨz (by omega : (k + 1) + (b + 1) = p' + q + 1) (simpSimplexCast hτb τ)
          simp only [Φ, Finsupp.linearCombination_single, one_smul]
          rw [← Finset.sum_apply, ← Submodule.coe_sum, ← map_sum]
          have hcoc' : (∑ j : Fin (b + 2), tensorSlice Ψ hΨ (k + 2) (by omega)
              (simpSimplexCast (by omega : (p' + q) - (k + 1) = (p' + q + 1) - (k + 2))
                (simpSimplexCast (by omega : b = (p' + q) - (k + 1)) (F.map (SimplexCategory.δ j) (simpSimplexCast hτb τ))))) =
              redDiff (p' + 1) (k + 1) x := by
            simp only [simpSimplexCast_trans] at hcoc ⊢; exact hcoc.symm
          exact congrArg (fun r => (D.s (k + 1) r).1 σ) hcoc'
        rw [hterm1, hterm2]; rfl
    rw [hΦbd]
    by_cases hkp : k = p'
    · subst k
      rw [D.homotopy_eq x]
      have h1 : Ψ (Finsupp.single ⟨⟨p' + 1, ha⟩, (σ, τ)⟩ 1) = x.1 σ := rfl
      rw [h1]
      change x.1 σ + (x.1 σ + D.π x * deltaIdQuot (p' + 1) σ) = _
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      simp only [simpTensorEval, Finsupp.linearCombination_single, one_smul, dite_true,
        simpSimplexCast_rfl, c, x]
      rw [mul_comm]; congr 3; simp [simpSimplexCast_trans]
    · rw [D.homotopy_ne k hkp x]
      have h1 : Ψ (Finsupp.single ⟨⟨k + 1, ha⟩, (σ, τ)⟩ 1) = x.1 σ := rfl
      rw [h1, CharTwo.add_self_eq_zero]
      simp only [simpTensorEval, Finsupp.linearCombination_single, one_smul]
      rw [dif_neg (by omega)]

/-- Relative Künneth decomposition on `(Δ^{p'+1}, ∂Δ^{p'+1}) × F`. -/
theorem relKunneth_decomp (p' q : ℕ) (F : SimpSet)
    (w : SimpCochain (simpProd (stdSimp (p' + 1)) F) (p' + q + 1))
    (hw : IsRelCochain (p' + 1) F (p' + q + 1) w)
    (hwz : simpCoboundary (simpProd (stdSimp (p' + 1)) F) (p' + q + 1) w = 0) :
    ∃ (c : SimpCochain F q) (η : SimpCochain (simpProd (stdSimp (p' + 1)) F) (p' + q)),
      simpCoboundary F q c = 0 ∧
      IsRelCochain (p' + 1) F (p' + q) η ∧
      w = simpCochainCast (by omega : (p' + 1) + q = p' + q + 1)
            (simpCupCochain (simpProd (stdSimp (p' + 1)) F) (p' + 1) q
              (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) F) (p' + 1) (deltaIdSimp (p' + 1)))
              (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) F) q c)) +
          simpCoboundary (simpProd (stdSimp (p' + 1)) F) (p' + q) η := by
  let u := liftRelCochain (p' + 1) F (p' + q + 1) w
  have hu : VanishesOnNone (p' + 1) F (p' + q + 1) u := fun _ => rfl
  have huz : simpCoboundary (simpProd (stdSimpQuot (p' + 1)) F) (p' + q + 1) u = 0 := by
    rw [coboundary_liftRelCochain hw, hwz]; funext ⟨σ, τ⟩; cases σ <;> rfl
  let Ψ := (evalSimpCochain (p' + q + 1) u).comp (simpEZ (stdSimpQuot (p' + 1)) F (p' + q + 1))
  have hΨ : TensorVanishesOnNone (p' + 1) F (p' + q + 1) Ψ := tensorVanishesOnNone_EZ hu
  have hΨz : ∀ x, Ψ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q + 1) x) = 0 := fun x => by
    rw [LinearMap.comp_apply, ← simpBoundary_simpEZ, ← evalSimpCochain_coboundary, huz]
    induction (simpEZ (stdSimpQuot (p' + 1)) F (p' + q + 2) x) using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [map_add, ha, hb]
    | hsingle y r => simp [evalSimpCochain]
  obtain ⟨c, Φ, hc, hΦ, hdecomp⟩ := tensor_kunneth_decomp p' q F Ψ hΨ hΨz
  let ηq : SimpCochain (simpProd (stdSimpQuot (p' + 1)) F) (p' + q) :=
    (fun x => evalSimpCochain (p' + q + 1) u (simpH (stdSimpQuot (p' + 1)) F (p' + q) (Finsupp.single x 1))) +
      simpAWPullback (p' + q) Φ
  have hηq : VanishesOnNone (p' + 1) F (p' + q) ηq := fun τ => by
    change (fun x => evalSimpCochain (p' + q + 1) u (simpH (stdSimpQuot (p' + 1)) F (p' + q) (Finsupp.single x 1))) (none, τ) +
      simpAWPullback (p' + q) Φ (none, τ) = 0
    rw [vanishesOnNone_H hu τ, vanishesOnNone_AWPullback hΦ τ, add_zero]
  have hquot : u + simpCoboundary (simpProd (stdSimpQuot (p' + 1)) F) (p' + q) ηq =
      simpAWPullback (p' + q + 1) (simpTensorEval (by omega : (p' + 1) + q = p' + q + 1) (deltaIdQuot (p' + 1)) c) := by
    funext x
    change u x + simpCoboundary (simpProd (stdSimpQuot (p' + 1)) F) (p' + q) ηq x = _
    rw [← evalSimpCochain_single (p' + q + 1) (simpCoboundary _ (p' + q) ηq) x, evalSimpCochain_coboundary]
    have heval_ηq : ∀ z, evalSimpCochain (p' + q) ηq z =
        evalSimpCochain (p' + q + 1) u (simpH (stdSimpQuot (p' + 1)) F (p' + q) z) +
          Φ (simpAW (stdSimpQuot (p' + 1)) F (p' + q) z) := by
      intro z
      induction z using Finsupp.induction_linear with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add]; rw [ha, hb]; abel
      | hsingle y r =>
        have h1 : Finsupp.single y r = r • Finsupp.single y (1 : ZMod 2) := by simp
        rw [h1, map_smul, map_smul, map_smul, map_smul, evalSimpCochain_single]
        simp [ηq, simpAWPullback, mul_add]
    rw [heval_ηq, ← simpAW_boundary]
    have hH := simpH_homotopy_succ (stdSimpQuot (p' + 1)) F (p' + q) (Finsupp.single x 1)
    have hH' := congrArg (evalSimpCochain (p' + q + 1) u) hH
    rw [map_add, map_add, ← evalSimpCochain_coboundary, huz] at hH'
    have hzero : evalSimpCochain (p' + q + 2) (0 : SimpCochain _ _)
        (simpH (stdSimpQuot (p' + 1)) F (p' + q + 1) (Finsupp.single x 1)) = 0 := by
      induction (simpH (stdSimpQuot (p' + 1)) F (p' + q + 1) (Finsupp.single x 1)) using Finsupp.induction_linear with
      | h0 => simp
      | hadd a b ha hb => simp [map_add, ha, hb]
      | hsingle y r => simp [evalSimpCochain]
    rw [hzero, zero_add, evalSimpCochain_single] at hH'
    rw [hH', ← add_assoc, ← add_assoc (u x) (u x), CharTwo.add_self_eq_zero, zero_add]
    exact hdecomp (simpAW (stdSimpQuot (p' + 1)) F (p' + q + 1) (Finsupp.single x 1))
  let π := simpProdMap (stdSimpQuotProj (p' + 1)) (relSimpMapId F)
  let η := simpCochainPullback π (p' + q) ηq
  refine ⟨c, η, hc, isRelCochain_pullback_quot hηq, ?_⟩
  have hp := congrArg (simpCochainPullback π (p' + q + 1)) hquot
  rw [map_add, pullback_liftRelCochain hw, ← simpCoboundary_pullback, simpAWPullback_tensorEval] at hp
  have hcup : simpCochainPullback π (p' + q + 1)
      (simpCochainCast (by omega : (p' + 1) + q = p' + q + 1)
        (simpCupCochain (simpProd (stdSimpQuot (p' + 1)) F) (p' + 1) q
          (simpCochainPullback (simpProdFst (stdSimpQuot (p' + 1)) F) (p' + 1) (deltaIdQuot (p' + 1)))
          (simpCochainPullback (simpProdSnd (stdSimpQuot (p' + 1)) F) q c))) =
      simpCochainCast (by omega : (p' + 1) + q = p' + q + 1)
        (simpCupCochain (simpProd (stdSimp (p' + 1)) F) (p' + 1) q
          (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) F) (p' + 1) (deltaIdSimp (p' + 1)))
          (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) F) q c)) := by
    funext ⟨α, τ⟩
    have hnat : ∀ {a b : ℕ} (h : a = b) (x : (stdSimp (p' + 1)).obj b),
        (stdSimpQuotProj (p' + 1)).toFun a ((stdSimp (p' + 1)).map (eqToHom (congrArg SimplexCategory.mk h)) x) =
          (stdSimpQuot (p' + 1)).map (eqToHom (congrArg SimplexCategory.mk h)) ((stdSimpQuotProj (p' + 1)).toFun b x) :=
      fun h x => (stdSimpQuotProj (p' + 1)).naturality _ x
    simp only [simpCochainPullback, simpCochainCast, simpCupCochain, π, simpProdMap, simpProdFst,
      simpProdSnd, relSimpMapId, simpProd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mk₂_apply]
    rw [← hnat (by omega : p' + 1 + q = p' + q + 1), ← (stdSimpQuotProj (p' + 1)).naturality, deltaIdQuot_proj]
  rw [hcup] at hp
  have h2 := congrArg (· + simpCoboundary (simpProd (stdSimp (p' + 1)) F) (p' + q) η) hp
  funext x
  have hx := congrFun h2 x
  simp only [η, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hx
  exact hx

/-- Relative Künneth injectivity on `(Δ^{p'+1}, ∂Δ^{p'+1}) × F`. -/
theorem relKunneth_inj (p' q : ℕ) (F : SimpSet)
    (c : SimpCochain F q) (hc : simpCoboundary F q c = 0)
    (η : SimpCochain (simpProd (stdSimp (p' + 1)) F) (p' + q))
    (hη : IsRelCochain (p' + 1) F (p' + q) η)
    (hbd : simpCochainCast (by omega : (p' + 1) + q = p' + q + 1)
        (simpCupCochain (simpProd (stdSimp (p' + 1)) F) (p' + 1) q
          (simpCochainPullback (simpProdFst (stdSimp (p' + 1)) F) (p' + 1) (deltaIdSimp (p' + 1)))
          (simpCochainPullback (simpProdSnd (stdSimp (p' + 1)) F) q c)) =
      simpCoboundary (simpProd (stdSimp (p' + 1)) F) (p' + q) η) :
    simpToCohomologyClass F q ⟨c, hc⟩ = 0 := by
  let Λ := simpTensorEval (by omega : (p' + 1) + q = p' + q + 1) (deltaIdQuot (p' + 1)) c
  have hΛ : TensorVanishesOnNone (p' + 1) F (p' + q + 1) Λ :=
    tensorVanishesOnNone_eval_delta' (by omega) F c
  have hΛz : ∀ x, Λ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q + 1) x) = 0 := fun x => by
    rw [simpTensorEval_boundary, deltaIdQuot_cocycle, hc]
    simp only [simpTensorEval, Pi.zero_apply, zero_mul, mul_zero, dite_eq_ite, ite_self]
    exact CharTwo.add_self_eq_zero _
  let v := liftRelCochain (p' + 1) F (p' + q) η
  have hv : VanishesOnNone (p' + 1) F (p' + q) v := fun _ => rfl
  have hdv_van : VanishesOnNone (p' + 1) F (p' + q + 1)
      (simpCoboundary (simpProd (stdSimpQuot (p' + 1)) F) (p' + q) v) := by
    rw [coboundary_liftRelCochain hη]; exact fun _ => rfl
  have hquot : simpAWPullback (p' + q + 1) Λ =
      simpCoboundary (simpProd (stdSimpQuot (p' + 1)) F) (p' + q) v := by
    apply eq_of_vanishesOnNone_pullback (vanishesOnNone_AWPullback hΛ) hdv_van
    rw [simpAWPullback_tensorEval, ← simpCoboundary_pullback, pullback_liftRelCochain hη, ← hbd]
    funext ⟨α, τ⟩
    have hnat : ∀ {a b : ℕ} (h : a = b) (x : (stdSimp (p' + 1)).obj b),
        (stdSimpQuotProj (p' + 1)).toFun a ((stdSimp (p' + 1)).map (eqToHom (congrArg SimplexCategory.mk h)) x) =
          (stdSimpQuot (p' + 1)).map (eqToHom (congrArg SimplexCategory.mk h)) ((stdSimpQuotProj (p' + 1)).toFun b x) :=
      fun h x => (stdSimpQuotProj (p' + 1)).naturality _ x
    simp only [simpCochainPullback, simpCochainCast, simpCupCochain, simpProdMap, simpProdFst,
      simpProdSnd, relSimpMapId, simpProd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mk₂_apply]
    rw [← hnat (by omega : p' + 1 + q = p' + q + 1), ← (stdSimpQuotProj (p' + 1)).naturality, deltaIdQuot_proj]
  let Θ : SimpTensorChain (stdSimpQuot (p' + 1)) F (p' + q) →ₗ[ZMod 2] ZMod 2 :=
    (evalSimpCochain (p' + q) v).comp (simpEZ (stdSimpQuot (p' + 1)) F (p' + q)) +
      Λ.comp (simpK (stdSimpQuot (p' + 1)) F (p' + q))
  have hΘ : TensorVanishesOnNone (p' + 1) F (p' + q) Θ := fun s hσ => by
    rw [LinearMap.add_apply, tensorVanishesOnNone_EZ hv s hσ, tensorVanishesOnNone_K hΛ s hσ, add_zero]
  have hΘbd : ∀ x, Θ (simpTensorBoundary (stdSimpQuot (p' + 1)) F (p' + q) x) = Λ x := fun x => by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← simpBoundary_simpEZ,
      ← evalSimpCochain_coboundary, ← hquot, evalSimpCochain_simpAWPullback]
    have hK := congrArg Λ (simpK_homotopy_succ (stdSimpQuot (p' + 1)) F (p' + q) x)
    rw [map_add, map_add, hΛz, zero_add] at hK
    rw [hK, add_comm (Λ x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let D := redSplitData p'
  cases q with
  | zero =>
    have hc0 : c = 0 := by
      funext τ
      have hslice : c τ • deltaIdQuotRed (p' + 1) =
          redDiff (p' + 1) p' (tensorSlice Θ hΘ p' (by omega)
            (simpSimplexCast (by omega : 0 = (p' + 0) - p') τ)) := by
        apply Subtype.ext; funext σ
        have h1 := hΘbd (Finsupp.single ⟨⟨p' + 1, by omega⟩,
          (σ, simpSimplexCast (by omega : 0 = (p' + 0 + 1) - (p' + 1)) τ)⟩ 1)
        rw [tensorBoundary_single_succ_zero, map_sum] at h1
        have hΛ1 : Λ (Finsupp.single ⟨⟨p' + 1, by omega⟩,
            (σ, simpSimplexCast (by omega : 0 = (p' + 0 + 1) - (p' + 1)) τ)⟩ 1) =
            deltaIdQuot (p' + 1) σ * c τ := by
          simp [Λ, simpTensorEval, simpSimplexCast_trans]
        rw [hΛ1, mul_comm] at h1
        simpa [redDiff, simpCoboundary, tensorSlice, simpSimplexCast_trans] using h1.symm
      have hπ := congrArg D.π hslice
      rw [map_smul, D.π_delta, D.π_diff, smul_eq_mul, mul_one] at hπ
      exact hπ
    have hker : (⟨c, hc⟩ : LinearMap.ker (simpCoboundary F 0)) = 0 := Subtype.ext hc0
    rw [hker, map_zero]
  | succ q' =>
    let b : SimpCochain F q' := fun ρ =>
      D.π (tensorSlice Θ hΘ (p' + 1) (by omega) (simpSimplexCast (by omega : q' = p' + (q' + 1) - (p' + 1)) ρ))
    have hcb : simpCoboundary F q' b = c := by
      funext τ
      have hslice : c τ • deltaIdQuotRed (p' + 1) =
          redDiff (p' + 1) p' (tensorSlice Θ hΘ p' (by omega)
            (simpSimplexCast (by omega : q' + 1 = p' + (q' + 1) - p') τ)) +
          ∑ j : Fin (q' + 2), tensorSlice Θ hΘ (p' + 1) (by omega)
            (simpSimplexCast (by omega : q' = p' + (q' + 1) - (p' + 1)) (F.map (SimplexCategory.δ j) τ)) := by
        apply Subtype.ext; funext σ
        have hab : (p' + 1) + (q' + 1) = (p' + (q' + 1)) + 1 := by omega
        have h1 := hΘbd (Finsupp.single ⟨⟨p' + 1, by omega⟩,
          (σ, simpSimplexCast (by omega : q' + 1 = p' + (q' + 1) + 1 - (p' + 1)) τ)⟩ 1)
        rw [tensorBoundary_single_succ_succ hab, map_add, map_sum, map_sum] at h1
        have hΛ1 : Λ (Finsupp.single ⟨⟨p' + 1, by omega⟩,
            (σ, simpSimplexCast (by omega : q' + 1 = p' + (q' + 1) + 1 - (p' + 1)) τ)⟩ 1) =
            deltaIdQuot (p' + 1) σ * c τ := by
          simp [Λ, simpTensorEval, simpSimplexCast_trans]
        rw [hΛ1, mul_comm] at h1
        simpa [redDiff, simpCoboundary, tensorSlice, Finset.sum_apply, simpSimplexCast_trans] using h1.symm
      have hπ := congrArg D.π hslice
      rw [map_smul, D.π_delta, smul_eq_mul, mul_one, map_add, D.π_diff, zero_add, map_sum] at hπ
      exact hπ.symm
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, Subtype.ext hcb⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2
