import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.SuspCocycle

/-!
# Proof of `EMSpaceSuspMapStatement` (`M10M_SQFAM_SQ_UNIQUE_EM_SUSP`)

Constructs the continuous suspension-adjoint map
`suspEps n : C(Suspension (emSpace n), emSpace (n + 1))`
induced by `suspCocycle` paired with `coneMap`, and proves `cohomologyMap (suspEps n) (n + 1) ι_next ≠ 0`
by evaluating on the cycle `sigmaTop n + sigmaDeg n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp

/-- Raw unquotiented map `(Σ p, Δ^{p.1}) × I → emSpace (n + 1)`. -/
noncomputable def epsRaw (n : ℕ) :
    (Σ p : (Σ m : ℕ, (emSimpSet n).obj m), StdSimplex p.1) × unitInterval → emSpace (n + 1) :=
  fun q =>
    Quot.mk (GeomRealRel (emSimpSet (n + 1)))
      ⟨⟨q.1.1.1 + 1, suspCocycle q.1.1.2⟩, coneMap q.1.1.1 (q.1.2, q.2)⟩

lemma continuous_epsRaw (n : ℕ) : Continuous (epsRaw n) := by
  let e : (Σ p : (Σ m : ℕ, (emSimpSet n).obj m), StdSimplex p.1) × unitInterval ≃ₜ
      (Σ p : (Σ m : ℕ, (emSimpSet n).obj m), StdSimplex p.1 × unitInterval) :=
    Homeomorph.sigmaProdDistrib
  have hcomp : Continuous (fun q : Σ p : (Σ m : ℕ, (emSimpSet n).obj m),
      StdSimplex p.1 × unitInterval => epsRaw n (e.symm q)) := by
    apply continuous_sigma
    intro p
    exact continuous_quot_mk.comp
      ((continuous_sigmaMk
        (σ := fun q : (Σ k : ℕ, (emSimpSet (n + 1)).obj k) => StdSimplex q.1)
        (i := ⟨p.1 + 1, suspCocycle p.2⟩)).comp (coneMap p.1).continuous)
  simpa [Function.comp_def] using hcomp.comp e.continuous

/-- Product-level map `emSpace n × I → emSpace (n + 1)`. -/
noncomputable def epsProd (n : ℕ) : C(emSpace n × unitInterval, emSpace (n + 1)) where
  toFun p :=
    Quot.lift (fun a => epsRaw n (a, p.2))
      (by
        intro a b hab
        cases hab with
        | glue α x t =>
          dsimp only [epsRaw]
          rw [coneMap_natural α t p.2, ← suspCocycle_natural α x]
          exact Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _ (suspHom α)
            (suspCocycle x) (coneMap _ (t, p.2))))
      p.1
  continuous_toFun :=
    continuous_of_quot_prod_id _ (continuous_epsRaw n)

/-- The continuous suspension-adjoint map `Σ (emSpace n) → emSpace (n + 1)`. -/
noncomputable def suspEps (n : ℕ) : C(Suspension (emSpace n), emSpace (n + 1)) where
  toFun := Quot.lift (epsProd n) (by
    intro a b hab
    cases hab with
    | zero x x' =>
      obtain ⟨⟨⟨m, c⟩, t⟩, rfl⟩ := Quot.exists_rep x
      obtain ⟨⟨⟨m', c'⟩, t'⟩, rfl⟩ := Quot.exists_rep x'
      change epsRaw n (⟨⟨m, c⟩, t⟩, 0) = epsRaw n (⟨⟨m', c'⟩, t'⟩, 0)
      have h0 : ∀ (k : ℕ) (y : EMCocycle n k) (u : StdSimplex k),
          epsRaw n (⟨⟨k, y⟩, u⟩, 0) = emBasepoint (n + 1) := by
        intro k y u
        dsimp only [epsRaw]
        rw [coneMap_zero k u]
        have h1 := Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _
          (SimplexCategory.δ (Fin.last (k + 1))) (suspCocycle y) u)
        rw [suspCocycle_last_face] at h1
        exact h1.symm.trans (emSpace_zero_eq_basepoint (n + 1) k u)
      rw [h0, h0]
    | one x x' =>
      obtain ⟨⟨⟨m, c⟩, t⟩, rfl⟩ := Quot.exists_rep x
      obtain ⟨⟨⟨m', c'⟩, t'⟩, rfl⟩ := Quot.exists_rep x'
      change epsRaw n (⟨⟨m, c⟩, t⟩, 1) = epsRaw n (⟨⟨m', c'⟩, t'⟩, 1)
      have h1 : ∀ (k : ℕ) (y : EMCocycle n k) (u : StdSimplex k),
          epsRaw n (⟨⟨k, y⟩, u⟩, 1) = emBasepoint (n + 1) := by
        intro k y u
        dsimp only [epsRaw]
        rw [coneMap_one k u]
        have hglue := Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _
          (constLastHom (k + 1)) (suspCocycle y) stdSimplexZeroPt)
        have hsub : (emSimpSet (n + 1)).map (constLastHom (k + 1)) (suspCocycle y) =
            zeroCocycle (n + 1) 0 :=
          emCocycle_eq_zero_of_lt (Nat.succ_pos n) _
        rw [hsub] at hglue
        exact hglue.symm
      rw [h1, h1])
  continuous_toFun := continuous_quot_lift _ (epsProd n).continuous

private lemma surjInv_coneMap_susp_eq (n : ℕ) (t : StdSimplex n) (s : unitInterval) :
    let p := Function.surjInv (coneMap_surjective n) (coneMap n (t, s))
    Quot.mk (SuspRel (X := emSpace n))
      (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, topCocycle n⟩, p.1⟩, p.2) =
    Quot.mk (SuspRel (X := emSpace n))
      (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, topCocycle n⟩, t⟩, s) := by
  dsimp only
  generalize hp_def : Function.surjInv (coneMap_surjective n) (coneMap n (t, s)) = p
  have hp : coneMap n p = coneMap n (t, s) := by
    rw [← hp_def]; exact Function.surjInv_eq (coneMap_surjective n) (coneMap n (t, s))
  rcases p with ⟨pt, ps⟩
  dsimp only
  have hs : ps = s := by
    apply Subtype.ext
    have := congrArg (fun u : StdSimplex (n + 1) => (u.1 (Fin.last (n + 1)) : ℝ)) hp
    simpa [coneMap_apply_last, sNN] using this
  by_cases hs1 : (s : ℝ) = 1
  · have hs_one : s = 1 := Subtype.ext hs1
    rw [hs, hs_one]
    exact Quot.sound (SuspRel.one _ _)
  · have hpos : oneSubSNN s ≠ 0 := by
      intro h0
      have h0R : (1 : ℝ) - (s : ℝ) = 0 := congrArg NNReal.toReal h0
      exact hs1 (by linarith)
    have ht : pt = t := by
      apply Subtype.ext; funext i
      have := congrArg (fun u : StdSimplex (n + 1) => u.1 i.castSucc) hp
      simp only [coneMap_apply_castSucc, hs] at this
      exact mul_left_cancel₀ hpos this
    rw [ht, hs]

/-- Singular `(n + 1)`-simplex `σ_0 : Δ^{n+1} → Σ (emSpace n)` mapping `coneMap (t, s)` to
`[[⟨n, topCocycle n⟩, t], s]`. -/
noncomputable def sigmaTop (n : ℕ) : SingSimplex (Suspension (emSpace n)) (n + 1) where
  toFun u :=
    let p := Function.surjInv (coneMap_surjective n) u
    Quot.mk (SuspRel (X := emSpace n))
      (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, topCocycle n⟩, p.1⟩, p.2)
  continuous_toFun := by
    rw [(coneMap_isQuotientMap n).continuous_iff]
    have hcomp :
        ((fun u =>
          let p := Function.surjInv (coneMap_surjective n) u
          Quot.mk (SuspRel (X := emSpace n))
            (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, topCocycle n⟩, p.1⟩, p.2)) ∘ coneMap n) =
        (fun q : StdSimplex n × unitInterval =>
          Quot.mk (SuspRel (X := emSpace n))
            (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, topCocycle n⟩, q.1⟩, q.2)) := by
      funext ⟨t, s⟩
      exact surjInv_coneMap_susp_eq n t s
    rw [hcomp]
    exact continuous_quot_mk.comp
      (((continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun q : (Σ k : ℕ, (emSimpSet n).obj k) => StdSimplex q.1)
          (i := ⟨n, topCocycle n⟩))).comp continuous_fst).prod_mk continuous_snd)

lemma sigmaTop_coneMap (n : ℕ) (t : StdSimplex n) (s : unitInterval) :
    sigmaTop n (coneMap n (t, s)) =
      Quot.mk (SuspRel (X := emSpace n))
        (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, topCocycle n⟩, t⟩, s) :=
  surjInv_coneMap_susp_eq n t s

/-- Companion degenerate `(n + 1)`-simplex `σ_deg : Δ^{n+1} → Σ (emSpace n)` sending
`u ↦ [emBasepoint n, u_{n+1}]`. -/
noncomputable def sigmaDeg (n : ℕ) : SingSimplex (Suspension (emSpace n)) (n + 1) where
  toFun u :=
    Quot.mk (SuspRel (X := emSpace n))
      (emBasepoint n, ⟨(u.1 (Fin.last (n + 1)) : ℝ), NNReal.coe_nonneg _, by
        have hle : u.1 (Fin.last (n + 1)) ≤ 1 := by
          calc u.1 (Fin.last (n + 1)) ≤ ∑ i : Fin (n + 2), u.1 i :=
                Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ _)
            _ = 1 := u.2
        exact hle⟩)
  continuous_toFun := by
    refine continuous_quot_mk.comp (continuous_const.prod_mk ?_)
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp
        ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val)) _

lemma sigmaTop_face_eq_sigmaDeg_face (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 2)) :
    (sigmaTop n).comp (faceMap i) = (sigmaDeg n).comp (faceMap i) := by
  ext w
  refine Fin.lastCases ?_ ?_ i
  · change sigmaTop n (SimplexCategory.toTop.map (SimplexCategory.δ (Fin.last (n + 1))) w) =
      sigmaDeg n (SimplexCategory.toTop.map (SimplexCategory.δ (Fin.last (n + 1))) w)
    rw [← coneMap_zero n w, sigmaTop_coneMap]
    have hlast0 : ((coneMap n (w, 0)).1 (Fin.last (n + 1)) : ℝ) = 0 := by
      rw [coneMap_apply_last, sNN_zero]; rfl
    dsimp only [sigmaDeg, ContinuousMap.coe_mk]
    have hzero_u : ∀ h, (⟨((coneMap n (w, 0)).1 (Fin.last (n + 1)) : ℝ), h⟩ : unitInterval) = 0 :=
      fun _ => Subtype.ext hlast0
    rw [hzero_u]
    exact Quot.sound (SuspRel.zero _ _)
  · intro i'
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨⟨t', s⟩, hts⟩ := coneMap_surjective m w
      have hface : faceMap i'.castSucc (coneMap m (t', s)) =
          coneMap (m + 1) (SimplexCategory.toTop.map (SimplexCategory.δ i') t', s) := by
        change SimplexCategory.toTop.map (SimplexCategory.δ i'.castSucc) (coneMap m (t', s)) = _
        have hδ : suspHom (SimplexCategory.δ i') = SimplexCategory.δ i'.castSucc := by
          apply SimplexCategory.Hom.ext; ext j
          refine Fin.lastCases ?_ ?_ j
          · change ((suspHom (SimplexCategory.δ i')).toOrderHom (Fin.last (m + 1))).1 =
              (i'.castSucc.succAbove (Fin.last (m + 1))).1
            rw [suspHom_last]
            rw [Fin.succAbove_of_le_castSucc _ _ (show i'.castSucc ≤ (Fin.last (m + 1)).castSucc by
              change i'.1 ≤ m + 1; omega)]
            simp [Fin.val_last]
          · intro j'
            change ((suspHom (SimplexCategory.δ i')).toOrderHom j'.castSucc).1 =
              (i'.castSucc.succAbove j'.castSucc).1
            rw [suspHom_castSucc]
            change (i'.succAbove j').1 = (i'.castSucc.succAbove j'.castSucc).1
            by_cases h : j'.castSucc < i'
            · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
              rfl
            · have hle : i' ≤ j'.castSucc := not_lt.mp h
              rw [Fin.succAbove_of_le_castSucc _ _ hle,
                Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle)]
              rfl
        rw [coneMap_natural, hδ]
      rw [← hts]
      change sigmaTop (m + 1) (faceMap i'.castSucc (coneMap m (t', s))) =
        sigmaDeg (m + 1) (faceMap i'.castSucc (coneMap m (t', s)))
      rw [hface, sigmaTop_coneMap]
      have hbase : Quot.mk (GeomRealRel (emSimpSet (m + 1)))
          ⟨⟨m + 1, topCocycle (m + 1)⟩, SimplexCategory.toTop.map (SimplexCategory.δ i') t'⟩ =
          emBasepoint (m + 1) := by
        have hglue := Quot.sound (@GeomRealRel.glue (emSimpSet (m + 1)) _ _
          (SimplexCategory.δ i') (topCocycle (m + 1)) t')
        have hsub : (emSimpSet (m + 1)).map (SimplexCategory.δ i') (topCocycle (m + 1)) =
            zeroCocycle (m + 1) m :=
          emCocycle_eq_zero_of_lt (Nat.lt_succ_self m) _
        rw [hsub] at hglue
        exact hglue.symm.trans (emSpace_zero_eq_basepoint (m + 1) m t')
      rw [hbase]
      dsimp only [sigmaDeg, ContinuousMap.coe_mk]
      refine congrArg (Quot.mk (SuspRel (X := emSpace (m + 1)))) (Prod.ext rfl (Subtype.ext ?_))
      change (s : ℝ) = ((coneMap (m + 1) _).1 (Fin.last (m + 2)) : ℝ)
      rw [coneMap_apply_last]; rfl

lemma suspEps_comp_sigmaTop (n : ℕ) :
    (suspEps n).comp (sigmaTop n) =
      (geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1)) := by
  ext u
  obtain ⟨⟨t, s⟩, rfl⟩ := coneMap_surjective n u
  change suspEps n (sigmaTop n (coneMap n (t, s))) = _
  rw [sigmaTop_coneMap]
  change epsRaw n (⟨⟨n, topCocycle n⟩, t⟩, s) = _
  dsimp only [epsRaw, geomRealUnit, ContinuousMap.coe_mk]
  rw [suspCocycle_top]

lemma suspEps_comp_sigmaDeg (n : ℕ) :
    (suspEps n).comp (sigmaDeg n) =
      (geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (zeroCocycle (n + 1) (n + 1)) := by
  ext u
  change epsRaw n (⟨⟨0, zeroCocycle n 0⟩, stdSimplexZeroPt⟩, _) = _
  dsimp only [epsRaw, geomRealUnit, ContinuousMap.coe_mk]
  rw [suspCocycle_zero, emSpace_zero_eq_basepoint, emSpace_zero_eq_basepoint]

/-- Proof of `EMSpaceSuspMapStatement` (`M10M_SQFAM_SQ_UNIQUE_EM_SUSP`). -/
theorem emSpaceSuspMap : EMSpaceSuspMapStatement := by
  intro n hn ι_next hι
  refine ⟨suspEps n, ?_⟩
  intro hzero
  induction ι_next using Submodule.Quotient.induction_on with
  | H c =>
    have hmem_sing :
        (⟨cochainPullback (suspEps n) (n + 1) c.1, by
          change coboundary _ (n + 1) (cochainPullback (suspEps n) (n + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]⟩ :
          LinearMap.ker (coboundary (Suspension (emSpace n)) (n + 1))) ∈
        LinearMap.range (coboundaryToKer (Suspension (emSpace n)) n) := by
      exact (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨ψ, hψ⟩ := hmem_sing
    have hψ_eval : ∀ σ : SingSimplex (Suspension (emSpace n)) (n + 1),
        c.1 ((suspEps n).comp σ) = ∑ i : Fin (n + 2), ψ (σ.comp (faceMap i)) := fun σ => by
      have := congrArg (fun x => x.1 σ) hψ
      exact this.symm
    have hsum_zero : c.1 ((suspEps n).comp (sigmaTop n)) + c.1 ((suspEps n).comp (sigmaDeg n)) = 0 := by
      rw [hψ_eval (sigmaTop n), hψ_eval (sigmaDeg n)]
      have hface_eq :
          (∑ i : Fin (n + 2), ψ ((sigmaTop n).comp (faceMap i))) =
          (∑ i : Fin (n + 2), ψ ((sigmaDeg n).comp (faceMap i))) :=
        Finset.sum_congr rfl fun i _ => congrArg ψ (sigmaTop_face_eq_sigmaDeg_face n hn i)
      rw [hface_eq]
      exact CharTwo.add_self_eq_zero _
    have hc_simp : simpCoboundary (singSimpSet (GeomReal (emSimpSet (n + 1)))) (n + 1) c.1 = 0 :=
      c.2
    have hmem_simp :
        (⟨simpCochainPullback (geomRealUnit (emSimpSet (n + 1))) (n + 1) c.1, by
          change simpCoboundary _ (n + 1) _ = 0
          rw [simpCoboundary_pullback, hc_simp, map_zero]⟩ - emFundSimpCocycle (n + 1) :
          LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) (n + 1))) ∈
        LinearMap.range (simpCoboundaryToKer (emSimpSet (n + 1)) n) := by
      exact (Submodule.Quotient.eq _).mp hι
    obtain ⟨η, hη⟩ := hmem_simp
    have hη_eval : ∀ x : EMCocycle (n + 1) (n + 1),
        c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) x) -
          x.1 (𝟙 (SimplexCategory.mk (n + 1))) =
        ∑ i : Fin (n + 2), η ((emSimpSet (n + 1)).map (SimplexCategory.δ i) x) := fun x => by
      have := congrArg (fun z => z.1 x) hη
      exact this.symm
    have hface_const : ∀ x : EMCocycle (n + 1) (n + 1), ∀ i : Fin (n + 2),
        (emSimpSet (n + 1)).map (SimplexCategory.δ i) x = zeroCocycle (n + 1) n :=
      fun x i => emCocycle_eq_zero_of_lt (Nat.lt_succ_self n) _
    have htop_eval : c.1 ((suspEps n).comp (sigmaTop n)) =
        1 + ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := by
      rw [suspEps_comp_sigmaTop]
      have h := hη_eval (topCocycle (n + 1))
      have h1 : (topCocycle (n + 1)).1 (𝟙 (SimplexCategory.mk (n + 1))) = 1 := by
        simp [topCocycle]
      rw [h1] at h
      simp only [hface_const] at h
      calc c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1)))
          = (c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1))) - 1) + 1 := by
            abel
        _ = (∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n)) + 1 := by rw [h]
        _ = 1 + ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := add_comm _ _
    have hdeg_eval : c.1 ((suspEps n).comp (sigmaDeg n)) =
        ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := by
      rw [suspEps_comp_sigmaDeg]
      have h := hη_eval (zeroCocycle (n + 1) (n + 1))
      have h0 : (zeroCocycle (n + 1) (n + 1)).1 (𝟙 (SimplexCategory.mk (n + 1))) = 0 := rfl
      rw [h0, sub_zero] at h
      simp only [hface_const] at h
      exact h
    rw [htop_eval, hdeg_eval, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsum_zero
    exact one_ne_zero hsum_zero

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
