import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathAux

/-!
# Path-Space Transgression, Loop-Suspension Bijectivity, and Fiber Exactness

Establishes the master geometric identity connecting `evalLoop` to the relative connecting
homomorphism of the path-space fibration `P = HomotopyFiber (id K) b₀ → K`, and deduces:
1. `evalSuspLoop_bijective`: for `n`-connected `K` (`n ≥ 1`) and `1 ≤ q`, `q + 1 ≤ 2n`,
   `z ↦ σ⁻¹(evalLoop^* z) : H^{q+1}(K; ℤ₂) → H^q(Ω(K, b₀); ℤ₂)` is bijective.
2. `exact_fiber_of_evalSuspLoop`: for any `k : C(B, K)`, `x₀ : B`, `1 ≤ q`, if
   `k^* z = 0` in `H^{q+1}(B; ℤ₂)`, then `σ⁻¹(evalLoop^* z)` lies in the image of
   `(homotopyFiberIncl k x₀)^* : H^q(HomotopyFiber k (k x₀); ℤ₂) → H^q(Ω(K, k x₀); ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq (suspBand suspExcisionEquiv)
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision (connectingMap_natural restrictPairMap)

private abbrev MLoopSpace (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Type :=
  HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace Y y₀

private lemma suspOpenUpper_exists_rep {X : Type} [TopologicalSpace X]
    (z : ↥(suspOpenUpper X)) :
    ∃ x : X, ∃ t : unitInterval,
      1 / 3 < (t : ℝ) ∧ Quot.mk (SuspRel (X := X)) (x, t) = z.1 := by
  rcases Quot.exists_rep z.1 with ⟨⟨x, t⟩, hxt⟩
  have h1 : (1 / 3 : ℝ) < (t : ℝ) := by
    have hz : (1 / 3 : ℝ) < suspHeight z.1 := z.2
    rw [← hxt, suspHeight_mk] at hz; exact hz
  exact ⟨x, t, h1, hxt⟩

private noncomputable def upperToPathRaw (K : Type) [TopologicalSpace K] (b₀ : K)
    (γ : MLoopSpace K b₀) (t : unitInterval) :
    HomotopyFiber (ContinuousMap.id K) b₀ :=
  ⟨(γ.1 (unitInterval.symm (reparamA t)),
    ⟨fun s => γ.1 (unitInterval.symm (reparamA t) * s),
      γ.1.continuous.comp
        (continuous_unitInterval_mul.comp (continuous_const.prod_mk continuous_id))⟩),
   ⟨by change γ.1 (unitInterval.symm (reparamA t) * 0) = b₀; simp [γ.2.1],
    by change γ.1 (unitInterval.symm (reparamA t) * 1) = γ.1 (unitInterval.symm (reparamA t)); simp⟩⟩

private lemma upperToPathRaw_eq_of_mk (K : Type) [TopologicalSpace K] (b₀ : K)
    {γ₁ γ₂ : MLoopSpace K b₀} {t₁ t₂ : unitInterval} (ht₁ : (1 / 3 : ℝ) < (t₁ : ℝ))
    (heq : Quot.mk (SuspRel (X := MLoopSpace K b₀)) (γ₁, t₁) =
      Quot.mk (SuspRel (X := MLoopSpace K b₀)) (γ₂, t₂)) :
    upperToPathRaw K b₀ γ₁ t₁ = upperToPathRaw K b₀ γ₂ t₂ := by
  have ht : t₁ = t₂ := by
    apply Subtype.ext
    have h := congrArg suspHeight heq
    rw [suspHeight_mk, suspHeight_mk] at h
    exact h
  subst ht
  by_cases h1 : (t₁ : ℝ) < 1
  · have hpair := quot_mk_eq_of_openP heq (by linarith) h1
    rw [hpair.1]
  · have ht1 : t₁ = 1 := by
      apply Subtype.ext
      have hle : (t₁ : ℝ) ≤ 1 := t₁.2.2
      change (t₁ : ℝ) = 1
      linarith
    subst ht1
    have hr : unitInterval.symm (reparamA 1) = 0 := by
      rw [reparamA_one]; apply Subtype.ext; simp [unitInterval.symm]
    apply Subtype.ext; apply Prod.ext
    · change γ₁.1 (unitInterval.symm (reparamA 1)) = γ₂.1 (unitInterval.symm (reparamA 1))
      rw [hr, γ₁.2.1, γ₂.2.1]
    · ext s
      change γ₁.1 (unitInterval.symm (reparamA 1) * s) = γ₂.1 (unitInterval.symm (reparamA 1) * s)
      rw [hr]; simp [γ₁.2.1, γ₂.2.1]

/-- Comparison map `Φ' : (suspOpenUpper (ΩK), suspBand (ΩK)) → (P, F_P)`. -/
private noncomputable def upperToPath (K : Type) [TopologicalSpace K] (b₀ : K) :
    C(↥(suspOpenUpper (MLoopSpace K b₀)), HomotopyFiber (ContinuousMap.id K) b₀) where
  toFun z := upperToPathRaw K b₀ (suspOpenUpper_exists_rep z).choose
    (suspOpenUpper_exists_rep z).choose_spec.choose
  continuous_toFun := by
    let X := MLoopSpace K b₀
    let U_pre : Set (X × unitInterval) := { p | (1 / 3 : ℝ) < (p.2 : ℝ) }
    have hU_open : IsOpen U_pre := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    let f : ↥(suspOpenUpper X) → HomotopyFiber (ContinuousMap.id K) b₀ :=
      fun z => upperToPathRaw K b₀ (suspOpenUpper_exists_rep z).choose
        (suspOpenUpper_exists_rep z).choose_spec.choose
    have hf_mk : ∀ (p : ↥U_pre),
        f ⟨Quot.mk (SuspRel (X := X)) p.1, p.2⟩ = upperToPathRaw K b₀ p.1.1 p.1.2 := by
      intro p
      dsimp only [f]
      have hspec := (suspOpenUpper_exists_rep ⟨Quot.mk (SuspRel (X := X)) p.1, p.2⟩).choose_spec.choose_spec
      exact upperToPathRaw_eq_of_mk K b₀ hspec.1 hspec.2
    have hcont_pre : Continuous (fun p : ↥U_pre => upperToPathRaw K b₀ p.1.1 p.1.2) := by
      refine Continuous.subtype_mk ?_ _
      refine (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
          (unitInterval.continuous_symm.comp
            (continuous_reparamA.comp (continuous_snd.comp continuous_subtype_val))))).prod_mk ?_
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prod_mk
          (continuous_unitInterval_mul.comp
            ((unitInterval.continuous_symm.comp
              (continuous_reparamA.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prod_mk
              continuous_snd)))
    rw [continuous_def]
    intro W hW
    let S : Set (Suspension X) := Subtype.val '' (f ⁻¹' W)
    have hS_open : IsOpen S := by
      rw [isOpen_coinduced]
      have hpre : Quot.mk (SuspRel (X := X)) ⁻¹' S =
          Subtype.val '' ((fun p : ↥U_pre => upperToPathRaw K b₀ p.1.1 p.1.2) ⁻¹' W) := by
        ext ⟨γ, t⟩
        simp only [Set.mem_preimage, S, Set.mem_image, Set.mem_setOf_eq]
        constructor
        · rintro ⟨⟨z, hz⟩, hfz, hzv⟩
          dsimp only at hzv
          have ht : (1 / 3 : ℝ) < (t : ℝ) := by
            have h : (1 / 3 : ℝ) < suspHeight z := hz
            rw [hzv, suspHeight_mk] at h; exact h
          refine ⟨⟨(γ, t), ht⟩, ?_, rfl⟩
          have hz_eq : (⟨z, hz⟩ : ↥(suspOpenUpper X)) = ⟨Quot.mk (SuspRel (X := X)) (γ, t), ht⟩ :=
            Subtype.ext hzv
          rw [← hf_mk ⟨(γ, t), ht⟩, ← hz_eq]
          exact hfz
        · rintro ⟨⟨p, hp⟩, hfp, hpeq⟩
          refine ⟨⟨Quot.mk (SuspRel (X := X)) p, hp⟩, ?_, congrArg (Quot.mk (SuspRel (X := X))) hpeq⟩
          rw [hf_mk ⟨p, hp⟩]
          exact hfp
      rw [hpre]
      exact hU_open.isOpenMap_subtype_val _ (hW.preimage hcont_pre)
    have hpre_sub : f ⁻¹' W = (Subtype.val : ↥(suspOpenUpper X) → Suspension X) ⁻¹' S := by
      ext z
      simp only [Set.mem_preimage, S, Set.mem_image]
      constructor
      · intro hz; exact ⟨z, hz, rfl⟩
      · rintro ⟨z', hz', hzz'⟩; exact (Subtype.ext hzz') ▸ hz'
    rw [hpre_sub]
    exact hS_open.preimage continuous_subtype_val

private lemma upperToPath_mk (K : Type) [TopologicalSpace K] (b₀ : K)
    (γ : MLoopSpace K b₀) (t : unitInterval) (ht : (1 / 3 : ℝ) < (t : ℝ)) :
    upperToPath K b₀ ⟨Quot.mk (SuspRel (X := MLoopSpace K b₀)) (γ, t), ht⟩ =
      upperToPathRaw K b₀ γ t := by
  change upperToPathRaw K b₀ _ _ = _
  have hspec := (suspOpenUpper_exists_rep ⟨Quot.mk (SuspRel (X := MLoopSpace K b₀)) (γ, t), ht⟩).choose_spec.choose_spec
  exact upperToPathRaw_eq_of_mk K b₀ hspec.1 hspec.2

private lemma upperToPath_mapsTo_band (K : Type) [TopologicalSpace K] (b₀ : K) :
    Set.MapsTo (upperToPath K b₀) (suspBand (MLoopSpace K b₀))
      ((homotopyFiberProj (ContinuousMap.id K) b₀) ⁻¹' {b₀}) := by
  intro z hz
  rcases suspBand_exists_repP ⟨z, hz⟩ with ⟨γ, t, h1, h2, hmk⟩
  have hz_eq : z = ⟨Quot.mk (SuspRel (X := MLoopSpace K b₀)) (γ, t), h1⟩ := Subtype.ext hmk.symm
  rw [hz_eq, upperToPath_mk]
  change γ.1 (unitInterval.symm (reparamA t)) = b₀
  rw [reparamA_zero_of_le (le_of_lt h2)]
  have h0 : unitInterval.symm (0 : unitInterval) = 1 := by
    apply Subtype.ext; simp [unitInterval.symm]
  rw [h0, γ.2.2]

private lemma cohomologyMap_bijective_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) :
    Function.Bijective (cohomologyMap (e : C(X, Y)) q) := by
  have hL : (cohomologyMap (e.symm : C(Y, X)) q).comp (cohomologyMap (e : C(X, Y)) q) =
      LinearMap.id := by
    rw [← cohomologyMap_comp]
    have hc : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext a; exact e.apply_symm_apply a
    rw [hc, cohomologyMap_id]
  have hR : (cohomologyMap (e : C(X, Y)) q).comp (cohomologyMap (e.symm : C(Y, X)) q) =
      LinearMap.id := by
    rw [← cohomologyMap_comp]
    have hc : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext a; exact e.symm_apply_apply a
    rw [hc, cohomologyMap_id]
  exact ⟨Function.LeftInverse.injective (fun a => by
           have h := LinearMap.congr_fun hL a; simpa using h),
         Function.RightInverse.surjective (fun a => by
           have h := LinearMap.congr_fun hR a; simpa using h)⟩

/-- Master path-space transgression identity: for `q ≥ 1` and `z_rel ∈ H^{q+1}(K, {b₀})`,
`p_P^*(z_rel) = δ_P(toLoop_P^*(σ⁻¹(evalLoop^*(j^*(z_rel)))))`. -/
theorem connectingMap_pathSpace_eq_ev1
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    {K : Type} [TopologicalSpace K] (b₀ : K) {q : ℕ} (hq : 1 ≤ q)
    (z_rel : RelSingCohomology K ({b₀} : Set K) (q + 1)) :
    let P := HomotopyFiber (ContinuousMap.id K) b₀
    let p_P := homotopyFiberProj (ContinuousMap.id K) b₀
    let z := relToAbsMap K ({b₀} : Set K) (q + 1) z_rel
    let y := (σ.susp q hq).symm (cohomologyMap (evalLoop K b₀) (q + 1) z)
    relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) (q + 1) z_rel =
      connectingMap P (p_P ⁻¹' {b₀}) q
        (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), MLoopSpace K b₀)) q y) := by
  intro P p_P z y
  let X := MLoopSpace K b₀
  let x₀ : X := ⟨ContinuousMap.const unitInterval b₀, ⟨rfl, rfl⟩⟩
  have hrel_eq :
      relCohomologyMap (evalLoopFlippedReparam K b₀)
        (evalLoopFlippedReparam_mapsTo_lower K b₀) (q + 1) z_rel =
      (suspExcisionEquiv X (q + 1)).symm
        (connectingMap ↥(suspOpenUpper X) (suspBand X) q
          (cohomologyMap (suspEqProjP X) q y)) := by
    apply (relToAbsMap_suspLower_bijective x₀ q hq).1
    rw [← relToAbsMap_relCohomologyMap (evalLoopFlippedReparam K b₀)
      (evalLoopFlippedReparam_mapsTo_lower K b₀) (q + 1) z_rel]
    have hhtpy := (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle).homotopy_invariance
      (evalLoopFlippedReparam_homotopy K b₀) (q + 1)
    have h1 := LinearMap.congr_fun hhtpy z
    rw [h1, cohomologyMap_comp, LinearMap.comp_apply]
    have hy_apply : cohomologyMap (evalLoop K b₀) (q + 1) z = σ.susp q hq y :=
      ((σ.susp q hq).apply_symm_apply _).symm
    rw [hy_apply, suspFlip_pullback_eq_self S σ hS hσ hq y,
        sigma_eq_suspCohomMap S σ hS hσ hq y, suspCohomMap_eq_factorP]
    rfl
  have hexc_eq := congrArg (suspExcisionEquiv X (q + 1)) hrel_eq
  rw [LinearEquiv.apply_symm_apply] at hexc_eq
  have hcomp_p : p_P.comp (upperToPath K b₀) =
      (evalLoopFlippedReparam K b₀).comp (subtypeIncl (suspOpenUpper X)) := by
    ext w
    rcases suspOpenUpper_exists_rep w with ⟨γ, t, ht, hmk⟩
    have hw : w = ⟨Quot.mk (SuspRel (X := X)) (γ, t), ht⟩ := Subtype.ext hmk.symm
    rw [hw]
    change p_P (upperToPath K b₀ ⟨Quot.mk (SuspRel (X := X)) (γ, t), ht⟩) =
      evalLoopFlippedReparam K b₀ (Quot.mk (SuspRel (X := X)) (γ, t))
    rw [upperToPath_mk]; rfl
  have hlhs :
      suspExcisionEquiv X (q + 1)
        (relCohomologyMap (evalLoopFlippedReparam K b₀)
          (evalLoopFlippedReparam_mapsTo_lower K b₀) (q + 1) z_rel) =
      relCohomologyMap (upperToPath K b₀) (upperToPath_mapsTo_band K b₀) (q + 1)
        (relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) (q + 1) z_rel) := by
    change relCohomologyMap (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) (q + 1)
      (relCohomologyMap (evalLoopFlippedReparam K b₀)
        (evalLoopFlippedReparam_mapsTo_lower K b₀) (q + 1) z_rel) = _
    have hA := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
        (evalLoopFlippedReparam K b₀) (evalLoopFlippedReparam_mapsTo_lower K b₀)
        (subtypeIncl (suspOpenUpper X)) (fun _ hx => hx) (q + 1)) z_rel
    have hB := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
        p_P (Set.mapsTo_preimage p_P {b₀})
        (upperToPath K b₀) (upperToPath_mapsTo_band K b₀) (q + 1)) z_rel
    simp only [LinearMap.comp_apply] at hA hB
    rw [← hA, ← hB]
    exact LinearMap.congr_fun (relCohomologyMap_congr hcomp_p.symm _ _ (q + 1)) z_rel
  have hcomp_band :
      (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), X)).comp
        (restrictPairMap (upperToPath K b₀) (upperToPath_mapsTo_band K b₀)) =
      suspEqProjP X := by
    ext w
    rcases suspBand_exists_repP w with ⟨γ, t, h1, h2, hmk⟩
    have hw : w.1 = ⟨Quot.mk (SuspRel (X := X)) (γ, t), h1⟩ := Subtype.ext hmk.symm
    rw [show suspEqProjP X w = γ from suspEqProjFunP_mk w γ t h1 h2 hmk]
    apply Subtype.ext; ext s
    change ((upperToPath K b₀ w.1).1.2 s) = γ.1 s
    rw [hw, upperToPath_mk]
    change γ.1 (unitInterval.symm (reparamA t) * s) = γ.1 s
    rw [reparamA_zero_of_le (le_of_lt h2)]
    have h0 : unitInterval.symm (0 : unitInterval) = 1 := by
      apply Subtype.ext; simp [unitInterval.symm]
    rw [h0]; simp
  have hrhs : ∀ u : SingCohomology X q,
      relCohomologyMap (upperToPath K b₀) (upperToPath_mapsTo_band K b₀) (q + 1)
        (connectingMap P (p_P ⁻¹' {b₀}) q
          (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), X)) q u)) =
      connectingMap ↥(suspOpenUpper X) (suspBand X) q (cohomologyMap (suspEqProjP X) q u) := by
    intro u
    rw [connectingMap_natural (upperToPath K b₀) (upperToPath_mapsTo_band K b₀) q]
    have h := LinearMap.congr_fun
      (cohomologyMap_comp
        (f := restrictPairMap (upperToPath K b₀) (upperToPath_mapsTo_band K b₀))
        (g := (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), X))) q) u
    simp only [LinearMap.comp_apply] at h
    rw [← h, hcomp_band]
  have hPhi_bij : Function.Bijective
      (relCohomologyMap (upperToPath K b₀) (upperToPath_mapsTo_band K b₀) (q + 1)) := by
    have hcomp_eq :
        (relCohomologyMap (upperToPath K b₀) (upperToPath_mapsTo_band K b₀) (q + 1)).comp
          ((connectingMap P (p_P ⁻¹' {b₀}) q).comp
            (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), X)) q)) =
        (connectingMap ↥(suspOpenUpper X) (suspBand X) q).comp
          (cohomologyMap (suspEqProjP X) q) := by
      ext u; exact hrhs u
    have hrhs_bij : Function.Bijective
        ((connectingMap ↥(suspOpenUpper X) (suspBand X) q).comp
          (cohomologyMap (suspEqProjP X) q)) := by
      have htot : Function.Bijective (suspCohomMap (X := X) q) :=
        HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective q hq
      rw [suspCohomMap_eq_factorP] at htot
      have hleft_bij : Function.Bijective
          ((relToAbsMap (Suspension X) (suspOpenLower X) (q + 1)).comp
            (suspExcisionEquiv X (q + 1)).symm.toLinearMap) :=
        (relToAbsMap_suspLower_bijective x₀ q hq).comp
          ⟨(suspExcisionEquiv X (q + 1)).symm.injective,
           (suspExcisionEquiv X (q + 1)).symm.surjective⟩
      exact (Function.Bijective.of_comp_iff' hleft_bij _).mp htot
    have hinner_bij : Function.Bijective
        ((connectingMap P (p_P ⁻¹' {b₀}) q).comp
          (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), X)) q)) :=
      (connectingMap_pathSpace_bijective K b₀ q hq).comp
        (cohomologyMap_bijective_of_homeo (pathFiberHomeoLoop K b₀) q)
    rw [← hcomp_eq] at hrhs_bij
    exact (Function.Bijective.of_comp_iff _ hinner_bij).mp hrhs_bij
  apply hPhi_bij.1
  rw [← hlhs, hexc_eq, hrhs y]

/-- The loop-suspension evaluation map `σ⁻¹ ∘ evalLoop^* : H^{q+1}(K; ℤ₂) → H^q(Ω(K, b₀); ℤ₂)`. -/
noncomputable def evalSuspLoop
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    {K : Type} [TopologicalSpace K] (b₀ : K) (q : ℕ) (hq : 1 ≤ q) :
    SingCohomology K (q + 1) →ₗ[ZMod 2] SingCohomology (MLoopSpace K b₀) q :=
  (σ.susp q hq).symm.toLinearMap.comp (cohomologyMap (evalLoop K b₀) (q + 1))

/-- For `n`-connected `K` (`n ≥ 1`), `evalSuspLoop` is bijective in the stable range
`1 ≤ q`, `q + 1 ≤ 2n`. -/
theorem evalSuspLoop_bijective
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (n : ℕ) (hn : 1 ≤ n) {K : Type} [TopologicalSpace K]
    (hK : IsNConnected n K) (b₀ : K) {q : ℕ} (hq : 1 ≤ q) (hqhi : q + 1 ≤ 2 * n) :
    Function.Bijective (evalSuspLoop S σ b₀ q hq) := by
  let P := HomotopyFiber (ContinuousMap.id K) b₀
  let p_P := homotopyFiberProj (ContinuousMap.id K) b₀
  have hrel_bij := relToAbsMap_singleton_bijective K b₀ q hq
  have hp_bij := homotopyFiberProj_relCohomologyMap_bijective n hn hK hK
    (ContinuousMap.id K) b₀ hqhi
  have hleft_bij := (connectingMap_pathSpace_bijective K b₀ q hq).comp
    (cohomologyMap_bijective_of_homeo (pathFiberHomeoLoop K b₀) q)
  have hcomp :
      ((connectingMap P (p_P ⁻¹' {b₀}) q).comp
        (cohomologyMap (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), MLoopSpace K b₀)) q)).comp
        ((evalSuspLoop S σ b₀ q hq).comp (relToAbsMap K ({b₀} : Set K) (q + 1))) =
      relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) (q + 1) := by
    ext z_rel
    exact (connectingMap_pathSpace_eq_ev1 S σ hS hσ b₀ hq z_rel).symm
  have hmid_bij : Function.Bijective
      ((evalSuspLoop S σ b₀ q hq).comp (relToAbsMap K ({b₀} : Set K) (q + 1))) := by
    have hp_bij' : Function.Bijective
        (relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) (q + 1)) := hp_bij
    rw [← hcomp] at hp_bij'
    exact (Function.Bijective.of_comp_iff' hleft_bij _).mp hp_bij'
  exact (Function.Bijective.of_comp_iff _ hrel_bij).mp hmid_bij

/-- Fiber exactness for classes in the image of `evalSuspLoop`: if `k^* z = 0` in `H^{q+1}(B; ℤ₂)`,
then `evalSuspLoop S σ (k x₀) q hq z` lifts along `(homotopyFiberIncl k x₀)^*` to `H^q(hofib k)`. -/
theorem exact_fiber_of_evalSuspLoop
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) {q : ℕ} (hq : 1 ≤ q)
    (z : SingCohomology K (q + 1))
    (hkz : cohomologyMap k (q + 1) z = 0) :
    ∃ ψ : SingCohomology (HomotopyFiber k (k x₀)) q,
      cohomologyMap (homotopyFiberIncl k x₀) q ψ = evalSuspLoop S σ (k x₀) q hq z := by
  let b₀ : K := k x₀
  let E := HomotopyFiber k b₀
  let p := homotopyFiberProj k b₀
  let P := HomotopyFiber (ContinuousMap.id K) b₀
  let p_P := homotopyFiberProj (ContinuousMap.id K) b₀
  obtain ⟨z_rel, hz_rel⟩ := (relToAbsMap_singleton_bijective K b₀ q hq).2 z
  let pr2 : C(E, P) :=
    ⟨fun e => ⟨(k e.1.1, e.1.2), e.2.1, e.2.2⟩,
      ((k.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hpr2_maps : Set.MapsTo pr2 (p ⁻¹' {x₀}) (p_P ⁻¹' {b₀}) := by
    intro e he; change k e.1.1 = k x₀; exact congrArg k he
  have hk_maps : Set.MapsTo k ({x₀} : Set B) ({b₀} : Set K) := by
    intro x hx; rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]
  have hkz_rel : relCohomologyMap k hk_maps (q + 1) z_rel = 0 := by
    apply (relToAbsMap_singleton_bijective B x₀ q hq).1
    rw [map_zero, ← relToAbsMap_relCohomologyMap k hk_maps (q + 1) z_rel, hz_rel, hkz]
  have hcomm : p_P.comp pr2 = k.comp p := by ext e; rfl
  have hzero_pull :
      relCohomologyMap pr2 hpr2_maps (q + 1)
        (relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) (q + 1) z_rel) = 0 := by
    have h1 := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
        p_P (Set.mapsTo_preimage p_P {b₀}) pr2 hpr2_maps (q + 1)) z_rel
    have h2 := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
        k hk_maps p (Set.mapsTo_preimage p {x₀}) (q + 1)) z_rel
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, relCohomologyMap_congr hcomm _ _ (q + 1), h2, hkz_rel, map_zero]
  have hmaster := congrArg (relCohomologyMap pr2 hpr2_maps (q + 1))
    (connectingMap_pathSpace_eq_ev1 S σ hS hσ b₀ hq z_rel)
  rw [hzero_pull, hz_rel, connectingMap_natural pr2 hpr2_maps q] at hmaster
  have htoLoop_comp :
      (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), MLoopSpace K b₀)).comp
        (restrictPairMap pr2 hpr2_maps) =
      (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), MLoopSpace K b₀)) := by
    ext a; rfl
  have hconn_zero :
      connectingMap E (p ⁻¹' {x₀}) q
        (cohomologyMap (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), MLoopSpace K b₀)) q
          (evalSuspLoop S σ b₀ q hq z)) = 0 := by
    have h := LinearMap.congr_fun
      (cohomologyMap_comp
        (f := restrictPairMap pr2 hpr2_maps)
        (g := (pathFiberHomeoLoop K b₀ : C(↥(p_P ⁻¹' {b₀}), MLoopSpace K b₀))) q)
      (evalSuspLoop S σ b₀ q hq z)
    simp only [LinearMap.comp_apply] at h
    rw [← htoLoop_comp, h]
    exact hmaster.symm
  have hmem : cohomologyMap (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), MLoopSpace K b₀)) q
      (evalSuspLoop S σ b₀ q hq z) ∈ LinearMap.ker (connectingMap E (p ⁻¹' {x₀}) q) := hconn_zero
  rw [← range_pullback_eq_ker_connectingMap] at hmem
  rcases hmem with ⟨ψ, hψ⟩
  refine ⟨ψ, ?_⟩
  have hincl : homotopyFiberIncl k x₀ =
      (subtypeIncl (p ⁻¹' {x₀})).comp
        ((hofibFiberHomeoLoop k x₀).symm : C(MLoopSpace K b₀, ↥(p ⁻¹' {x₀}))) := by
    ext γ; rfl
  have h1 := LinearMap.congr_fun
    (cohomologyMap_comp
      (f := ((hofibFiberHomeoLoop k x₀).symm : C(MLoopSpace K b₀, ↥(p ⁻¹' {x₀}))))
      (g := subtypeIncl (p ⁻¹' {x₀})) q) ψ
  simp only [LinearMap.comp_apply] at h1
  rw [hincl, h1, hψ]
  have h2 := LinearMap.congr_fun
    (cohomologyMap_comp
      (f := ((hofibFiberHomeoLoop k x₀).symm : C(MLoopSpace K b₀, ↥(p ⁻¹' {x₀}))))
      (g := (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), MLoopSpace K b₀))) q)
    (evalSuspLoop S σ b₀ q hq z)
  simp only [LinearMap.comp_apply] at h2
  rw [← h2]
  have hid : (hofibFiberHomeoLoop k x₀ : C(↥(p ⁻¹' {x₀}), MLoopSpace K b₀)).comp
      ((hofibFiberHomeoLoop k x₀).symm : C(MLoopSpace K b₀, ↥(p ⁻¹' {x₀}))) =
      ContinuousMap.id (MLoopSpace K b₀) := by
    ext γ; exact (hofibFiberHomeoLoop k x₀).apply_symm_apply γ
  rw [hid, cohomologyMap_id, LinearMap.id_apply]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
