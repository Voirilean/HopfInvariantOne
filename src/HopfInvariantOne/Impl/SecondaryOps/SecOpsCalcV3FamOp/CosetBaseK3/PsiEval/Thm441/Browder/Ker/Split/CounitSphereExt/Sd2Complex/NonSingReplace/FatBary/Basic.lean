import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.ChainSimplex
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Barycentric Subdivision Map `e : ‖A‖ → |N(Δ_+ ↓ A)|` and Last-Vertex Homotopy

Proves `FatBarySubdivStatement` (`M10M_BROWDER_NONSING_FAT_BARY`):
for any simplicial set `A`, constructs a continuous map `e : FatReal A → GeomReal (fatBarySimpSet A)`
together with a straight-line homotopy `|fatBaryLastVertex A| ∘ e ≃ fatRealProj A`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.ChainSimplex
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt

private lemma geomReal_mk_eq {X : SimpSet} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (s₁ : X.obj n₁) (s₂ : X.obj n₂) (w₁ : StdSimplex n₁) (w₂ : StdSimplex n₂)
    (hs : X.map (eqToHom (congrArg SimplexCategory.mk h.symm)) s₁ = s₂)
    (hw : SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)) w₁ = w₂) :
    Quot.mk (GeomRealRel X) ⟨⟨n₁, s₁⟩, w₁⟩ = Quot.mk (GeomRealRel X) ⟨⟨n₂, s₂⟩, w₂⟩ := by
  subst h
  simp only [eqToHom_refl, X.map_id] at hs hw
  have hid : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk n₁)) w₁ = w₁ := by
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [hid] at hw
  subst hs
  subst hw
  rfl

/-- Pre-quotient barycentric subdivision map on a single simplex `x : A.obj d`. -/
noncomputable def fatBarySlice (A : SimpSet) {d : ℕ} (x : A.obj d) (u : StdSimplex d) :
    GeomReal (fatBarySimpSet A) :=
  Quot.mk (GeomRealRel (fatBarySimpSet A))
    ⟨⟨levelDim u, fatChainSimplex A x (levelSet u) (levelSet_nonempty u)
        (fun _ _ h => (levelSet_strictMono u).monotone h)⟩,
     levelWeights u⟩

/-- On each closed chamber `chamber π`, `fatBarySlice A x u` agrees with the chamber simplex
and `chamberWeights`. -/
lemma fatBarySlice_eq_chamber (A : SimpSet) {d : ℕ} (x : A.obj d)
    (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d) (hu : u ∈ chamber π) :
    fatBarySlice A x u =
      Quot.mk (GeomRealRel (fatBarySimpSet A))
        ⟨⟨d, fatChainSimplex A x (chamberSet π) (chamberSet_nonempty π)
            (fun _ _ h => chamberSet_mono π h)⟩,
         chamberWeights π u hu⟩ := by
  have hface :
      (fatBarySimpSet A).map (levelIdxHom u)
        (fatChainSimplex A x (chamberSet π) (chamberSet_nonempty π)
          (fun _ _ h => chamberSet_mono π h)) =
      fatChainSimplex A x (levelSet u) (levelSet_nonempty u)
        (fun _ _ h => (levelSet_strictMono u).monotone h) :=
    fatChainSimplex_map_eq A x (levelIdxHom u)
      (chamberSet π) (chamberSet_nonempty π) (fun _ _ h => chamberSet_mono π h)
      (levelSet u) (levelSet_nonempty u) (fun _ _ h => (levelSet_strictMono u).monotone h)
      (chamberSet_levelIdxHom π u hu)
  unfold fatBarySlice
  rw [← hface, ← toTopMap_levelWeights π u hu]
  exact Quot.sound (GeomRealRel.glue (levelIdxHom u) _ (levelWeights u))

lemma continuous_fatBarySlice (A : SimpSet) {d : ℕ} (x : A.obj d) :
    Continuous (fatBarySlice A x) := by
  rw [continuous_iff_isClosed]
  intro F hF
  let sπ : Equiv.Perm (Fin (d + 1)) → (fatBarySimpSet A).obj d := fun π =>
    fatChainSimplex A x (chamberSet π) (chamberSet_nonempty π) (fun _ _ h => chamberSet_mono π h)
  let gπ : ∀ π : Equiv.Perm (Fin (d + 1)), chamber π → GeomReal (fatBarySimpSet A) :=
    fun π u => Quot.mk (GeomRealRel (fatBarySimpSet A)) ⟨⟨d, sπ π⟩, chamberWeights π u.1 u.2⟩
  have hcov : fatBarySlice A x ⁻¹' F =
      ⋃ π : Equiv.Perm (Fin (d + 1)), Subtype.val '' (gπ π ⁻¹' F) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro huF
      obtain ⟨π, hπ⟩ := exists_chamber u
      refine ⟨π, ⟨u, hπ⟩, ?_, rfl⟩
      show gπ π ⟨u, hπ⟩ ∈ F
      dsimp only [gπ]
      rw [← fatBarySlice_eq_chamber A x π u hπ]
      exact huF
    · rintro ⟨π, ⟨v, hv⟩, hvF, rfl⟩
      rw [fatBarySlice_eq_chamber A x π v hv]
      exact hvF
  rw [hcov]
  refine isClosed_iUnion_of_finite fun π => ?_
  have hgπ_cont : Continuous (gπ π) := by
    have hw : Continuous (fun u : chamber π => chamberWeights π u.1 u.2) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      exact (continuous_chamberWeightFun π k).comp continuous_subtype_val
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp hw)
  exact (isClosed_chamber π).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hgπ_cont)

/-- Naturality of `fatBarySlice` under injective simplicial operators `α : [r] ↪ [d]`. -/
lemma fatBarySlice_toTopMap_inj (A : SimpSet) {r d : ℕ}
    (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (hα : Function.Injective α.toOrderHom)
    (x : A.obj d) (u : StdSimplex r) :
    fatBarySlice A x (SimplexCategory.toTop.map α u) = fatBarySlice A (A.map α x) u := by
  let v := SimplexCategory.toTop.map α u
  have hd : levelDim v = levelDim u := levelDim_toTopMap_inj α hα u
  unfold fatBarySlice
  refine geomReal_mk_eq hd _ _ _ _ ?_ ?_
  · have hval : ∀ m : Fin (levelDim u + 1),
        (eqToHom (congrArg SimplexCategory.mk hd.symm)).toOrderHom m = m.cast (by simp [hd]) := by
      intro m
      have haux : ∀ {a b : ℕ} (h : a = b) (i : Fin (a + 1)),
          ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom i).1 = i.1 := by
        intro a b h; subst h; intro i; rfl
      exact Fin.ext (haux hd.symm m)
    have hstep1 :
        (fatBarySimpSet A).map (eqToHom (congrArg SimplexCategory.mk hd.symm))
          (fatChainSimplex A x (levelSet v) (levelSet_nonempty v)
            (fun _ _ h => (levelSet_strictMono v).monotone h)) =
        fatChainSimplex A x (fun m => (levelSet u m).image α.toOrderHom)
          (fun m => (levelSet_nonempty u m).image _)
          (fun _ _ h => Finset.image_subset_image ((levelSet_strictMono u).monotone h)) :=
      fatChainSimplex_map_eq A x (eqToHom (congrArg SimplexCategory.mk hd.symm))
        (levelSet v) (levelSet_nonempty v) (fun _ _ h => (levelSet_strictMono v).monotone h)
        (fun m => (levelSet u m).image α.toOrderHom)
        (fun m => (levelSet_nonempty u m).image _)
        (fun _ _ h => Finset.image_subset_image ((levelSet_strictMono u).monotone h))
        (fun m => by rw [hval m]; exact levelSet_toTopMap_inj α hα u m)
    exact hstep1.trans (fatChainSimplex_image_eq A x α hα (levelSet u) (levelSet_nonempty u)
      (fun _ _ h => (levelSet_strictMono u).monotone h))
  · apply Subtype.ext
    funext m
    have htop_eq : ∀ {a b : ℕ} (h : a = b) (w : StdSimplex a) (j : Fin (b + 1)),
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)) w).1 j =
          w.1 (j.cast (by simp [h])) := by
      intro a b h; subst h; intro w j
      have hid : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk a)) w = w := by
        rw [CategoryTheory.Functor.map_id]; rfl
      simpa [eqToHom_refl] using congrArg (fun p : StdSimplex a => p.1 j) hid
    exact (htop_eq hd (levelWeights v) m).trans (levelWeightFun_toTopMap_inj α hα u m)

/-- The continuous barycentric subdivision map `e : ‖A‖ → |N(Δ_+ ↓ A)|`. -/
noncomputable def fatBaryMap (A : SimpSet) : C(FatReal A, GeomReal (fatBarySimpSet A)) where
  toFun := Quot.lift (fun p => fatBarySlice A p.1.2 p.2) fun a b hab => by
    cases hab with
    | glue α hα x t =>
      exact (fatBarySlice_toTopMap_inj A α hα x t).symm
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    rw [continuous_sigma_iff]
    intro ⟨_, x⟩
    exact continuous_fatBarySlice A x

/-- Whitehead's lemma for `unitInterval × Quot r`. -/
private lemma continuous_of_id_prod_quot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : X → X → Prop} (f : unitInterval × Quot r → Y)
    (hf : Continuous (fun p : unitInterval × X => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro V hV
  have hW : IsOpen { p : unitInterval × X | f (p.1, Quot.mk r p.2) ∈ V } := hV.preimage hf
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, q⟩ hsq
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  rw [isOpen_prod_iff] at hW
  obtain ⟨Us, Ux, hUs_open, _, hsUs, hxUx, hsub⟩ := hW s x hsq
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset hUs_open hsUs
  let S : Set (Quot r) := { q' | ∀ t ∈ K, f (t, q') ∈ V }
  have hS_open : IsOpen S := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro y hy
    have htube_sub : K ×ˢ ({y} : Set X) ⊆ { p : unitInterval × X | f (p.1, Quot.mk r p.2) ∈ V } := by
      rintro ⟨t, y'⟩ ⟨htK, hy'⟩
      rw [Set.mem_singleton_iff] at hy'
      subst hy'
      exact hy t htK
    obtain ⟨U1, U2, _, hU2_open, hKU1, hyU2, hU12⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton (hV.preimage hf) htube_sub
    refine ⟨U2, fun z hz t htK => hU12 (show (t, z) ∈ U1 ×ˢ U2 from ⟨hKU1 htK, hz⟩), hU2_open, hyU2 rfl⟩
  refine ⟨interior K ×ˢ S, ?_, isOpen_interior.prod hS_open,
    ⟨hK_int, fun t htK => hsub (show (t, x) ∈ Us ×ˢ Ux from ⟨hK_sub htK, hxUx⟩)⟩⟩
  rintro ⟨t, q'⟩ ⟨ht, hq'⟩
  exact hq' t (interior_subset ht)

/-- Straight-line homotopy `|fatBaryLastVertex A| ∘ fatBaryMap A ≃ fatRealProj A`. -/
noncomputable def fatBaryHomotopy (A : SimpSet) :
    ((geomRealMap (fatBaryLastVertex A)).comp (fatBaryMap A)).Homotopy (fatRealProj A) where
  toFun p := Quot.lift
    (fun q : (Σ r : Σ n : ℕ, A.obj n, StdSimplex r.1) =>
      Quot.mk (GeomRealRel A) ⟨q.1, cvx p.1 (lvPt q.2) q.2⟩)
    (fun a b hab => by
      cases hab with
      | glue α hα x t =>
        dsimp only
        have hglue := Quot.sound (GeomRealRel.glue α x (cvx p.1 (lvPt t) t))
        rw [toTopMap_cvx, ← lvPt_toTopMap_inj α hα t] at hglue
        exact hglue) p.2
  continuous_toFun := by
    refine continuous_of_id_prod_quot _ ?_
    rw [continuous_def]
    intro V hV
    have hcov : (fun p : unitInterval × (Σ r : Σ n : ℕ, A.obj n, StdSimplex r.1) =>
        Quot.mk (GeomRealRel A) ⟨p.2.1, cvx p.1 (lvPt p.2.2) p.2.2⟩) ⁻¹' V =
        ⋃ q : Σ n : ℕ, A.obj n,
          (Prod.map id (Sigma.mk q)) ''
            ((fun p : unitInterval × StdSimplex q.1 =>
              Quot.mk (GeomRealRel A) ⟨q, cvx p.1 (lvPt p.2) p.2⟩) ⁻¹' V) := by
      ext ⟨s, ⟨q, t⟩⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply,
        id_eq, Prod.mk.injEq, Sigma.mk.inj_iff]
      constructor
      · intro h; exact ⟨q, s, t, h, rfl, rfl, HEq.rfl⟩
      · rintro ⟨q', s', t', h, rfl, rfl, ht'⟩; cases eq_of_heq ht'; exact h
    rw [hcov]
    refine isOpen_iUnion fun ⟨d, x⟩ => ?_
    have hslice : Continuous (fun p : unitInterval × StdSimplex d =>
        Quot.mk (GeomRealRel A) ⟨⟨d, x⟩, cvx p.1 (lvPt p.2) p.2⟩) := by
      have hcvx : Continuous (fun p : unitInterval × StdSimplex d => cvx p.1 (lvPt p.2) p.2) :=
        continuous_cvx.comp (continuous_fst.prod_mk ((continuous_lvPt.comp continuous_snd).prod_mk continuous_snd))
      exact continuous_quot_mk.comp (continuous_sigmaMk.comp hcvx)
    exact (IsOpenMap.id.prodMap isOpenMap_sigmaMk) _ (hV.preimage hslice)
  map_zero_left q := by
    obtain ⟨⟨⟨d, x⟩, u⟩, rfl⟩ := Quot.exists_rep q
    dsimp only [ContinuousMap.comp_apply, fatBaryMap]
    simp only [ContinuousMap.coe_mk, cvx_zero]
    change Quot.mk (GeomRealRel A) ⟨⟨d, x⟩, lvPt u⟩ =
      Quot.mk (GeomRealRel A)
        ⟨⟨levelDim u, (fatBaryLastVertex A).toFun (levelDim u)
          (fatChainSimplex A x (levelSet u) (levelSet_nonempty u)
            (fun _ _ h => (levelSet_strictMono u).monotone h))⟩,
         levelWeights u⟩
    rw [fatBaryLastVertex_levelChain A x u]
    exact (Quot.sound (GeomRealRel.glue (levelLastVertexHom u) x (levelWeights u))).symm
  map_one_left q := by
    obtain ⟨⟨⟨d, x⟩, u⟩, rfl⟩ := Quot.exists_rep q
    change Quot.mk (GeomRealRel A) ⟨⟨d, x⟩, cvx 1 (lvPt u) u⟩ =
      Quot.mk (GeomRealRel A) ⟨⟨d, x⟩, u⟩
    rw [cvx_one]

/-- Main theorem (`M10M_BROWDER_NONSING_FAT_BARY`): every simplicial set `A` admits a continuous
barycentric subdivision map `e : ‖A‖ → |N(Δ_+ ↓ A)|` with `|d_A| ∘ e ≃ p_A`. -/
theorem fatBarySubdiv : FatBarySubdivStatement := fun A =>
  ⟨fatBaryMap A, ⟨fatBaryHomotopy A⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.Basic
