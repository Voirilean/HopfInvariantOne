import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.BarycentricMap
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Straight-Line Homotopy `|d| ∘ b ≃ id` for Barycentric Subdivision

Proves `(geomRealMap (lastVertexMap B hBfin hBns)) (b_nd y u) = Quot.mk _ ⟨⟨y.dim, y⟩, lvPt u⟩`
and constructs the straight-line homotopy
`((geomRealMap (lastVertexMap B hBfin hBns)).comp (barycentricMap B hBfin hBns)).Homotopy (ContinuousMap.id (GeomReal B))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexHomotopy

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.EZUnique
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.BarycentricMap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt

/-- Whitehead's lemma for `unitInterval × Quot r`: `id × Quot.mk r` is a quotient map. -/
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

/-- Action of `|lastVertexMap| ∘ b_nd` on a non-degenerate simplex `y`. -/
lemma lastVertexMap_b_nd {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B) (u : StdSimplex y.1.1) :
    geomRealMap (lastVertexMap B hBfin hBns) (b_nd hBfin hBns y u) =
      Quot.mk (GeomRealRel B) ⟨⟨y.1.1, y.1.2⟩, lvPt u⟩ := by
  let s := chainSimplex hBfin hBns y (levelSet u) (levelSet_nonempty u)
    (fun _ _ h => (levelSet_strictMono u).monotone h)
  have hcomm : lastVertexHom B hBfin hBns s ≫
      subFaceHom (levelSet u (Fin.last (levelDim u))) (levelSet_nonempty u _) =
      levelLastVertexHom u := by
    apply SimplexCategory.Hom.ext
    ext m
    have hface_eq : faceHom (simplex_chain_faceLE B hBfin s (Fin.le_last m)) ≫
        subFaceHom (levelSet u (Fin.last (levelDim u))) (levelSet_nonempty u _) =
        subFaceHom (levelSet u m) (levelSet_nonempty u m) := by
      apply face_hom_unique hBns _ _ y.1.2 y.2
      rw [B.map_comp]
      exact faceHom_map (simplex_chain_faceLE B hBfin s (Fin.le_last m))
    have hpt := congrArg
      (fun (g : SimplexCategory.mk ((levelSet u m).card - 1) ⟶ SimplexCategory.mk y.1.1) =>
        g.toOrderHom (Fin.last ((levelSet u m).card - 1))) hface_eq
    dsimp only [lastVertexHom, levelLastVertexHom] at hpt ⊢
    rw [subFaceHom_last] at hpt
    exact congrArg Fin.val hpt
  change Quot.mk (GeomRealRel B)
      ⟨⟨levelDim u, (lastVertexMap B hBfin hBns).toFun (levelDim u) s⟩, levelWeights u⟩ = _
  have hsimp : (lastVertexMap B hBfin hBns).toFun (levelDim u) s =
      B.map (levelLastVertexHom u) y.1.2 := by
    dsimp only [lastVertexMap]
    change B.map (lastVertexHom B hBfin hBns s)
        (B.map (subFaceHom (levelSet u (Fin.last (levelDim u))) (levelSet_nonempty u _)) y.1.2) = _
    rw [← B.map_comp, hcomm]
  rw [hsimp]
  exact Quot.sound (GeomRealRel.glue (levelLastVertexHom u) y.1.2 (levelWeights u))

/-- Pre-quotient straight-line homotopy on `unitInterval × (Σ q : Σ n, B.obj n, StdSimplex q.1)`. -/
noncomputable def hPre {B : SimpSet} (s : unitInterval)
    (p : Σ q : Σ n, B.obj n, StdSimplex q.1) : GeomReal B :=
  let hdec := nondeg_decomp B p.1.2
  let r := Classical.choose hdec
  let hdec1 := Classical.choose_spec hdec
  let σ := Classical.choose hdec1
  let hdec2 := Classical.choose_spec hdec1
  let y := Classical.choose hdec2
  let u := SimplexCategory.toTop.map σ p.2
  Quot.mk (GeomRealRel B) ⟨⟨r, y⟩, cvx s (lvPt u) u⟩

lemma hPre_eq_of_decomp {B : SimpSet} (s : unitInterval) {m r : ℕ} (x : B.obj m) (t : StdSimplex m)
    (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk r) (y : B.obj r)
    (hσ : Function.Surjective σ.toOrderHom) (hy : ¬ IsDegenerate B y) (hxy : B.map σ y = x) :
    hPre s ⟨⟨m, x⟩, t⟩ =
      Quot.mk (GeomRealRel B)
        ⟨⟨r, y⟩, cvx s (lvPt (SimplexCategory.toTop.map σ t)) (SimplexCategory.toTop.map σ t)⟩ := by
  unfold hPre
  dsimp only
  generalize_proofs hdec
  let r0 := Classical.choose hdec
  let hdec1 := Classical.choose_spec hdec
  let σ0 := Classical.choose hdec1
  let hdec2 := Classical.choose_spec hdec1
  let y0 := Classical.choose hdec2
  have hspec := Classical.choose_spec hdec2
  have huniq := eilenberg_zilber_unique B σ0 y0 hspec.1 hspec.2.1 σ y hσ hy
    (hspec.2.2.trans hxy.symm)
  rcases huniq with ⟨hr, hσeq, hyeq⟩
  cases hr
  simp only [eqToHom_refl, Category.comp_id, B.map_id] at hσeq hyeq
  subst hσeq
  subst hyeq
  rfl

/-- The straight-line homotopy `|lastVertexMap| ∘ b ≃ id` on `GeomReal B`. -/
noncomputable def lastVertexHomotopy (B : SimpSet) (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) :
    ((geomRealMap (lastVertexMap B hBfin hBns)).comp (barycentricMap B hBfin hBns)).Homotopy
      (ContinuousMap.id (GeomReal B)) where
  toFun p := Quot.lift (hPre p.1) (fun a b hab => by
    cases hab with
    | glue α x t =>
      obtain ⟨rx, σx, yx, hσx, hyx_deg, hxyx⟩ := nondeg_decomp B x
      have hyx : ¬ IsDegenerateSimp B yx :=
        (isDegenerateSimp_iff_isDegenerate B yx).not.mpr hyx_deg
      obtain ⟨r, τ, ι, _, hτ, hι, hfac⟩ := epi_mono_factor (α ≫ σx)
      have hnd : ¬ IsDegenerate B (B.map ι yx) :=
        (isDegenerateSimp_iff_isDegenerate B _).not.mp (face_nondeg hBns ι hι yx hyx)
      have hdecomp_left : B.map τ (B.map ι yx) = B.map α x := by
        rw [← B.map_comp, hfac, B.map_comp, hxyx]
      rw [hPre_eq_of_decomp p.1 (B.map α x) t τ (B.map ι yx) hτ hnd hdecomp_left]
      rw [hPre_eq_of_decomp p.1 x (SimplexCategory.toTop.map α t) σx yx hσx hyx_deg hxyx]
      have htop : SimplexCategory.toTop.map σx (SimplexCategory.toTop.map α t) =
          SimplexCategory.toTop.map ι (SimplexCategory.toTop.map τ t) := by
        calc
          SimplexCategory.toTop.map σx (SimplexCategory.toTop.map α t)
              = SimplexCategory.toTop.map (α ≫ σx) t := by
                  rw [CategoryTheory.Functor.map_comp]; rfl
          _ = SimplexCategory.toTop.map (τ ≫ ι) t := by rw [← hfac]
          _ = SimplexCategory.toTop.map ι (SimplexCategory.toTop.map τ t) := by
                rw [CategoryTheory.Functor.map_comp]; rfl
      rw [htop]
      let u := SimplexCategory.toTop.map τ t
      have hglue := Quot.sound (GeomRealRel.glue ι yx (cvx p.1 (lvPt u) u))
      rw [toTopMap_cvx, ← lvPt_toTopMap_inj ι hι u] at hglue
      exact hglue) p.2
  continuous_toFun := by
    refine continuous_of_id_prod_quot _ ?_
    rw [continuous_def]
    intro V hV
    have hcov : (fun p : unitInterval × (Σ q : Σ n, B.obj n, StdSimplex q.1) => hPre p.1 p.2) ⁻¹' V =
        ⋃ q : Σ n, B.obj n,
          (Prod.map id (Sigma.mk q)) ''
            ((fun p : unitInterval × StdSimplex q.1 => hPre p.1 ⟨q, p.2⟩) ⁻¹' V) := by
      ext ⟨s, ⟨q, t⟩⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply,
        id_eq, Prod.mk.injEq, Sigma.mk.inj_iff]
      constructor
      · intro h
        exact ⟨q, s, t, h, rfl, rfl, HEq.rfl⟩
      · rintro ⟨q', s', t', h, rfl, rfl, ht'⟩
        cases eq_of_heq ht'
        exact h
    rw [hcov]
    refine isOpen_iUnion fun ⟨m, x⟩ => ?_
    obtain ⟨rx, σx, yx, hσx, hyx_deg, hxyx⟩ := nondeg_decomp B x
    have hslice : Continuous (fun p : unitInterval × StdSimplex m => hPre p.1 ⟨⟨m, x⟩, p.2⟩) := by
      have hfun : (fun p : unitInterval × StdSimplex m => hPre p.1 ⟨⟨m, x⟩, p.2⟩) =
          fun p => Quot.mk (GeomRealRel B)
            ⟨⟨rx, yx⟩, cvx p.1 (lvPt (SimplexCategory.toTop.map σx p.2))
              (SimplexCategory.toTop.map σx p.2)⟩ := by
        funext p
        exact hPre_eq_of_decomp p.1 x p.2 σx yx hσx hyx_deg hxyx
      rw [hfun]
      have hu : Continuous (fun p : unitInterval × StdSimplex m =>
          SimplexCategory.toTop.map σx p.2) :=
        (SimplexCategory.toTop.map σx).continuous.comp continuous_snd
      have hcvx : Continuous (fun p : unitInterval × StdSimplex m =>
          cvx p.1 (lvPt (SimplexCategory.toTop.map σx p.2))
            (SimplexCategory.toTop.map σx p.2)) :=
        continuous_cvx.comp (continuous_fst.prod_mk ((continuous_lvPt.comp hu).prod_mk hu))
      exact continuous_quot_mk.comp (continuous_sigmaMk.comp hcvx)
    exact (IsOpenMap.id.prodMap isOpenMap_sigmaMk) _ (hV.preimage hslice)
  map_zero_left q := by
    obtain ⟨⟨⟨m, x⟩, t⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨rx, σx, yx, hσx, hyx_deg, hxyx⟩ := nondeg_decomp B x
    have hyx : ¬ IsDegenerateSimp B yx :=
      (isDegenerateSimp_iff_isDegenerate B yx).not.mpr hyx_deg
    dsimp only [ContinuousMap.comp_apply, barycentricMap]
    simp only [ContinuousMap.coe_mk]
    change hPre 0 ⟨⟨m, x⟩, t⟩ =
      geomRealMap (lastVertexMap B hBfin hBns) (bPre hBfin hBns ⟨⟨m, x⟩, t⟩)
    rw [hPre_eq_of_decomp 0 x t σx yx hσx hyx_deg hxyx, cvx_zero]
    rw [bPre_eq_of_decomp hBfin hBns x t σx yx hσx hyx hxyx]
    exact (lastVertexMap_b_nd hBfin hBns ⟨⟨rx, yx⟩, hyx⟩ (SimplexCategory.toTop.map σx t)).symm
  map_one_left q := by
    obtain ⟨⟨⟨m, x⟩, t⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨rx, σx, yx, hσx, hyx_deg, hxyx⟩ := nondeg_decomp B x
    change hPre 1 ⟨⟨m, x⟩, t⟩ = Quot.mk (GeomRealRel B) ⟨⟨m, x⟩, t⟩
    rw [hPre_eq_of_decomp 1 x t σx yx hσx hyx_deg hxyx, cvx_one, ← hxyx]
    exact (Quot.sound (GeomRealRel.glue σx yx t)).symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexHomotopy
