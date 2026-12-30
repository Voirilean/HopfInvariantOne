import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.EZUnique
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat

/-!
# Barycentric Subdivision Map `b : |B| → |sd(B)|`

Constructs the continuous map `barycentricMap B hBfin hBns : C(GeomReal B, GeomReal (complexSimpSet (sdComplex B hBfin)))`
for any finite non-singular simplicial set `B`, using the canonical superlevel chains on
non-degenerate simplices, chamber-wise continuity, and Eilenberg–Zilber uniqueness.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.BarycentricMap

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.EZUnique
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelNat

private lemma subFace_congr {B : SimpSet} (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B)
    {S₁ S₂ : Finset (Fin (y.1.1 + 1))} {h₁ : S₁.Nonempty} {h₂ : S₂.Nonempty} (h : S₁ = S₂) :
    subFace hBns y S₁ h₁ = subFace hBns y S₂ h₂ := by
  subst h; rfl

/-- Helper to equate two points in `GeomReal X` with equal simplex dimensions. -/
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

/-- Canonical barycentric subdivision map on a single non-degenerate simplex `y`. -/
noncomputable def b_nd {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B) (u : StdSimplex y.1.1) :
    GeomReal (complexSimpSet (sdComplex B hBfin)) :=
  Quot.mk (GeomRealRel (complexSimpSet (sdComplex B hBfin)))
    ⟨⟨levelDim u, chainSimplex hBfin hBns y (levelSet u) (levelSet_nonempty u)
        (fun _ _ h => (levelSet_strictMono u).monotone h)⟩,
     levelWeights u⟩

/-- On each closed chamber `chamber π`, `b_nd y u` equals the chamber simplex with `chamberWeights`. -/
lemma b_nd_eq_chamber {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B)
    (π : Equiv.Perm (Fin (y.1.1 + 1))) (u : StdSimplex y.1.1) (hu : u ∈ chamber π) :
    b_nd hBfin hBns y u =
      Quot.mk (GeomRealRel (complexSimpSet (sdComplex B hBfin)))
        ⟨⟨y.1.1, chainSimplex hBfin hBns y (chamberSet π) (chamberSet_nonempty π)
            (fun _ _ h => chamberSet_mono π h)⟩,
         chamberWeights π u hu⟩ := by
  let K := sdComplex B hBfin
  have hface :
      (complexSimpSet K).map (levelIdxHom u)
        (chainSimplex hBfin hBns y (chamberSet π) (chamberSet_nonempty π)
          (fun _ _ h => chamberSet_mono π h)) =
      chainSimplex hBfin hBns y (levelSet u) (levelSet_nonempty u)
        (fun _ _ h => (levelSet_strictMono u).monotone h) := by
    apply Subtype.ext
    ext m
    exact subFace_congr hBns y (chamberSet_levelIdxHom π u hu m)
  unfold b_nd
  rw [← hface, ← toTopMap_levelWeights π u hu]
  exact Quot.sound (GeomRealRel.glue (levelIdxHom u) _ (levelWeights u))

lemma continuous_b_nd {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B) :
    Continuous (b_nd hBfin hBns y) := by
  let K := sdComplex B hBfin
  rw [continuous_iff_isClosed]
  intro F hF
  let sπ : Equiv.Perm (Fin (y.1.1 + 1)) → (complexSimpSet K).obj y.1.1 := fun π =>
    chainSimplex hBfin hBns y (chamberSet π) (chamberSet_nonempty π)
      (fun _ _ h => chamberSet_mono π h)
  let gπ : ∀ π : Equiv.Perm (Fin (y.1.1 + 1)), chamber π → GeomReal (complexSimpSet K) :=
    fun π u => Quot.mk (GeomRealRel (complexSimpSet K)) ⟨⟨y.1.1, sπ π⟩, chamberWeights π u.1 u.2⟩
  have hcov : b_nd hBfin hBns y ⁻¹' F =
      ⋃ π : Equiv.Perm (Fin (y.1.1 + 1)), Subtype.val '' (gπ π ⁻¹' F) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro huF
      obtain ⟨π, hπ⟩ := exists_chamber u
      refine ⟨π, ⟨u, hπ⟩, ?_, rfl⟩
      show Quot.mk (GeomRealRel (complexSimpSet K)) ⟨⟨y.1.1, sπ π⟩, chamberWeights π u hπ⟩ ∈ F
      rw [← b_nd_eq_chamber hBfin hBns y π u hπ]
      exact huF
    · rintro ⟨π, ⟨v, hv⟩, hvF, rfl⟩
      rw [b_nd_eq_chamber hBfin hBns y π v hv]
      exact hvF
  rw [hcov]
  refine isClosed_iUnion_of_finite fun π => ?_
  have hgπ_cont : Continuous (gπ π) := by
    have hw : Continuous (fun u : chamber π => chamberWeights π u.1 u.2) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      exact (continuous_chamberWeightFun π k).comp continuous_subtype_val
    have hpre : Continuous (fun u : chamber π =>
        (⟨⟨y.1.1, sπ π⟩, chamberWeights π u.1 u.2⟩ :
          Σ p : Σ n, (complexSimpSet K).obj n, StdSimplex p.1)) :=
      continuous_sigmaMk.comp hw
    exact continuous_quot_mk.comp hpre
  exact (isClosed_chamber π).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hgπ_cont)

/-- Naturality of `b_nd` under injective simplicial operators `ι : [r] ↪ [y.dim]`. -/
lemma b_nd_toTopMap_inj {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B)
    {r : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk y.1.1)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) :
    b_nd hBfin hBns y (SimplexCategory.toTop.map ι u) =
      b_nd hBfin hBns ⟨⟨r, B.map ι y.1.2⟩, face_nondeg hBns ι hι y.1.2 y.2⟩ u := by
  let y' : NonDegSimp B := ⟨⟨r, B.map ι y.1.2⟩, face_nondeg hBns ι hι y.1.2 y.2⟩
  let v := SimplexCategory.toTop.map ι u
  have hd : levelDim v = levelDim u := levelDim_toTopMap_inj ι hι u
  unfold b_nd
  refine geomReal_mk_eq hd _ _ _ _ ?_ ?_
  · apply Subtype.ext
    ext m
    have hval : (eqToHom (congrArg SimplexCategory.mk hd.symm)).toOrderHom m =
        m.cast (by simp [hd]) := by
      have haux : ∀ {a b : ℕ} (h : a = b) (x : Fin (a + 1)),
          ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom x).1 = x.1 := by
        intro a b h; subst h; intro x; rfl
      exact Fin.ext (haux hd.symm m)
    have hset : levelSet v ((eqToHom (congrArg SimplexCategory.mk hd.symm)).toOrderHom m) =
        (levelSet u m).image ι.toOrderHom := by
      rw [hval]
      exact levelSet_toTopMap_inj ι hι u m
    exact (subFace_congr hBns y hset).trans
      (subFace_face_comp hBns y ι hι (levelSet u m) (levelSet_nonempty u m))
  · apply Subtype.ext
    funext m
    have htop_eq : ∀ {a b : ℕ} (h : a = b) (w : StdSimplex a) (j : Fin (b + 1)),
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)) w).1 j =
          w.1 (j.cast (by simp [h])) := by
      intro a b h; subst h; intro w j
      have hid : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk a)) w = w := by
        rw [CategoryTheory.Functor.map_id]; rfl
      simpa [eqToHom_refl] using congrArg (fun p : StdSimplex a => p.1 j) hid
    exact (htop_eq hd (levelWeights v) m).trans (levelWeightFun_toTopMap_inj ι hι u m)

/-- Pre-quotient barycentric subdivision map on `Σ p : Σ n, B.obj n, StdSimplex p.1`. -/
noncomputable def bPre {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (p : Σ q : Σ n, B.obj n, StdSimplex q.1) :
    GeomReal (complexSimpSet (sdComplex B hBfin)) :=
  let hdec := nondeg_decomp B p.1.2
  let r := Classical.choose hdec
  let hdec1 := Classical.choose_spec hdec
  let σ := Classical.choose hdec1
  let hdec2 := Classical.choose_spec hdec1
  let y := Classical.choose hdec2
  let hy := (isDegenerateSimp_iff_isDegenerate B y).not.mpr (Classical.choose_spec hdec2).2.1
  b_nd hBfin hBns ⟨⟨r, y⟩, hy⟩ (SimplexCategory.toTop.map σ p.2)

lemma bPre_eq_of_decomp {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) {m r : ℕ} (x : B.obj m) (t : StdSimplex m)
    (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk r) (y : B.obj r)
    (hσ : Function.Surjective σ.toOrderHom) (hy : ¬ IsDegenerateSimp B y)
    (hxy : B.map σ y = x) :
    bPre hBfin hBns ⟨⟨m, x⟩, t⟩ =
      b_nd hBfin hBns ⟨⟨r, y⟩, hy⟩ (SimplexCategory.toTop.map σ t) := by
  unfold bPre
  dsimp only
  generalize_proofs hdec
  let r0 := Classical.choose hdec
  let hdec1 := Classical.choose_spec hdec
  let σ0 := Classical.choose hdec1
  let hdec2 := Classical.choose_spec hdec1
  let y0 := Classical.choose hdec2
  have hspec := Classical.choose_spec hdec2
  have huniq := eilenberg_zilber_unique B
    σ0 y0 hspec.1 hspec.2.1
    σ y hσ ((isDegenerateSimp_iff_isDegenerate B y).not.mp hy)
    (hspec.2.2.trans hxy.symm)
  rcases huniq with ⟨hr, hσeq, hyeq⟩
  cases hr
  simp only [eqToHom_refl, Category.comp_id, B.map_id] at hσeq hyeq
  subst hσeq
  subst hyeq
  rfl

/-- The continuous barycentric subdivision map `b : |B| → |sd(B)|`. -/
noncomputable def barycentricMap (B : SimpSet) (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) :
    C(GeomReal B, GeomReal (complexSimpSet (sdComplex B hBfin))) where
  toFun := Quot.lift (bPre hBfin hBns) fun p q hpq => by
    cases hpq with
    | glue α x t =>
      obtain ⟨rx, σx, yx, hσx, hyx_deg, hxyx⟩ := nondeg_decomp B x
      have hyx : ¬ IsDegenerateSimp B yx :=
        (isDegenerateSimp_iff_isDegenerate B yx).not.mpr hyx_deg
      obtain ⟨r, τ, ι, _, hτ, hι, hfac⟩ := epi_mono_factor (α ≫ σx)
      have hnd : ¬ IsDegenerateSimp B (B.map ι yx) := face_nondeg hBns ι hι yx hyx
      have hdecomp_left : B.map τ (B.map ι yx) = B.map α x := by
        rw [← B.map_comp, hfac, B.map_comp, hxyx]
      rw [bPre_eq_of_decomp hBfin hBns (B.map α x) t τ (B.map ι yx) hτ hnd hdecomp_left]
      rw [bPre_eq_of_decomp hBfin hBns x (SimplexCategory.toTop.map α t) σx yx hσx hyx hxyx]
      have htop : SimplexCategory.toTop.map σx (SimplexCategory.toTop.map α t) =
          SimplexCategory.toTop.map ι (SimplexCategory.toTop.map τ t) := by
        calc
          SimplexCategory.toTop.map σx (SimplexCategory.toTop.map α t)
              = SimplexCategory.toTop.map (α ≫ σx) t := by
                  rw [Functor.map_comp]; rfl
          _ = SimplexCategory.toTop.map (τ ≫ ι) t := by rw [← hfac]
          _ = SimplexCategory.toTop.map ι (SimplexCategory.toTop.map τ t) := by
                rw [Functor.map_comp]; rfl
      rw [htop, b_nd_toTopMap_inj hBfin hBns ⟨⟨rx, yx⟩, hyx⟩ ι hι]
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    rw [continuous_sigma_iff]
    intro ⟨m, x⟩
    obtain ⟨rx, σx, yx, hσx, hyx_deg, hxyx⟩ := nondeg_decomp B x
    have hyx : ¬ IsDegenerateSimp B yx :=
      (isDegenerateSimp_iff_isDegenerate B yx).not.mpr hyx_deg
    have hfun : (fun t : StdSimplex m => bPre hBfin hBns ⟨⟨m, x⟩, t⟩) =
        fun t => b_nd hBfin hBns ⟨⟨rx, yx⟩, hyx⟩ (SimplexCategory.toTop.map σx t) := by
      funext t
      exact bPre_eq_of_decomp hBfin hBns x t σx yx hσx hyx hxyx
    rw [hfun]
    exact (continuous_b_nd hBfin hBns ⟨⟨rx, yx⟩, hyx⟩).comp (SimplexCategory.toTop.map σx).continuous

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.BarycentricMap
