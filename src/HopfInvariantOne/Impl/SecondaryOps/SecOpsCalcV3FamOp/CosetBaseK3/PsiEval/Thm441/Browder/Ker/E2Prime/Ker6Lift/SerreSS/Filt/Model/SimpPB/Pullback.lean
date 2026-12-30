import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-!
# Universal Property of the Simplicial EM Path-Pullback on Compact Spaces

Proves:
- `simpProdFun S₁ S₂ : GeomReal S₁ → GeomReal S₂ → GeomReal (simpProd S₁ S₂)`,
  continuous on `skSet S₁ L × GeomReal S₂` for levelwise finite `S₁`,
- `isClosedEmbedding_pbIncl` and `mem_range_pbIncl_iff` for `emPathPullbackSimp φ`,
- `pbLiftOfCompact`: unique continuous lift of a compatible pair `(f₁, f₂)` on any compact space
  to `GeomReal (emPathPullbackSimp φ)`.
-/
namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Pullback

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

noncomputable section

/-! ## Section 1: Product Map `|S₁| × |S₂| → |S₁ × S₂|` on Finite Skeleta -/

/-- Simplicial map `S₂ × Δ^k → S₁ × S₂` pairing a fixed `k`-simplex `a : S₁.obj k` on the left. -/
private def simpProdLeftSimp (S₁ S₂ : SimpSet) (k : ℕ) (a : S₁.obj k) :
    SimpMap (simpProd S₂ (stdSimpSet k)) (simpProd S₁ S₂) where
  toFun _ p := (S₁.map p.2 a, p.1)
  naturality α p := by
    apply Prod.ext
    · exact S₁.map_comp α p.2 a
    · rfl

/-- Pairing map `|S₁| → |S₂| → |S₁ × S₂|`. -/
def simpProdFun (S₁ S₂ : SimpSet) : GeomReal S₁ → GeomReal S₂ → GeomReal (simpProd S₁ S₂) :=
  fun e₁ e₂ =>
    Quot.lift (fun p : (Σ q : (Σ d : ℕ, S₁.obj d), StdSimplex q.1) =>
      geomRealMap (simpProdLeftSimp S₁ S₂ p.1.1 p.1.2) (geomRealSimpProd p.1.1 S₂ (p.2, e₂))) (by
      intro a b hrel
      cases hrel with
      | glue α x u =>
        dsimp only
        rw [← geomRealSimpProd_natural S₂ α u e₂, geomRealMap_comp]
        refine Quot.inductionOn (geomRealSimpProd _ S₂ (u, e₂)) fun ⟨⟨m, p⟩, t⟩ => ?_
        have h1 : S₁.map p.2 (S₁.map α x) = S₁.map (p.2 ≫ α) x := (S₁.map_comp p.2 α x).symm
        change Quot.mk (GeomRealRel (simpProd S₁ S₂)) ⟨⟨m, (S₁.map p.2 (S₁.map α x), p.1)⟩, t⟩ =
          Quot.mk (GeomRealRel (simpProd S₁ S₂)) ⟨⟨m, (S₁.map (p.2 ≫ α) x, p.1)⟩, t⟩
        rw [h1]) e₁

lemma simpProdFun_proj1 (S₁ S₂ : SimpSet) (e₁ : GeomReal S₁) (e₂ : GeomReal S₂) :
    geomRealMap (simpProj1 S₁ S₂) (simpProdFun S₁ S₂ e₁ e₂) = e₁ := by
  refine Quot.inductionOn e₁ fun ⟨⟨q, a⟩, w⟩ => ?_
  change geomRealMap (simpProj1 S₁ S₂)
    (geomRealMap (simpProdLeftSimp S₁ S₂ q a) (geomRealSimpProd q S₂ (w, e₂))) = _
  rw [geomRealMap_comp]
  let z := geomRealSimpProd q S₂ (w, e₂)
  have hz2 : stdSimpReal q (geomRealMap (simpProj2 S₂ (stdSimpSet q)) z) = w :=
    geomRealSimpProd_proj2 q S₂ w e₂
  change geomRealMap (simpMapComp (simpProj1 S₁ S₂) (simpProdLeftSimp S₁ S₂ q a)) z = _
  obtain ⟨⟨⟨r, ⟨b, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  rw [← hz] at hz2 ⊢
  dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at hz2
  change Quot.mk (GeomRealRel S₁) ⟨⟨r, S₁.map β a⟩, u⟩ =
    Quot.mk (GeomRealRel S₁) ⟨⟨q, a⟩, w⟩
  rw [← hz2]
  exact Quot.sound (GeomRealRel.glue (S := S₁) β a u)

lemma simpProdFun_proj2 (S₁ S₂ : SimpSet) (e₁ : GeomReal S₁) (e₂ : GeomReal S₂) :
    geomRealMap (simpProj2 S₁ S₂) (simpProdFun S₁ S₂ e₁ e₂) = e₂ := by
  refine Quot.inductionOn e₁ fun ⟨⟨q, a⟩, w⟩ => ?_
  change geomRealMap (simpProj2 S₁ S₂)
    (geomRealMap (simpProdLeftSimp S₁ S₂ q a) (geomRealSimpProd q S₂ (w, e₂))) = _
  rw [geomRealMap_comp]
  exact geomRealSimpProd_proj1 q S₂ w e₂

lemma simpProdFun_mk_same (S₁ S₂ : SimpSet) (q : ℕ) (a₁ : S₁.obj q) (a₂ : S₂.obj q)
    (w : StdSimplex q) :
    simpProdFun S₁ S₂ (Quot.mk (GeomRealRel S₁) ⟨⟨q, a₁⟩, w⟩)
      (Quot.mk (GeomRealRel S₂) ⟨⟨q, a₂⟩, w⟩) =
    Quot.mk (GeomRealRel (simpProd S₁ S₂)) ⟨⟨q, (a₁, a₂)⟩, w⟩ := by
  have hprod : geomRealSimpProd q S₂ (w, Quot.mk (GeomRealRel S₂) ⟨⟨q, a₂⟩, w⟩) =
      Quot.mk (GeomRealRel (simpProd S₂ (stdSimpSet q))) ⟨⟨q, (a₂, 𝟙 (SimplexCategory.mk q))⟩, w⟩ := by
    apply (geomRealSimpProdHomeo q S₂).symm.injective
    rw [Prod.ext_iff]
    constructor
    · change stdSimpReal q (geomRealMap (simpProj2 S₂ (stdSimpSet q)) _) =
        stdSimpReal q (geomRealMap (simpProj2 S₂ (stdSimpSet q)) _)
      rw [geomRealSimpProd_proj2]
      dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk]
      exact (congrFun (congrArg ContinuousMap.toFun (SimplexCategory.toTop.map_id _)) w).symm
    · change geomRealMap (simpProj1 S₂ (stdSimpSet q)) _ =
        geomRealMap (simpProj1 S₂ (stdSimpSet q)) _
      rw [geomRealSimpProd_proj1]; rfl
  change geomRealMap (simpProdLeftSimp S₁ S₂ q a₁) (geomRealSimpProd q S₂ (w, _)) = _
  rw [hprod]
  change Quot.mk (GeomRealRel (simpProd S₁ S₂)) ⟨⟨q, (S₁.map (𝟙 _) a₁, a₂)⟩, w⟩ = _
  rw [S₁.map_id]

lemma simpProdFun_proj_cancel (S₁ S₂ : SimpSet) (z : GeomReal (simpProd S₁ S₂)) :
    simpProdFun S₁ S₂ (geomRealMap (simpProj1 S₁ S₂) z) (geomRealMap (simpProj2 S₁ S₂) z) = z := by
  refine Quot.inductionOn z fun ⟨⟨q, ⟨a₁, a₂⟩⟩, w⟩ => ?_
  exact simpProdFun_mk_same S₁ S₂ q a₁ a₂ w

/-- Continuous restriction of `simpProdFun S₁ S₂` to `skSet S₁ L × GeomReal S₂`. -/
def simpProdSk (S₁ S₂ : SimpSet) (hfin : ∀ d, Finite (S₁.obj d)) (L : ℕ) :
    C(skSet S₁ L × GeomReal S₂, GeomReal (simpProd S₁ S₂)) where
  toFun p := simpProdFun S₁ S₂ p.1.1 p.2
  continuous_toFun := by
    haveI := compactSpace_skPre S₁ hfin L
    have hq := isQuotientMap_prod_map_id (Z := GeomReal S₂)
      (skQuot S₁ L) (continuous_skQuot S₁ L) (surjective_skQuot S₁ L)
    rw [hq.continuous_iff]
    refine continuous_sigma_prod fun p => ?_
    exact (geomRealMap (simpProdLeftSimp S₁ S₂ p.1.1 p.2)).continuous.comp
      (geomRealSimpProd p.1.1 S₂).continuous

lemma continuous_simpProdFun_of_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {S₁ S₂ : SimpSet} (hfin : ∀ d, Finite (S₁.obj d))
    (f₁ : C(Z, GeomReal S₁)) (f₂ : C(Z, GeomReal S₂)) :
    Continuous (fun z => simpProdFun S₁ S₂ (f₁ z) (f₂ z)) := by
  obtain ⟨L, hL⟩ := geomReal_compact_subset_skSet S₁ (Set.range f₁) (isCompact_range f₁.continuous)
  let f₁' : C(Z, skSet S₁ L) := ⟨fun z => ⟨f₁ z, hL ⟨z, rfl⟩⟩, f₁.continuous.subtype_mk _⟩
  exact (simpProdSk S₁ S₂ hfin L).continuous.comp (f₁'.continuous.prod_mk f₂.continuous)

/-! ## Section 2: Closed Embedding of `emPathPullbackSimp φ` -/

/-- Canonical inclusion `emPathPullbackSimp φ ↪ emSimpSet 2 × emPathSimpSet 2`. -/
def pbInclSimp (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    SimpMap (emPathPullbackSimp φ) (simpProd (emSimpSet 2) (emPathSimpSet 2)) where
  toFun _ p := p.1
  naturality _ _ := rfl

lemma finite_emPathPullbackSimp (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (d : ℕ) :
    Finite ((emPathPullbackSimp φ).obj d) := by
  haveI := instFiniteEMCocycle 2 d
  haveI := instFiniteEMCochain 2 d
  change Finite { p : EMCocycle 2 d × EMCochain 2 d // _ }
  infer_instance

lemma pbIncl_nondeg (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ)
    (p : (emPathPullbackSimp φ).obj m) (hnd : ¬ IsDegenerate (emPathPullbackSimp φ) p) :
    ¬ IsDegenerate (simpProd (emSimpSet 2) (emPathSimpSet 2)) ((pbInclSimp φ).toFun m p) := by
  rintro ⟨d, α, q, hdm, hα⟩
  obtain ⟨r, σ, ι, hrle, hσ_surj, _, hfac⟩ := epi_mono_factor α
  have hcomp : (simpProd (emSimpSet 2) (emPathSimpSet 2)).map σ
      ((simpProd (emSimpSet 2) (emPathSimpSet 2)).map ι q) = p.1 := by
    rw [← (simpProd (emSimpSet 2) (emPathSimpSet 2)).map_comp, hfac, hα]; rfl
  obtain ⟨s, hs, _⟩ := exists_section_through σ hσ_surj 0
  let q' := (simpProd (emSimpSet 2) (emPathSimpSet 2)).map ι q
  have hcompat : φ.toFun r q'.1 = (emPathProj 2).toFun r q'.2 := by
    have h1 : (emSimpSet 3).map σ (φ.toFun r q'.1) =
        (emSimpSet 3).map σ ((emPathProj 2).toFun r q'.2) := by
      rw [← φ.naturality, ← (emPathProj 2).naturality]
      have h1' : (emSimpSet 2).map σ q'.1 = p.1.1 := congrArg Prod.fst hcomp
      have h2' : (emPathSimpSet 2).map σ q'.2 = p.1.2 := congrArg Prod.snd hcomp
      rw [h1', h2']
      exact p.2
    have h2 := congrArg ((emSimpSet 3).map s) h1
    rw [← (emSimpSet 3).map_comp, ← (emSimpSet 3).map_comp, hs,
      (emSimpSet 3).map_id, (emSimpSet 3).map_id] at h2
    exact h2
  exact hnd ⟨r, σ, ⟨q', hcompat⟩, lt_of_le_of_lt hrle hdm, Subtype.ext hcomp⟩

private lemma normMap_pbIncl (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (y : GeomReal (emPathPullbackSimp φ)) :
    normMap (simpProd (emSimpSet 2) (emPathSimpSet 2)) (geomRealMap (pbInclSimp φ) y) =
    ⟨(normMap (emPathPullbackSimp φ) y).dim,
     (pbInclSimp φ).toFun (normMap (emPathPullbackSimp φ) y).dim
       (normMap (emPathPullbackSimp φ) y).simplex,
     pbIncl_nondeg φ _ _ (normMap (emPathPullbackSimp φ) y).nondeg,
     (normMap (emPathPullbackSimp φ) y).pt,
     (normMap (emPathPullbackSimp φ) y).pos⟩ := by
  let p := normMap (emPathPullbackSimp φ) y
  have hy : Quot.mk (GeomRealRel (emPathPullbackSimp φ)) ⟨⟨p.dim, p.simplex⟩, p.pt⟩ = y :=
    mk_normMap _ y
  let q : NDPoint (simpProd (emSimpSet 2) (emPathSimpSet 2)) :=
    ⟨p.dim, (pbInclSimp φ).toFun p.dim p.simplex, pbIncl_nondeg φ p.dim p.simplex p.nondeg,
     p.pt, p.pos⟩
  have hid : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk p.dim)) p.pt = p.pt :=
    congrFun (congrArg ContinuousMap.toFun (SimplexCategory.toTop.map_id _)) p.pt
  have hrep : IsNDRep (simpProd (emSimpSet 2) (emPathSimpSet 2))
      ⟨⟨p.dim, (pbInclSimp φ).toFun p.dim p.simplex⟩, p.pt⟩ q :=
    ⟨p.dim, 𝟙 _, p.pt, 𝟙 _, fun _ _ h => h, p.pos, hid, fun i => ⟨i, rfl⟩,
      rfl, hid⟩
  conv_lhs => rw [← hy]
  dsimp only [geomRealMap, ContinuousMap.coe_mk]
  exact isNDRep_unique (Classical.choose_spec (exists_isNDRep _ _)) hrep

lemma isClosedEmbedding_pbIncl (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    Topology.IsClosedEmbedding (geomRealMap (pbInclSimp φ)) := by
  have hinj : Function.Injective (geomRealMap (pbInclSimp φ)) := by
    intro y₁ y₂ h
    have hq := (normMap_pbIncl φ y₁).symm.trans
      ((congrArg (normMap (simpProd (emSimpSet 2) (emPathSimpSet 2))) h).trans
        (normMap_pbIncl φ y₂))
    have hy₁ := mk_normMap (emPathPullbackSimp φ) y₁
    have hy₂ := mk_normMap (emPathPullbackSimp φ) y₂
    rw [← hy₁, ← hy₂]
    generalize normMap (emPathPullbackSimp φ) y₁ = p₁ at hq ⊢
    generalize normMap (emPathPullbackSimp φ) y₂ = p₂ at hq ⊢
    cases p₁ with | mk d₁ s₁ nd₁ t₁ pos₁ =>
    cases p₂ with | mk d₂ s₂ nd₂ t₂ pos₂ =>
    injection hq with hdim hsimp hpt
    subst hdim
    have hsimp' : s₁.1 = s₂.1 := eq_of_heq hsimp
    have hseq : s₁ = s₂ := Subtype.ext hsimp'
    have hteq : t₁ = t₂ := eq_of_heq hpt
    dsimp only
    rw [hseq, hteq]
  have hclosed : IsClosedMap (geomRealMap (pbInclSimp φ)) := by
    intro C hC
    rw [isClosed_coinduced, isClosed_sigma_iff]
    rintro ⟨m, b⟩
    let S := simpProd (emSimpSet 2) (emPathSimpSet 2)
    let cell (t : StdSimplex m) : GeomReal S := Quot.mk (GeomRealRel S) ⟨⟨m, b⟩, t⟩
    change IsClosed (cell ⁻¹' (geomRealMap (pbInclSimp φ) '' C))
    have hEq : cell ⁻¹' (geomRealMap (pbInclSimp φ) '' C) =
        cell ⁻¹' (geomRealMap (pbInclSimp φ) '' (C ∩ skSet (emPathPullbackSimp φ) m)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hyC, hyEq⟩
        refine ⟨y, ⟨hyC, ?_⟩, hyEq⟩
        rw [mem_skSet_iff]
        have hle := normMap_dim_le_of_mk S m b t
        change (normMap S (cell t)).dim ≤ m at hle
        rw [← hyEq, normMap_pbIncl] at hle; exact hle
      · rintro ⟨y, ⟨hyC, _⟩, hyEq⟩; exact ⟨y, hyC, hyEq⟩
    rw [hEq]
    haveI := compactSpace_skSet (emPathPullbackSimp φ) (finite_emPathPullbackSimp φ) m
    have hsk_comp : IsCompact (skSet (emPathPullbackSimp φ) m) := by
      have : skSet (emPathPullbackSimp φ) m =
          Subtype.val '' (Set.univ : Set (skSet (emPathPullbackSimp φ) m)) := by simp
      rw [this]; exact isCompact_univ.image continuous_subtype_val
    have himg_closed : IsClosed (geomRealMap (pbInclSimp φ) '' (C ∩ skSet (emPathPullbackSimp φ) m)) :=
      ((hsk_comp.inter_left hC).image (geomRealMap (pbInclSimp φ)).continuous).isClosed
    exact himg_closed.preimage ((geomRealUnit S).toFun m b : C(StdSimplex m, GeomReal S)).continuous
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (geomRealMap (pbInclSimp φ)).continuous hinj hclosed

lemma mem_range_pbIncl_iff (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (z : GeomReal (simpProd (emSimpSet 2) (emPathSimpSet 2))) :
    z ∈ Set.range (geomRealMap (pbInclSimp φ)) ↔
      geomRealMap φ (geomRealMap (simpProj1 (emSimpSet 2) (emPathSimpSet 2)) z) =
        geomRealMap (emPathProj 2) (geomRealMap (simpProj2 (emSimpSet 2) (emPathSimpSet 2)) z) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine Quot.inductionOn y fun ⟨⟨q, p⟩, w⟩ => ?_
    simp only [geomRealMap, ContinuousMap.coe_mk, pbInclSimp, simpProj1, simpProj2]
    rw [p.2]
  · intro h
    refine Quot.inductionOn z (fun ⟨⟨q, a⟩, u⟩ h => ?_) h
    obtain ⟨r, ι, w, _, hw, hu⟩ := support_decomp u
    have heq : Quot.mk (GeomRealRel (simpProd (emSimpSet 2) (emPathSimpSet 2))) ⟨⟨q, a⟩, u⟩ =
        Quot.mk (GeomRealRel (simpProd (emSimpSet 2) (emPathSimpSet 2)))
          ⟨⟨r, (simpProd (emSimpSet 2) (emPathSimpSet 2)).map ι a⟩, w⟩ := by
      rw [← hu]; exact (Quot.sound (GeomRealRel.glue ι a w)).symm
    rw [heq] at h ⊢
    simp only [geomRealMap, ContinuousMap.coe_mk, simpProj1, simpProj2, simpProd] at h
    have hcompat : φ.toFun r ((emSimpSet 2).map ι a.1) =
        (emPathProj 2).toFun r ((emPathSimpSet 2).map ι a.2) :=
      eq_of_mk_eq_interior hw h
    exact ⟨Quot.mk (GeomRealRel (emPathPullbackSimp φ)) ⟨⟨r, ⟨_, hcompat⟩⟩, w⟩, rfl⟩

/-! ## Section 3: Universal Property on Compact Spaces -/

/-- Unique continuous lift of a compatible pair `(f₁, f₂)` on a compact space `Z` to
`GeomReal (emPathPullbackSimp φ)`. -/
def pbLiftOfCompact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (f₁ : C(Z, emSpace 2)) (f₂ : C(Z, GeomReal (emPathSimpSet 2)))
    (hcomm : ∀ z, geomRealMap φ (f₁ z) = geomRealMap (emPathProj 2) (f₂ z)) :
    C(Z, GeomReal (emPathPullbackSimp φ)) where
  toFun z :=
    ((mem_range_pbIncl_iff φ (simpProdFun (emSimpSet 2) (emPathSimpSet 2) (f₁ z) (f₂ z))).mpr (by
      rw [simpProdFun_proj1, simpProdFun_proj2]; exact hcomm z)).choose
  continuous_toFun := by
    rw [(isClosedEmbedding_pbIncl φ).isEmbedding.continuous_iff]
    have hfun : (fun z => geomRealMap (pbInclSimp φ)
        (((mem_range_pbIncl_iff φ (simpProdFun (emSimpSet 2) (emPathSimpSet 2) (f₁ z) (f₂ z))).mpr (by
          rw [simpProdFun_proj1, simpProdFun_proj2]; exact hcomm z)).choose)) =
        (fun z => simpProdFun (emSimpSet 2) (emPathSimpSet 2) (f₁ z) (f₂ z)) := by
      funext z
      exact ((mem_range_pbIncl_iff φ (simpProdFun (emSimpSet 2) (emPathSimpSet 2) (f₁ z) (f₂ z))).mpr (by
        rw [simpProdFun_proj1, simpProdFun_proj2]; exact hcomm z)).choose_spec
    change Continuous (fun z => geomRealMap (pbInclSimp φ) _)
    rw [hfun]
    exact continuous_simpProdFun_of_compact (fun d => instFiniteEMCocycle 2 d) f₁ f₂

lemma pbLiftOfCompact_incl {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (f₁ : C(Z, emSpace 2)) (f₂ : C(Z, GeomReal (emPathSimpSet 2)))
    (hcomm : ∀ z, geomRealMap φ (f₁ z) = geomRealMap (emPathProj 2) (f₂ z)) (z : Z) :
    geomRealMap (pbInclSimp φ) (pbLiftOfCompact φ f₁ f₂ hcomm z) =
      simpProdFun (emSimpSet 2) (emPathSimpSet 2) (f₁ z) (f₂ z) :=
  ((mem_range_pbIncl_iff φ (simpProdFun (emSimpSet 2) (emPathSimpSet 2) (f₁ z) (f₂ z))).mpr (by
    rw [simpProdFun_proj1, simpProdFun_proj2]; exact hcomm z)).choose_spec

lemma pbLiftOfCompact_proj {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (f₁ : C(Z, emSpace 2)) (f₂ : C(Z, GeomReal (emPathSimpSet 2)))
    (hcomm : ∀ z, geomRealMap φ (f₁ z) = geomRealMap (emPathProj 2) (f₂ z)) (z : Z) :
    geomRealMap (emPathPullbackProj φ) (pbLiftOfCompact φ f₁ f₂ hcomm z) = f₁ z := by
  have hfac : emPathPullbackProj φ =
      simpMapComp (simpProj1 (emSimpSet 2) (emPathSimpSet 2)) (pbInclSimp φ) := rfl
  rw [hfac, ← geomRealMap_comp, pbLiftOfCompact_incl, simpProdFun_proj1]

lemma pbLiftOfCompact_toPath {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (f₁ : C(Z, emSpace 2)) (f₂ : C(Z, GeomReal (emPathSimpSet 2)))
    (hcomm : ∀ z, geomRealMap φ (f₁ z) = geomRealMap (emPathProj 2) (f₂ z)) (z : Z) :
    geomRealMap (emPathPullbackToPath φ) (pbLiftOfCompact φ f₁ f₂ hcomm z) = f₂ z := by
  have hfac : emPathPullbackToPath φ =
      simpMapComp (simpProj2 (emSimpSet 2) (emPathSimpSet 2)) (pbInclSimp φ) := rfl
  rw [hfac, ← geomRealMap_comp, pbLiftOfCompact_incl, simpProdFun_proj2]

lemma pbLiftOfCompact_unique {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (f₁ : C(Z, emSpace 2)) (f₂ : C(Z, GeomReal (emPathSimpSet 2)))
    (hcomm : ∀ z, geomRealMap φ (f₁ z) = geomRealMap (emPathProj 2) (f₂ z))
    (z : Z) (y : GeomReal (emPathPullbackSimp φ))
    (h₁ : geomRealMap (emPathPullbackProj φ) y = f₁ z)
    (h₂ : geomRealMap (emPathPullbackToPath φ) y = f₂ z) :
    y = pbLiftOfCompact φ f₁ f₂ hcomm z := by
  apply (isClosedEmbedding_pbIncl φ).injective
  rw [pbLiftOfCompact_incl, ← h₁, ← h₂]
  have hfac1 : emPathPullbackProj φ =
      simpMapComp (simpProj1 (emSimpSet 2) (emPathSimpSet 2)) (pbInclSimp φ) := rfl
  have hfac2 : emPathPullbackToPath φ =
      simpMapComp (simpProj2 (emSimpSet 2) (emPathSimpSet 2)) (pbInclSimp φ) := rfl
  rw [hfac1, hfac2, ← geomRealMap_comp, ← geomRealMap_comp, simpProdFun_proj_cancel]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Pullback
