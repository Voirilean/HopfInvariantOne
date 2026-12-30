import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.EilenbergZilber

/-!
# Closed Faces and Skeleton Closedness in `GeomReal S`

Defines `sk`, `charMap`, closed faces `faceClosed`, `faceRestrict`, `faceMapProj`, `facePreimage`,
and proves `isClosed_sk`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- The `k`-skeleton of `GeomReal S`. -/
def sk (S : SimpSet) (k : ℕ) : Set (GeomReal S) :=
  { z : GeomReal S | ∃ (d : ℕ) (_ : d ≤ k) (w : S.obj d) (t : StdSimplex d),
      Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t⟩ = z }

/-- Open-cell characteristic map `Δ̊^k → |S|` for a simplex `x : S.obj k`. -/
def charMap (S : SimpSet) {k : ℕ} (x : S.obj k) : StdSimplexInt k → GeomReal S :=
  fun t => Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩

lemma continuous_charMap (S : SimpSet) {k : ℕ} (x : S.obj k) : Continuous (charMap S x) :=
  continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun q : (Σ n : ℕ, S.obj n) => StdSimplex q.1)
      (i := ⟨k, x⟩)).comp continuous_subtype_val)

lemma charMap_injective (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x) :
    Function.Injective (charMap S x) := by
  intro t₁ t₂ h
  have hnf := congrArg (geomRealNF S) h
  dsimp only [charMap] at hnf
  rw [geomRealNF_nonDeg S x hx t₁, geomRealNF_nonDeg S x hx t₂] at hnf
  exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hnf).2)).2

lemma mem_sk_iff (S : SimpSet) (k : ℕ) (z : GeomReal S) :
    z ∈ sk S k ↔ (geomRealNF S z).1 ≤ k := by
  constructor
  · rintro ⟨d, hd, w, t, rfl⟩
    exact le_trans (geomRealNF_dim_le S w t) hd
  · intro h
    exact ⟨(geomRealNF S z).1, h, (geomRealNF S z).2.1.1, (geomRealNF S z).2.2.1,
      geomRealNF_mk_eq S z⟩

/-- `SimplexCategory.mk r ⟶ SimplexCategory.mk m` is finite. -/
instance finite_simplexHom (r m : ℕ) :
    Finite (SimplexCategory.mk r ⟶ SimplexCategory.mk m) :=
  Finite.of_injective (fun α : SimplexCategory.mk r ⟶ SimplexCategory.mk m =>
    (α.toOrderHom : Fin (r + 1) → Fin (m + 1))) (by
    intro α β h
    apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val (congrFun h i))

/-- Closed face of `StdSimplex m` supported on the image of `ι : [r] → [m]`. -/
def faceClosed {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) : Set (StdSimplex m) :=
  { t : StdSimplex m | ∀ j : Fin (m + 1), (∀ i : Fin (r + 1), ι.toOrderHom i ≠ j) → t.1 j = 0 }

lemma isClosed_faceClosed {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) :
    IsClosed (faceClosed ι) := by
  have heq : faceClosed ι = ⋂ (j : Fin (m + 1)) (_ : ∀ i : Fin (r + 1), ι.toOrderHom i ≠ j),
      { t : StdSimplex m | t.1 j = 0 } := by
    ext t; simp [faceClosed]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

/-- Restrict a point in `faceClosed ι` to `StdSimplex r`. -/
noncomputable def faceRestrict {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (t : faceClosed ι) : StdSimplex r :=
  ⟨fun i => t.1.1 (ι.toOrderHom i), by
    have h1 : ∑ i : Fin (r + 1), t.1.1 (ι.toOrderHom i) =
        ∑ j ∈ Finset.univ.image ι.toOrderHom, t.1.1 j := by
      rw [Finset.sum_image (fun a _ b _ hab => hι hab)]; rfl
    have h2 : ∑ j ∈ Finset.univ.image ι.toOrderHom, t.1.1 j =
        ∑ j : Fin (m + 1), t.1.1 j := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      apply t.2 j
      intro i hi
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    exact h1.trans (h2.trans t.1.2)⟩

lemma continuous_faceRestrict {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) :
    Continuous (faceRestrict ι hι) := by
  unfold faceRestrict
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_apply (ι.toOrderHom i)).comp
    (continuous_subtype_val.comp (continuous_subtype_val (p := (· ∈ faceClosed ι))))

lemma toTopMap_faceRestrict {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (t : faceClosed ι) :
    SimplexCategory.toTop.map ι (faceRestrict ι hι t) = t.1 := by
  apply Subtype.ext; funext j
  rw [toTopMap_apply]
  by_cases hj : ∃ i : Fin (r + 1), ι.toOrderHom i = j
  · obtain ⟨i₀, hi₀⟩ := hj
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j),
        (faceRestrict ι hι t).1 i) = (faceRestrict ι hι t).1 i₀ := by
      apply Finset.sum_eq_single i₀
      · intro i hi hne; exact absurd (hι ((Finset.mem_filter.mp hi).2.trans hi₀.symm)) hne
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
    rw [hsum]
    change t.1.1 (ι.toOrderHom i₀) = t.1.1 j
    rw [hi₀]
  · have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j),
        (faceRestrict ι hι t).1 i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ hj
    rw [hsum]
    exact (t.2 j (fun i hi => hj ⟨i, hi⟩)).symm

/-- Continuous projection from `faceClosed ι` to `StdSimplex d` along `σ : [r] → [d]`. -/
noncomputable def faceMapProj {r m d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d) :
    faceClosed ι → StdSimplex d :=
  fun t => SimplexCategory.toTop.map σ (faceRestrict ι hι t)

lemma continuous_faceMapProj {r m d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d) :
    Continuous (faceMapProj ι hι σ) :=
  (SimplexCategory.toTop.map σ).continuous.comp (continuous_faceRestrict ι hι)

/-- Subset of `StdSimplex m` supported on `ι` whose `σ`-projection lands in `K ⊆ StdSimplex d`. -/
def facePreimage {r m d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (K : Set (StdSimplex d)) : Set (StdSimplex m) :=
  Subtype.val '' (faceMapProj ι hι σ ⁻¹' K)

lemma isClosed_facePreimage {r m d : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    {K : Set (StdSimplex d)} (hK : IsClosed K) :
    IsClosed (facePreimage ι hι σ K) :=
  (isClosed_faceClosed ι).isClosedEmbedding_subtypeVal.isClosedMap _
    (hK.preimage (continuous_faceMapProj ι hι σ))

lemma mem_faceClosed_of_toTopMap {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (t₀ : StdSimplex r) :
    SimplexCategory.toTop.map ι t₀ ∈ faceClosed ι := by
  intro j hj
  rw [toTopMap_apply]
  have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
    exact hj i
  rw [hfilt, Finset.sum_empty]

lemma faceRestrict_toTopMap {r m : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m)
    (hι : Function.Injective ι.toOrderHom) (t₀ : StdSimplex r) :
    faceRestrict ι hι ⟨SimplexCategory.toTop.map ι t₀, mem_faceClosed_of_toTopMap ι t₀⟩ = t₀ := by
  apply Subtype.ext; funext i
  change (SimplexCategory.toTop.map ι t₀).1 (ι.toOrderHom i) = t₀.1 i
  rw [toTopMap_apply]
  have hfilt : Finset.univ.filter (fun j : Fin (r + 1) => ι.toOrderHom j = ι.toOrderHom i) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hι h, fun h => h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

lemma quot_mk_eq_of_faceClosed (S : SimpSet) {r m d : ℕ}
    (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) (hι : Function.Injective ι.toOrderHom)
    (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (y : S.obj m) (w : S.obj d)
    (hmap : S.map σ w = S.map ι y) (t : faceClosed ι) :
    Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t.1⟩ =
      Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, faceMapProj ι hι σ t⟩ := by
  have h1 := Quot.sound (@GeomRealRel.glue S _ _ ι y (faceRestrict ι hι t))
  rw [toTopMap_faceRestrict ι hι t, ← hmap] at h1
  have h2 := Quot.sound (@GeomRealRel.glue S _ _ σ w (faceRestrict ι hι t))
  exact h1.symm.trans h2

/-- A set `A ⊆ GeomReal S` is closed iff its preimage in each `StdSimplex m` is closed. -/
lemma isClosed_geomReal_iff (S : SimpSet) (A : Set (GeomReal S)) :
    IsClosed A ↔ ∀ (m : ℕ) (y : S.obj m),
      IsClosed { t : StdSimplex m | Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ A } := by
  rw [isClosed_coinduced, isClosed_sigma_iff]
  constructor
  · intro h m y; exact h ⟨m, y⟩
  · intro h ⟨m, y⟩; exact h m y

/-- The `k`-skeleton `sk S k` is closed in `GeomReal S`. -/
lemma isClosed_sk (S : SimpSet) (k : ℕ) : IsClosed (sk S k) := by
  rw [isClosed_geomReal_iff]
  intro m y
  have heq : { t : StdSimplex m | Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ sk S k } =
      ⋃ (r : Fin (m + 1)) (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m)
        (_ : Function.Injective ι.toOrderHom)
        (d : Fin (k + 1)) (σ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk d.1)
        (_ : ∃ w : S.obj d.1, S.map σ w = S.map ι y),
        faceClosed ι := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hmem
      obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
      obtain ⟨d, σ, w, hs, hn, hw⟩ := ez_exists S (S.map ι y)
      have hr_le : r ≤ m := by
        have := Fintype.card_le_of_injective ι.toOrderHom hι
        simp only [Fintype.card_fin, SimplexCategory.len_mk] at this; omega
      have hd_le : d ≤ k := by
        rw [mem_sk_iff] at hmem
        change (rawNF S ⟨⟨m, y⟩, t⟩).1 ≤ k at hmem
        rwa [rawNF_eq_of_decomp S ι t₀ hι ht σ w hs hn hw] at hmem
      refine ⟨⟨r, by omega⟩, ι, hι, ⟨d, by omega⟩, σ, ⟨w, hw⟩, ?_⟩
      rw [← ht]
      exact mem_faceClosed_of_toTopMap ι t₀.1
    · rintro ⟨r, ι, hι, d, σ, ⟨w, hw⟩, ht⟩
      rw [quot_mk_eq_of_faceClosed S ι hι σ y w hw ⟨t, ht⟩]
      exact ⟨d.1, by omega, w, faceMapProj ι hι σ ⟨t, ht⟩, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
        isClosed_faceClosed _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
