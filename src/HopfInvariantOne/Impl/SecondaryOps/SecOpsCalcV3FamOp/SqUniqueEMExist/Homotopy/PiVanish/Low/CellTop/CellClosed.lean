import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.FaceCover

/-!
# Open-Cell Topology and Closedness in `GeomReal S`

For a simplicial set `S`, `k ≥ 1`, and a non-degenerate `k`-simplex `x : S.obj k`, proves:
1. `isClosed_image_compact`: for any compact `C ⊆ StdSimplexInt k`, `charMap S x '' C` is closed in
   `GeomReal S`.
2. `isClosed_sk_diff_image_open`: for any open `U ⊆ StdSimplexInt k`, `sk S k \ charMap S x '' U`
   is closed in `GeomReal S`.
3. `isOpen_cell_in_sk`: `Set.range (charMap S x)` is open in `sk S k`.
4. `cellHomeomorph`: `StdSimplexInt k ≃ₜ Set.range (charMap S x)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Goal 3: Any compact subset `C ⊆ StdSimplexInt k` has closed image under `charMap S x`. -/
lemma isClosed_image_compact (S : SimpSet) {k : ℕ} {x : S.obj k} (hx : NonDeg S k x)
    (C : Set (StdSimplexInt k)) (hC : IsCompact C) :
    IsClosed (charMap S x '' C) := by
  have hC_val : IsClosed (Subtype.val '' C : Set (StdSimplex k)) :=
    (hC.image continuous_subtype_val).isClosed
  rw [isClosed_geomReal_iff]
  intro m y
  have heq : { t : StdSimplex m | Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ charMap S x '' C } =
      ⋃ (r : Fin (m + 1)) (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m)
        (hι : Function.Injective ι.toOrderHom)
        (σ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk k)
        (_ : S.map σ x = S.map ι y),
        facePreimage ι hι σ (Subtype.val '' C) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨u, huC, hu⟩
      obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
      obtain ⟨d, σ, w, hs, hn, hw⟩ := ez_exists S (S.map ι y)
      have hnf := congrArg (geomRealNF S) hu.symm
      dsimp only [charMap] at hnf
      rw [geomRealNF_nonDeg S x hx u] at hnf
      change rawNF S ⟨⟨m, y⟩, t⟩ = _ at hnf
      rw [rawNF_eq_of_decomp S ι t₀ hι ht σ w hs hn hw] at hnf
      have hd_eq : d = k := (Sigma.mk.inj_iff.mp hnf).1
      subst hd_eq
      have hw_eq : w = x := congrArg Subtype.val
        (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hnf).2)).1
      subst hw_eq
      have hu_eq : toTopIntMap σ hs t₀ = u :=
        eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hnf).2)).2
      have hr_le : r ≤ m := by
        have := Fintype.card_le_of_injective ι.toOrderHom hι
        simp only [Fintype.card_fin, SimplexCategory.len_mk] at this; omega
      refine ⟨⟨r, by omega⟩, ι, hι, σ, hw, ?_⟩
      refine ⟨⟨t, ht ▸ mem_faceClosed_of_toTopMap ι t₀.1⟩, ?_, rfl⟩
      refine ⟨u, huC, ?_⟩
      rw [← hu_eq]
      change (SimplexCategory.toTop.map σ t₀.1) = faceMapProj ι hι σ _
      dsimp only [faceMapProj]
      congr 1
      subst ht
      exact (faceRestrict_toTopMap ι hι t₀.1).symm
    · rintro ⟨r, ι, hι, σ, hmap, ⟨⟨t', ht'⟩, ⟨u, huC, hu_eq⟩, rfl⟩⟩
      refine ⟨u, huC, ?_⟩
      dsimp only [charMap]
      rw [quot_mk_eq_of_faceClosed S ι hι σ y x hmap ⟨t', ht'⟩, ← hu_eq]
  rw [heq]
  exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => isClosed_facePreimage _ _ _ hC_val

/-- For any open `U ⊆ StdSimplexInt k`, `sk S k \ charMap S x '' U` is closed in `GeomReal S`. -/
lemma isClosed_sk_diff_image_open (S : SimpSet) {k : ℕ} (hk : 1 ≤ k) {x : S.obj k}
    (hx : NonDeg S k x) (U : Set (StdSimplexInt k)) (hU : IsOpen U) :
    IsClosed (sk S k \ charMap S x '' U) := by
  have hopen_int : IsOpen { t : StdSimplex k | ∀ i : Fin (k + 1), 0 < t.1 i } := by
    have heq : { t : StdSimplex k | ∀ i : Fin (k + 1), 0 < t.1 i } =
        ⋂ i : Fin (k + 1), { t : StdSimplex k | 0 < t.1 i } := by
      ext t; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hopen_U : IsOpen (Subtype.val '' U : Set (StdSimplex k)) :=
    hopen_int.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  let K : Set (StdSimplex k) := (Subtype.val '' U)ᶜ
  have hK : IsClosed K := hopen_U.isClosed_compl
  rw [isClosed_geomReal_iff]
  intro m y
  have heq : { t : StdSimplex m | Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, t⟩ ∈ sk S k \ charMap S x '' U } =
      (⋃ (r : Fin (m + 1)) (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m)
          (_ : Function.Injective ι.toOrderHom)
          (d : Fin k) (σ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk d.1)
          (_ : ∃ w : S.obj d.1, S.map σ w = S.map ι y),
          faceClosed ι) ∪
      (⋃ (r : Fin (m + 1)) (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m)
          (_ : Function.Injective ι.toOrderHom)
          (σ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk k)
          (_ : ∃ w : S.obj k, NonDeg S k w ∧ w ≠ x ∧ S.map σ w = S.map ι y),
          faceClosed ι) ∪
      (⋃ (r : Fin (m + 1)) (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m)
          (hι : Function.Injective ι.toOrderHom)
          (σ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk k)
          (_ : S.map σ x = S.map ι y),
          facePreimage ι hι σ K) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hsk, hnotU⟩
      obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
      obtain ⟨d, σ, w, hs, hn, hw⟩ := ez_exists S (S.map ι y)
      have hr_le : r ≤ m := by
        have := Fintype.card_le_of_injective ι.toOrderHom hι
        simp only [Fintype.card_fin, SimplexCategory.len_mk] at this; omega
      have hd_le : d ≤ k := by
        rw [mem_sk_iff] at hsk
        change (rawNF S ⟨⟨m, y⟩, t⟩).1 ≤ k at hsk
        rwa [rawNF_eq_of_decomp S ι t₀ hι ht σ w hs hn hw] at hsk
      by_cases hdk : d < k
      · left; left
        refine ⟨⟨r, by omega⟩, ι, hι, ⟨d, hdk⟩, σ, ⟨w, hw⟩, ?_⟩
        rw [← ht]; exact mem_faceClosed_of_toTopMap ι t₀.1
      · have hdeq : d = k := by omega
        subst hdeq
        by_cases hwx : w = x
        · subst hwx
          right
          refine ⟨⟨r, by omega⟩, ι, hι, σ, hw, ⟨t, ht ▸ mem_faceClosed_of_toTopMap ι t₀.1⟩, ?_, rfl⟩
          intro hmemU
          obtain ⟨u, huU, hu_eq⟩ := hmemU
          apply hnotU
          refine ⟨u, huU, ?_⟩
          dsimp only [charMap]
          rw [quot_mk_eq_of_faceClosed S ι hι σ y w hw ⟨t, ht ▸ mem_faceClosed_of_toTopMap ι t₀.1⟩,
            ← hu_eq]
        · left; right
          refine ⟨⟨r, by omega⟩, ι, hι, σ, ⟨w, hn, hwx, hw⟩, ?_⟩
          rw [← ht]; exact mem_faceClosed_of_toTopMap ι t₀.1
    · rintro ((⟨r, ι, hι, d, σ, ⟨w, hw⟩, ht⟩ | ⟨r, ι, hι, σ, ⟨w, hn, hwx, hw⟩, ht⟩) |
        ⟨r, ι, hι, σ, hmap, ⟨⟨t', ht'⟩, hK_mem, rfl⟩⟩)
      · rw [quot_mk_eq_of_faceClosed S ι hι σ y w hw ⟨t, ht⟩]
        refine ⟨⟨d.1, by omega, w, faceMapProj ι hι σ ⟨t, ht⟩, rfl⟩, ?_⟩
        rintro ⟨u, _, hu⟩
        have hnf := congrArg (fun z => (geomRealNF S z).1) hu
        dsimp only [charMap] at hnf
        rw [geomRealNF_nonDeg S x hx u] at hnf
        dsimp only at hnf
        have hle := geomRealNF_dim_le S w (faceMapProj ι hι σ ⟨t, ht⟩)
        omega
      · rw [quot_mk_eq_of_faceClosed S ι hι σ y w hw ⟨t, ht⟩]
        refine ⟨⟨k, le_rfl, w, faceMapProj ι hι σ ⟨t, ht⟩, rfl⟩, ?_⟩
        rintro ⟨u, _, hu⟩
        by_cases hint : ∀ i : Fin (k + 1), 0 < (faceMapProj ι hι σ ⟨t, ht⟩).1 i
        · have hnf := congrArg (geomRealNF S) hu
          dsimp only [charMap] at hnf
          rw [geomRealNF_nonDeg S x hx u,
            geomRealNF_nonDeg S w hn ⟨faceMapProj ι hι σ ⟨t, ht⟩, hint⟩] at hnf
          exact hwx (congrArg Subtype.val
            (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hnf).2)).1).symm
        · push_neg at hint
          obtain ⟨i₀, hi₀⟩ := hint
          have hdim := geomRealNF_dim_lt_of_zero_coord S w (faceMapProj ι hι σ ⟨t, ht⟩) i₀
            (le_antisymm hi₀ (zero_le _))
          rw [← hu] at hdim
          dsimp only [charMap] at hdim
          rw [geomRealNF_nonDeg S x hx u] at hdim
          dsimp only at hdim
          omega
      · rw [quot_mk_eq_of_faceClosed S ι hι σ y x hmap ⟨t', ht'⟩]
        refine ⟨⟨k, le_rfl, x, faceMapProj ι hι σ ⟨t', ht'⟩, rfl⟩, ?_⟩
        rintro ⟨u, huU, hu⟩
        by_cases hint : ∀ i : Fin (k + 1), 0 < (faceMapProj ι hι σ ⟨t', ht'⟩).1 i
        · have heq_u : u = ⟨faceMapProj ι hι σ ⟨t', ht'⟩, hint⟩ :=
            charMap_injective S hx hu
          exact hK_mem ⟨u, huU, congrArg Subtype.val heq_u⟩
        · push_neg at hint
          obtain ⟨i₀, hi₀⟩ := hint
          have hdim := geomRealNF_dim_lt_of_zero_coord S x (faceMapProj ι hι σ ⟨t', ht'⟩) i₀
            (le_antisymm hi₀ (zero_le _))
          rw [← hu] at hdim
          dsimp only [charMap] at hdim
          rw [geomRealNF_nonDeg S x hx u] at hdim
          dsimp only at hdim
          omega
  rw [heq]
  exact ((isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
        isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
          isClosed_faceClosed _).union
    (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
        isClosed_iUnion_of_finite fun _ => isClosed_faceClosed _)).union
    (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
        isClosed_iUnion_of_finite fun _ => isClosed_facePreimage _ _ _ hK)

/-- Goal 1: `Set.range (charMap S x)` is open in `sk S k`. -/
lemma isOpen_cell_in_sk (S : SimpSet) {k : ℕ} (hk : 1 ≤ k) {x : S.obj k} (hx : NonDeg S k x) :
    IsOpen { y : sk S k | y.1 ∈ Set.range (charMap S x) } := by
  have hcl := isClosed_sk_diff_image_open S hk hx Set.univ isOpen_univ
  rw [Set.image_univ] at hcl
  have hopen : IsOpen (sk S k \ Set.range (charMap S x))ᶜ := hcl.isOpen_compl
  have heq : { y : sk S k | y.1 ∈ Set.range (charMap S x) } =
      Subtype.val ⁻¹' (sk S k \ Set.range (charMap S x))ᶜ := by
    ext ⟨y, hy⟩
    simp [hy]
  rw [heq]
  exact hopen.preimage continuous_subtype_val

/-- Goal 2: `charMap S x` induces a homeomorphism `StdSimplexInt k ≃ₜ Set.range (charMap S x)`. -/
noncomputable def cellHomeomorph (S : SimpSet) {k : ℕ} (hk : 1 ≤ k) {x : S.obj k}
    (hx : NonDeg S k x) :
    StdSimplexInt k ≃ₜ Set.range (charMap S x) :=
  let f : StdSimplexInt k → Set.range (charMap S x) := fun t => ⟨charMap S x t, ⟨t, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h => charMap_injective S hx (congrArg Subtype.val h),
     fun ⟨_, ⟨t, ht⟩⟩ => ⟨t, Subtype.ext ht⟩⟩
  { toEquiv := Equiv.ofBijective f hbij
    continuous_toFun := (continuous_charMap S x).subtype_mk _
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have hcl := isClosed_sk_diff_image_open S hk hx U hU
      have hopen : IsOpen (sk S k \ charMap S x '' U)ᶜ := hcl.isOpen_compl
      have heq : (Equiv.ofBijective f hbij).symm ⁻¹' U =
          Subtype.val ⁻¹' (sk S k \ charMap S x '' U)ᶜ := by
        ext ⟨z, ⟨t, rfl⟩⟩
        have hsymm : (Equiv.ofBijective f hbij).symm ⟨charMap S x t, ⟨t, rfl⟩⟩ = t :=
          (Equiv.ofBijective f hbij).symm_apply_apply t
        simp only [Set.mem_preimage, hsymm, Set.mem_compl_iff, Set.mem_diff, not_and, not_not]
        constructor
        · intro htU _; exact ⟨t, htU, rfl⟩
        · intro h
          obtain ⟨t', ht'U, ht'⟩ := h ⟨k, le_rfl, x, t.1, rfl⟩
          have : t' = t := charMap_injective S hx ht'
          exact this ▸ ht'U
      change IsOpen ((Equiv.ofBijective f hbij).symm ⁻¹' U)
      rw [heq]
      exact hopen.preimage continuous_subtype_val }

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
