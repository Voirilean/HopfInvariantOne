import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

/-!
# Canonical Normal Form Map on `GeomReal S`

Constructs `normMap S : GeomReal S → NDPoint S` and proves its basic properties.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

/-- A non-degenerate interior point `(dim, simplex, pt)` representing a point of `|S|`. -/
structure NDPoint (S : SimpSet) where
  dim : ℕ
  simplex : S.obj dim
  nondeg : ¬ IsDegenerate S simplex
  pt : StdSimplex dim
  pos : ∀ i : Fin (dim + 1), 0 < pt.1 i

/-- Relation: `p : NDPoint S` is a non-degenerate normal form of `q`. -/
def IsNDRep (S : SimpSet) (q : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) (p : NDPoint S) : Prop :=
  ∃ (r : ℕ) (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk q.1.1) (t_int : StdSimplex r)
    (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk p.dim),
    Function.Injective ι.toOrderHom ∧ (∀ j, 0 < t_int.1 j) ∧
    SimplexCategory.toTop.map ι t_int = q.2 ∧
    Function.Surjective σ.toOrderHom ∧ S.map ι q.1.2 = S.map σ p.simplex ∧
    SimplexCategory.toTop.map σ t_int = p.pt

lemma exists_isNDRep (S : SimpSet) (q : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) :
    ∃ p : NDPoint S, IsNDRep S q p := by
  obtain ⟨r, ι, t_int, hι_inj, ht_pos, hι_t⟩ := support_decomp q.2
  obtain ⟨d, σ, y, hσ_surj, hy_nd, hσy⟩ := nondeg_decomp S (S.map ι q.1.2)
  refine ⟨⟨d, y, hy_nd, SimplexCategory.toTop.map σ t_int,
    toTopMap_pos_of_surj σ hσ_surj t_int ht_pos⟩,
    r, ι, t_int, σ, hι_inj, ht_pos, hι_t, hσ_surj, hσy.symm, rfl⟩

lemma isNDRep_unique {S : SimpSet} {q : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1}
    {p₁ p₂ : NDPoint S} (h₁ : IsNDRep S q p₁) (h₂ : IsNDRep S q p₂) : p₁ = p₂ := by
  rcases h₁ with ⟨r₁, ι₁, t₁, σ₁, hι₁, ht₁, hq₁, hσ₁, hx₁, hp₁⟩
  rcases h₂ with ⟨r₂, ι₂, t₂, σ₂, hι₂, ht₂, hq₂, hσ₂, hx₂, hp₂⟩
  have hrange : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      have hpos : 0 < q.2.1 (ι₁.toOrderHom j) := by
        rw [← hq₁, toTopMap_apply]
        have hmem : j ∈ Finset.univ.filter (fun i => ι₁.toOrderHom i = ι₁.toOrderHom j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
        exact lt_of_lt_of_le (ht₁ j) (Finset.single_le_sum (fun _ _ => zero_le _) hmem)
      rw [← hq₂, toTopMap_apply] at hpos
      by_contra hnot
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (r₂ + 1) =>
          ι₂.toOrderHom i = ι₁.toOrderHom j), t₂.1 i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact False.elim (hnot ⟨k, (Finset.mem_filter.mp hk).2⟩)
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨k, rfl⟩
      have hpos : 0 < q.2.1 (ι₂.toOrderHom k) := by
        rw [← hq₂, toTopMap_apply]
        have hmem : k ∈ Finset.univ.filter (fun i => ι₂.toOrderHom i = ι₂.toOrderHom k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
        exact lt_of_lt_of_le (ht₂ k) (Finset.single_le_sum (fun _ _ => zero_le _) hmem)
      rw [← hq₁, toTopMap_apply] at hpos
      by_contra hnot
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (r₁ + 1) =>
          ι₁.toOrderHom i = ι₂.toOrderHom k), t₁.1 i = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        exact False.elim (hnot ⟨j, (Finset.mem_filter.mp hj).2⟩)
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
  have hcard : r₁ + 1 = r₂ + 1 := by
    have himg : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hrange a
    have h1 : (Finset.univ.image ι₁.toOrderHom).card = r₁ + 1 := by
      rw [Finset.card_image_of_injective _ hι₁, Finset.card_univ, Fintype.card_fin]; rfl
    have h2 : (Finset.univ.image ι₂.toOrderHom).card = r₂ + 1 := by
      rw [Finset.card_image_of_injective _ hι₂, Finset.card_univ, Fintype.card_fin]; rfl
    rw [← h1, himg, h2]
  have hr : r₁ = r₂ := by omega
  subst hr
  have hι : ι₁ = ι₂ := by
    have hstrict₁ : StrictMono ι₁.toOrderHom := ι₁.toOrderHom.monotone.strictMono_of_injective hι₁
    have hstrict₂ : StrictMono ι₂.toOrderHom := ι₂.toOrderHom.monotone.strictMono_of_injective hι₂
    have hmem : ∀ j : Fin (r₁ + 1), ∃ k : Fin (r₁ + 1), ι₂.toOrderHom k = ι₁.toOrderHom j := by
      intro j
      have : ι₁.toOrderHom j ∈ Set.range ι₂.toOrderHom := by
        rw [← hrange]; exact ⟨j, rfl⟩
      exact this
    let f : Fin (r₁ + 1) → Fin (r₁ + 1) := fun j => Classical.choose (hmem j)
    have hf : ∀ j, ι₂.toOrderHom (f j) = ι₁.toOrderHom j := fun j => Classical.choose_spec (hmem j)
    have hf_strict : StrictMono f := fun a b hab =>
      hstrict₂.lt_iff_lt.mp (by rw [hf a, hf b]; exact hstrict₁ hab)
    have hf_surj : Function.Surjective f :=
      Finite.injective_iff_surjective.mp hf_strict.injective
    have hf_id : ∀ j, f j = j := orderHom_eq_id_of_surj ⟨f, hf_strict.monotone⟩ hf_surj
    apply SimplexCategory.Hom.ext
    ext j
    have hval : ι₁.toOrderHom j = ι₂.toOrderHom j := by
      rw [← hf j, hf_id j]
    exact congrArg Fin.val hval
  subst hι
  have ht : t₁ = t₂ := by
    apply Subtype.ext
    funext j
    have h1 := congrArg (fun s : StdSimplex q.1.1 => s.1 (ι₁.toOrderHom j)) (hq₁.trans hq₂.symm)
    dsimp only at h1
    rw [toTopMap_apply, toTopMap_apply] at h1
    have hsum1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (r₁ + 1) =>
        ι₁.toOrderHom i = ι₁.toOrderHom j), t₁.1 i) = t₁.1 j := by
      apply Finset.sum_eq_single j
      · intro i hi hne; exact False.elim (hne (hι₁ (Finset.mem_filter.mp hi).2))
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))
    have hsum2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (r₁ + 1) =>
        ι₁.toOrderHom i = ι₁.toOrderHom j), t₂.1 i) = t₂.1 j := by
      apply Finset.sum_eq_single j
      · intro i hi hne; exact False.elim (hne (hι₁ (Finset.mem_filter.mp hi).2))
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))
    exact hsum1.symm.trans (h1.trans hsum2)
  subst ht
  rcases p₁ with ⟨d₁, y₁, hnd₁, pt₁, hpos₁⟩
  rcases p₂ with ⟨d₂, y₂, hnd₂, pt₂, hpos₂⟩
  dsimp only at σ₁ σ₂ hσ₁ hσ₂ hx₁ hx₂ hp₁ hp₂
  obtain ⟨rfl, rfl, rfl⟩ :=
    eilenberg_zilber_unique σ₁ σ₂ hσ₁ hσ₂ y₁ y₂ hnd₁ hnd₂ (hx₁.symm.trans hx₂)
  have hpt : pt₁ = pt₂ := hp₁.symm.trans hp₂
  subst hpt
  rfl

/-- Canonical normal form map on `GeomReal S`. -/
noncomputable def normMap (S : SimpSet) : GeomReal S → NDPoint S :=
  Quot.lift (fun q => Classical.choose (exists_isNDRep S q)) (by
    intro a b hab
    cases hab with
    | glue α x t =>
      dsimp only
      obtain ⟨r, ι, t_int, hι_inj, ht_pos, hι_t⟩ := support_decomp t
      obtain ⟨r', σ', ι', _, hσ'_surj, hι'_inj, hfac⟩ := epi_mono_factor (ι ≫ α)
      obtain ⟨d, σ'', y, hσ''_surj, hy_nd, hσ''y⟩ := nondeg_decomp S (S.map ι' x)
      let t_int' : StdSimplex r' := SimplexCategory.toTop.map σ' t_int
      have ht_int'_pos : ∀ j, 0 < t_int'.1 j := toTopMap_pos_of_surj σ' hσ'_surj t_int ht_pos
      let p : NDPoint S :=
        ⟨d, y, hy_nd, SimplexCategory.toTop.map σ'' t_int',
          toTopMap_pos_of_surj σ'' hσ''_surj t_int' ht_int'_pos⟩
      have ha_rep : IsNDRep S ⟨⟨_, S.map α x⟩, t⟩ p := by
        refine ⟨r, ι, t_int, σ' ≫ σ'', hι_inj, ht_pos, hι_t, ?_, ?_, ?_⟩
        · exact hσ''_surj.comp hσ'_surj
        · rw [← S.map_comp, ← hfac, S.map_comp, ← hσ''y, ← S.map_comp]
        · change SimplexCategory.toTop.map (σ' ≫ σ'') t_int = SimplexCategory.toTop.map σ'' t_int'
          rw [SimplexCategory.toTop.map_comp]; rfl
      have hb_rep : IsNDRep S ⟨⟨_, x⟩, SimplexCategory.toTop.map α t⟩ p := by
        refine ⟨r', ι', t_int', σ'', hι'_inj, ht_int'_pos, ?_, hσ''_surj, hσ''y.symm, rfl⟩
        change SimplexCategory.toTop.map ι' (SimplexCategory.toTop.map σ' t_int) =
          SimplexCategory.toTop.map α t
        rw [← hι_t]
        change (SimplexCategory.toTop.map σ' ≫ SimplexCategory.toTop.map ι') t_int =
          (SimplexCategory.toTop.map ι ≫ SimplexCategory.toTop.map α) t_int
        rw [← SimplexCategory.toTop.map_comp, ← SimplexCategory.toTop.map_comp, hfac]
      have h1 := isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨_, S.map α x⟩, t⟩)) ha_rep
      have h2 := isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨_, x⟩, SimplexCategory.toTop.map α t⟩)) hb_rep
      exact h1.trans h2.symm)

lemma normMap_dim_le_of_mk (S : SimpSet) (d : ℕ) (x : S.obj d) (t : StdSimplex d) :
    (normMap S (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)).dim ≤ d := by
  obtain ⟨r, ι, t_int, σ, hι_inj, _, _, hσ_surj, _, _⟩ :=
    Classical.choose_spec (exists_isNDRep S ⟨⟨d, x⟩, t⟩)
  have h1 : Fintype.card (Fin (r + 1)) ≤ Fintype.card (Fin (d + 1)) :=
    Fintype.card_le_of_injective ι.toOrderHom hι_inj
  have h2 : Fintype.card (Fin ((normMap S (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)).dim + 1)) ≤
      Fintype.card (Fin (r + 1)) :=
    Fintype.card_le_of_surjective σ.toOrderHom hσ_surj
  simp only [Fintype.card_fin] at h1 h2
  omega

lemma mk_normMap (S : SimpSet) (y : GeomReal S) :
    Quot.mk (GeomRealRel S) ⟨⟨(normMap S y).dim, (normMap S y).simplex⟩, (normMap S y).pt⟩ = y := by
  refine Quot.inductionOn y fun q => ?_
  let p : NDPoint S := Classical.choose (exists_isNDRep S q)
  obtain ⟨r, ι, t_int, σ, _, _, hι_t, _, hσx, hσt⟩ : IsNDRep S q p :=
    Classical.choose_spec (exists_isNDRep S q)
  change Quot.mk (GeomRealRel S) ⟨⟨p.dim, p.simplex⟩, p.pt⟩ = Quot.mk (GeomRealRel S) q
  calc
    Quot.mk (GeomRealRel S) ⟨⟨p.dim, p.simplex⟩, p.pt⟩
        = Quot.mk (GeomRealRel S) ⟨⟨p.dim, p.simplex⟩, SimplexCategory.toTop.map σ t_int⟩ := by rw [hσt]
    _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map σ p.simplex⟩, t_int⟩ :=
        (Quot.sound (GeomRealRel.glue σ p.simplex t_int)).symm
    _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ι q.1.2⟩, t_int⟩ := by rw [← hσx]
    _ = Quot.mk (GeomRealRel S) ⟨⟨q.1.1, q.1.2⟩, SimplexCategory.toTop.map ι t_int⟩ :=
        Quot.sound (GeomRealRel.glue ι q.1.2 t_int)
    _ = Quot.mk (GeomRealRel S) q := by rw [hι_t]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
