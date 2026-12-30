import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.SimplexFactor

/-!
# Eilenberg–Zilber Lemma and Normal Form in `GeomReal S`

Establishes:
1. `ez_exists` and `ez_unique`: unique factorization of any `x : S.obj m` as `S.map σ w` with
   `σ : [m] ↠ [d]` surjective and `w : S.obj d` non-degenerate.
2. `geomRealNF : GeomReal S → NormalPoint S` invariant under `GeomRealRel S`, with
   `geomRealNF_nonDeg` and `geomRealNF_dim_le`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Existence of Eilenberg–Zilber decomposition: every `x : S.obj m` factors as `S.map σ w`
with `σ : [m] ↠ [d]` surjective and `w : S.obj d` non-degenerate. -/
lemma ez_exists (S : SimpSet) {m : ℕ} (x : S.obj m) :
    ∃ (d : ℕ) (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (w : S.obj d),
      Function.Surjective σ.toOrderHom ∧ NonDeg S d w ∧ S.map σ w = x := by
  classical
  have hex : ∃ d : ℕ, ∃ (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk d) (w : S.obj d),
      Function.Surjective σ.toOrderHom ∧ S.map σ w = x :=
    ⟨m, 𝟙 _, x, Function.surjective_id, S.map_id x⟩
  let d := Nat.find hex
  obtain ⟨σ, w, hsurj, hmap⟩ := Nat.find_spec hex
  refine ⟨d, σ, w, hsurj, ?_, hmap⟩
  rintro ⟨d', τ, y, hd', hτ⟩
  obtain ⟨r, e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor τ
  have hr_le_d' : r ≤ d' := by
    have hcard := Fintype.card_le_of_injective ι.toOrderHom hι_inj
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
    omega
  have hr_lt_d : r < d := lt_of_le_of_lt hr_le_d' hd'
  have hcomp : S.map (σ ≫ e) (S.map ι y) = x := by
    rw [S.map_comp, ← S.map_comp e ι y, heι, hτ, hmap]
  exact Nat.find_min hex hr_lt_d ⟨σ ≫ e, S.map ι y, he_surj.comp hsurj, hcomp⟩

/-- Uniqueness of Eilenberg–Zilber decomposition. -/
lemma ez_unique (S : SimpSet) {m d₁ d₂ : ℕ}
    (σ₁ : SimplexCategory.mk m ⟶ SimplexCategory.mk d₁)
    (σ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk d₂)
    (w₁ : S.obj d₁) (w₂ : S.obj d₂)
    (hs₁ : Function.Surjective σ₁.toOrderHom)
    (hs₂ : Function.Surjective σ₂.toOrderHom)
    (hn₁ : NonDeg S d₁ w₁) (hn₂ : NonDeg S d₂ w₂)
    (heq : S.map σ₁ w₁ = S.map σ₂ w₂) :
    ∃ h : d₁ = d₂,
      (by subst h; exact σ₁ = σ₂) ∧ (by subst h; exact w₁ = w₂) := by
  have hle_and_inj : ∀ {a b : ℕ}
      (τ₁ : SimplexCategory.mk m ⟶ SimplexCategory.mk a)
      (τ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk b)
      (u₁ : S.obj a) (u₂ : S.obj b),
      Function.Surjective τ₁.toOrderHom →
      NonDeg S a u₁ →
      S.map τ₁ u₁ = S.map τ₂ u₂ →
      ∀ (s : SimplexCategory.mk a ⟶ SimplexCategory.mk m),
        s ≫ τ₁ = 𝟙 (SimplexCategory.mk a) →
        Function.Injective (s ≫ τ₂).toOrderHom ∧ a ≤ b := by
    intro a b τ₁ τ₂ u₁ u₂ _ hna hmap s hs
    obtain ⟨r, e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor (s ≫ τ₂)
    have hu₁ : S.map e (S.map ι u₂) = u₁ := by
      rw [← S.map_comp, heι, S.map_comp, ← hmap, ← S.map_comp, hs, S.map_id]
    have hr_ge : a ≤ r := by
      by_contra hlt
      exact hna ⟨r, e, S.map ι u₂, lt_of_not_ge hlt, hu₁⟩
    have hr_le : r ≤ a := by
      have hcard := Fintype.card_le_of_surjective e.toOrderHom he_surj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
      omega
    have hra : r = a := le_antisymm hr_le hr_ge
    cases hra
    have he_id : e = 𝟙 _ := eq_id_of_surjective e he_surj
    rw [he_id, Category.id_comp] at heι
    have hab : a ≤ b := by
      have hcard := Fintype.card_le_of_injective ι.toOrderHom hι_inj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
      omega
    exact ⟨heι ▸ hι_inj, hab⟩
  obtain ⟨s₁, hs₁_sec⟩ := exists_section σ₁ hs₁
  obtain ⟨s₂, hs₂_sec⟩ := exists_section σ₂ hs₂
  have h12 := (hle_and_inj σ₁ σ₂ w₁ w₂ hs₁ hn₁ heq s₁ hs₁_sec).2
  have h21 := (hle_and_inj σ₂ σ₁ w₂ w₁ hs₂ hn₂ heq.symm s₂ hs₂_sec).2
  have hd : d₁ = d₂ := le_antisymm h12 h21
  subst hd
  refine ⟨rfl, ?_, ?_⟩
  · apply SimplexCategory.Hom.ext; ext i
    obtain ⟨s, hs_sec, hs_at⟩ := exists_section_at σ₁ hs₁ i
    have hinj := (hle_and_inj σ₁ σ₂ w₁ w₂ hs₁ hn₁ heq s hs_sec).1
    have hid : s ≫ σ₂ = 𝟙 _ := eq_id_of_injective (s ≫ σ₂) hinj
    have hval := congrArg (fun f : SimplexCategory.mk d₁ ⟶ SimplexCategory.mk d₁ =>
      (f.toOrderHom (σ₁.toOrderHom i)).1) hid
    change (σ₂.toOrderHom (s.toOrderHom (σ₁.toOrderHom i))).1 = (σ₁.toOrderHom i).1 at hval
    rw [hs_at] at hval
    exact hval.symm
  · have hinj := (hle_and_inj σ₁ σ₂ w₁ w₂ hs₁ hn₁ heq s₁ hs₁_sec).1
    have hid : s₁ ≫ σ₂ = 𝟙 _ := eq_id_of_injective (s₁ ≫ σ₂) hinj
    calc w₁ = S.map (𝟙 _) w₁ := (S.map_id w₁).symm
      _ = S.map (s₁ ≫ σ₁) w₁ := by rw [hs₁_sec]
      _ = S.map s₁ (S.map σ₁ w₁) := S.map_comp s₁ σ₁ w₁
      _ = S.map s₁ (S.map σ₂ w₂) := by rw [heq]
      _ = S.map (s₁ ≫ σ₂) w₂ := (S.map_comp s₁ σ₂ w₂).symm
      _ = S.map (𝟙 _) w₂ := by rw [hid]
      _ = w₂ := S.map_id w₂

/-- Canonical normal-form point of `|S|`: a non-degenerate `d`-simplex with an interior point. -/
abbrev NormalPoint (S : SimpSet) : Type :=
  Σ (d : ℕ) (_ : { w : S.obj d // NonDeg S d w }), StdSimplexInt d

/-- Normal form of a raw pair `⟨⟨m, x⟩, t⟩` is uniquely determined by any support+EZ factorization. -/
lemma nf_unique_of_decomp (S : SimpSet) {m r₁ r₂ d₁ d₂ : ℕ} {x : S.obj m} {t : StdSimplex m}
    (ι₁ : SimplexCategory.mk r₁ ⟶ SimplexCategory.mk m)
    (ι₂ : SimplexCategory.mk r₂ ⟶ SimplexCategory.mk m)
    (t₁ : StdSimplexInt r₁) (t₂ : StdSimplexInt r₂)
    (hι₁ : Function.Injective ι₁.toOrderHom) (hι₂ : Function.Injective ι₂.toOrderHom)
    (ht₁ : SimplexCategory.toTop.map ι₁ t₁.1 = t) (ht₂ : SimplexCategory.toTop.map ι₂ t₂.1 = t)
    (σ₁ : SimplexCategory.mk r₁ ⟶ SimplexCategory.mk d₁)
    (σ₂ : SimplexCategory.mk r₂ ⟶ SimplexCategory.mk d₂)
    (w₁ : S.obj d₁) (w₂ : S.obj d₂)
    (hs₁ : Function.Surjective σ₁.toOrderHom) (hs₂ : Function.Surjective σ₂.toOrderHom)
    (hn₁ : NonDeg S d₁ w₁) (hn₂ : NonDeg S d₂ w₂)
    (hw₁ : S.map σ₁ w₁ = S.map ι₁ x) (hw₂ : S.map σ₂ w₂ = S.map ι₂ x) :
    (⟨d₁, ⟨w₁, hn₁⟩, toTopIntMap σ₁ hs₁ t₁⟩ : NormalPoint S) =
      ⟨d₂, ⟨w₂, hn₂⟩, toTopIntMap σ₂ hs₂ t₂⟩ := by
  have him : ∀ j : Fin (m + 1),
      (∃ i : Fin (r₁ + 1), ι₁.toOrderHom i = j) ↔ (∃ i : Fin (r₂ + 1), ι₂.toOrderHom i = j) := by
    intro j
    have hpos : ∀ {r : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) (u : StdSimplexInt r),
        Function.Injective ι.toOrderHom → SimplexCategory.toTop.map ι u.1 = t →
        ((∃ i : Fin (r + 1), ι.toOrderHom i = j) ↔ 0 < t.1 j) := by
      intro r ι u hι htu
      rw [← htu, toTopMap_apply]
      constructor
      · rintro ⟨i, hi⟩
        exact lt_of_lt_of_le (u.2 i) (Finset.single_le_sum (fun _ _ => zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · intro hlt
        by_contra hnone
        have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
          intro hi; exact hnone ⟨i, hi⟩
        rw [hfilt, Finset.sum_empty] at hlt
        exact lt_irrefl _ hlt
    exact (hpos ι₁ t₁ hι₁ ht₁).trans (hpos ι₂ t₂ hι₂ ht₂).symm
  have hr_eq : r₁ = r₂ := by
    have hcard : ∀ {r : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m),
        Function.Injective ι.toOrderHom →
        (Finset.univ.image ι.toOrderHom).card = r + 1 := by
      intro r ι hι
      rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin,
        SimplexCategory.len_mk]
    have him_set : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact him j
    have h1 := hcard ι₁ hι₁
    have h2 := hcard ι₂ hι₂
    rw [him_set] at h1
    omega
  subst hr_eq
  have hι_eq : ι₁ = ι₂ := by
    have him_set : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact him j
    have hstrict₁ := ι₁.toOrderHom.monotone.strictMono_of_injective hι₁
    have hstrict₂ := ι₂.toOrderHom.monotone.strictMono_of_injective hι₂
    have hord : ∀ (a : Fin (r₁ + 1)), ι₁.toOrderHom a = ι₂.toOrderHom a := by
      intro a
      have hcard_lt : ∀ {f : Fin (r₁ + 1) → Fin (m + 1)}, StrictMono f → ∀ i : Fin (r₁ + 1),
          ((Finset.univ.image f).filter (· < f i)).card = i.1 := by
        intro f hf i
        have hsub : (Finset.univ.image f).filter (· < f i) =
            (Finset.univ.filter (· < i)).image f := by
          ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, hf.lt_iff_lt.mp hlt, rfl⟩
          · rintro ⟨j, hlt, rfl⟩; exact ⟨⟨j, rfl⟩, hf hlt⟩
        rw [hsub, Finset.card_image_of_injective _ hf.injective]
        rw [← Fin.card_Iio]
        congr 1; ext j; simp [Finset.mem_Iio]
      obtain ⟨b, hb⟩ := (him (ι₁.toOrderHom a)).mp ⟨a, rfl⟩
      have h1 := hcard_lt hstrict₁ a
      have h2 := hcard_lt hstrict₂ b
      rw [him_set, ← hb] at h1
      have hab : a = b := Fin.ext (h1.symm.trans h2)
      rw [← hb, hab]
    apply SimplexCategory.Hom.ext; ext a; exact congrArg Fin.val (hord a)
  subst hι_eq
  have ht_eq : t₁ = t₂ := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have h1 := congrArg (fun u : StdSimplex m => u.1 (ι₁.toOrderHom i)) (ht₁.trans ht₂.symm)
    dsimp only at h1
    rw [toTopMap_apply, toTopMap_apply] at h1
    have hsum : ∀ (u : StdSimplex r₁),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (r₁ + 1) => ι₁.toOrderHom j = ι₁.toOrderHom i), u.1 j) =
          u.1 i := by
      intro u
      apply Finset.sum_eq_single i
      · intro j hj hne; exact absurd (hι₁ (Finset.mem_filter.mp hj).2) hne
      · intro hi; exfalso; simp at hi
    rw [hsum t₁.1, hsum t₂.1] at h1
    exact h1
  subst ht_eq
  rcases ez_unique S σ₁ σ₂ w₁ w₂ hs₁ hs₂ hn₁ hn₂ (hw₁.trans hw₂.symm) with ⟨rfl, hσ, hw⟩
  dsimp only at hσ hw
  subst hσ
  subst hw
  rfl

/-- Raw normal form map on `(Σ p : (Σ n, S.obj n), StdSimplex p.1)`. -/
noncomputable def rawNF (S : SimpSet) (p : Σ q : (Σ n : ℕ, S.obj n), StdSimplex q.1) :
    NormalPoint S :=
  let hsupp := support_decomp p.2
  let ι := hsupp.choose_spec.choose
  let t₀ := hsupp.choose_spec.choose_spec.choose
  let hez := ez_exists S (S.map ι p.1.2)
  let d := hez.choose
  let σ := hez.choose_spec.choose
  let w := hez.choose_spec.choose_spec.choose
  let hsurj := hez.choose_spec.choose_spec.choose_spec.1
  let hnd := hez.choose_spec.choose_spec.choose_spec.2.1
  ⟨d, ⟨w, hnd⟩, toTopIntMap σ hsurj t₀⟩

lemma rawNF_eq_of_decomp (S : SimpSet) {m r d : ℕ} {x : S.obj m} {t : StdSimplex m}
    (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) (t₀ : StdSimplexInt r)
    (hι : Function.Injective ι.toOrderHom) (ht : SimplexCategory.toTop.map ι t₀.1 = t)
    (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (w : S.obj d)
    (hs : Function.Surjective σ.toOrderHom) (hn : NonDeg S d w) (hw : S.map σ w = S.map ι x) :
    rawNF S ⟨⟨m, x⟩, t⟩ = ⟨d, ⟨w, hn⟩, toTopIntMap σ hs t₀⟩ := by
  dsimp only [rawNF]
  exact nf_unique_of_decomp S _ ι _ t₀
    (support_decomp t).choose_spec.choose_spec.choose_spec.1 hι
    (support_decomp t).choose_spec.choose_spec.choose_spec.2 ht
    _ σ _ w
    (ez_exists S _).choose_spec.choose_spec.choose_spec.1 hs
    (ez_exists S _).choose_spec.choose_spec.choose_spec.2.1 hn
    (ez_exists S _).choose_spec.choose_spec.choose_spec.2.2 hw

/-- Normal form on `GeomReal S`, descending from `rawNF`. -/
noncomputable def geomRealNF (S : SimpSet) : GeomReal S → NormalPoint S :=
  Quot.lift (rawNF S) (by
    intro a b hab
    cases hab with
    | glue α x t =>
      obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
      obtain ⟨r', e, j, he_surj, hj_inj, hej⟩ := epi_mono_factor (ι ≫ α)
      have ht' : SimplexCategory.toTop.map j (toTopIntMap e he_surj t₀).1 =
          SimplexCategory.toTop.map α t := by
        change SimplexCategory.toTop.map j (SimplexCategory.toTop.map e t₀.1) = _
        have hcomp : SimplexCategory.toTop.map (e ≫ j) t₀.1 =
            SimplexCategory.toTop.map j (SimplexCategory.toTop.map e t₀.1) := by
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [← hcomp, hej, SimplexCategory.toTop.map_comp]
        change SimplexCategory.toTop.map α (SimplexCategory.toTop.map ι t₀.1) = _
        rw [ht]
      obtain ⟨d, σ, w, hσ_surj, hnd, hw⟩ := ez_exists S (S.map j x)
      have hw_lhs : S.map (e ≫ σ) w = S.map ι (S.map α x) := by
        rw [S.map_comp, hw, ← S.map_comp, hej, S.map_comp]
      rw [rawNF_eq_of_decomp S ι t₀ hι ht (e ≫ σ) w (hσ_surj.comp he_surj) hnd hw_lhs,
        rawNF_eq_of_decomp S j (toTopIntMap e he_surj t₀) hj_inj ht' σ w hσ_surj hnd hw]
      congr 2
      apply Subtype.ext
      change SimplexCategory.toTop.map (e ≫ σ) t₀.1 =
        SimplexCategory.toTop.map σ (SimplexCategory.toTop.map e t₀.1)
      rw [SimplexCategory.toTop.map_comp]; rfl)

lemma geomRealNF_nonDeg (S : SimpSet) {d : ℕ} (w : S.obj d) (hw : NonDeg S d w)
    (t : StdSimplexInt d) :
    geomRealNF S (Quot.mk (GeomRealRel S) ⟨⟨d, w⟩, t.1⟩) = ⟨d, ⟨w, hw⟩, t⟩ := by
  change rawNF S ⟨⟨d, w⟩, t.1⟩ = _
  rw [rawNF_eq_of_decomp S (𝟙 _) t Function.injective_id
    (by rw [SimplexCategory.toTop.map_id]; rfl)
    (𝟙 _) w Function.surjective_id hw (by rw [S.map_id])]
  congr 2
  apply Subtype.ext
  change SimplexCategory.toTop.map (𝟙 _) t.1 = t.1
  rw [SimplexCategory.toTop.map_id]; rfl

lemma geomRealNF_dim_le (S : SimpSet) {m : ℕ} (x : S.obj m) (t : StdSimplex m) :
    (geomRealNF S (Quot.mk (GeomRealRel S) ⟨⟨m, x⟩, t⟩)).1 ≤ m := by
  obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
  obtain ⟨d, σ, w, hs, hn, hw⟩ := ez_exists S (S.map ι x)
  change (rawNF S ⟨⟨m, x⟩, t⟩).1 ≤ m
  rw [rawNF_eq_of_decomp S ι t₀ hι ht σ w hs hn hw]
  have h1 : d ≤ r := by
    have := Fintype.card_le_of_surjective σ.toOrderHom hs
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at this; omega
  have h2 : r ≤ m := by
    have := Fintype.card_le_of_injective ι.toOrderHom hι
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at this; omega
  exact le_trans h1 h2

lemma geomRealNF_mk_eq (S : SimpSet) (z : GeomReal S) :
    Quot.mk (GeomRealRel S)
      ⟨⟨(geomRealNF S z).1, (geomRealNF S z).2.1.1⟩, (geomRealNF S z).2.2.1⟩ = z := by
  induction z using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨m, x⟩, t⟩
    obtain ⟨r, ι, t₀, hι, ht⟩ := support_decomp t
    obtain ⟨d, σ, w, hs, hn, hw⟩ := ez_exists S (S.map ι x)
    change Quot.mk (GeomRealRel S)
        ⟨⟨(rawNF S ⟨⟨m, x⟩, t⟩).1, (rawNF S ⟨⟨m, x⟩, t⟩).2.1.1⟩,
          (rawNF S ⟨⟨m, x⟩, t⟩).2.2.1⟩ = _
    rw [rawNF_eq_of_decomp S ι t₀ hι ht σ w hs hn hw]
    have h1 := Quot.sound (@GeomRealRel.glue S _ _ σ w t₀.1)
    have h2 := Quot.sound (@GeomRealRel.glue S _ _ ι x t₀.1)
    rw [hw] at h1
    rw [ht] at h2
    exact h1.symm.trans h2

lemma geomRealNF_dim_lt_of_zero_coord (S : SimpSet) {k : ℕ} (w : S.obj k) (u : StdSimplex k)
    (i₀ : Fin (k + 1)) (hi₀ : u.1 i₀ = 0) :
    (geomRealNF S (Quot.mk (GeomRealRel S) ⟨⟨k, w⟩, u⟩)).1 < k := by
  obtain ⟨r', ι', t₀', hι', ht'⟩ := support_decomp u
  have hr'_lt : r' < k := by
    have hnotmem : i₀ ∉ Finset.univ.image ι'.toOrderHom := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hval := congrArg (fun v : StdSimplex k => v.1 i₀) ht'
      dsimp only at hval
      rw [toTopMap_apply] at hval
      have hpos : 0 < u.1 i₀ := by
        rw [← hval]
        exact lt_of_lt_of_le (t₀'.2 j) (Finset.single_le_sum (fun _ _ => zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      rw [hi₀] at hpos; exact lt_irrefl _ hpos
    have hsub : Finset.univ.image ι'.toOrderHom ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr (fun heq => hnotmem (heq ▸ Finset.mem_univ i₀))
    have hcard := Finset.card_lt_card hsub
    rw [Finset.card_image_of_injective _ hι'] at hcard
    simp only [Finset.card_univ, Fintype.card_fin, SimplexCategory.len_mk] at hcard
    omega
  have hglue := Quot.sound (@GeomRealRel.glue S _ _ ι' w t₀'.1)
  rw [ht'] at hglue
  have hdim := geomRealNF_dim_le S (S.map ι' w) t₀'.1
  rw [hglue] at hdim
  omega

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
