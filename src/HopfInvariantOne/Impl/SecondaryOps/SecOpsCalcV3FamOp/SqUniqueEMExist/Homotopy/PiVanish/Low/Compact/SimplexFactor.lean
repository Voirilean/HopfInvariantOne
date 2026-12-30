import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit

/-!
# Simplicial Epi–Mono Factorization and Eilenberg–Zilber Uniqueness

Provides elementary finite-order factorization lemmas for `SimplexCategory` and
Eilenberg–Zilber uniqueness of surjective degeneracies on non-degenerate simplices.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- A `k`-simplex is degenerate if it comes from a strictly lower-dimensional simplex. -/
def IsDegenerate (S : SimpSet) {k : ℕ} (x : S.obj k) : Prop :=
  ∃ (d : ℕ) (σ : SimplexCategory.mk k ⟶ SimplexCategory.mk d) (y : S.obj d),
    d < k ∧ S.map σ y = x

/-- Formula for `SimplexCategory.toTop.map` on coordinates. -/
lemma toTopMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

/-- Any morphism `α : [m] ⟶ [n]` factors as a surjection `σ : [m] ↠ [r]` followed by
an injection `ι : [r] ↪ [n]` with `r ≤ n`. -/
lemma epi_mono_factor {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    ∃ (r : ℕ) (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk r)
      (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n),
      r ≤ n ∧ Function.Surjective σ.toOrderHom ∧ Function.Injective ι.toOrderHom ∧
      σ ≫ ι = α := by
  let img : Finset (Fin (n + 1)) := Finset.univ.image α.toOrderHom
  have hne : img.Nonempty := ⟨α.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hpos : 0 < img.card := Finset.Nonempty.card_pos hne
  let r : ℕ := img.card - 1
  have hr : img.card = r + 1 := (Nat.sub_add_cancel hpos).symm
  have hrn : r ≤ n := by
    have hle : img.card ≤ Fintype.card (Fin (n + 1)) := Finset.card_le_univ img
    simp only [Fintype.card_fin] at hle
    omega
  let e : Fin (r + 1) ≃o img := img.orderIsoOfFin hr
  let ιHom : Fin (r + 1) →o Fin (n + 1) :=
    ⟨fun b => (e b).1, fun a b hab => e.monotone hab⟩
  let σHom : Fin (m + 1) →o Fin (r + 1) :=
    ⟨fun i => e.symm ⟨α.toOrderHom i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
     fun i j hij => e.symm.monotone (α.toOrderHom.monotone hij)⟩
  let σ : SimplexCategory.mk m ⟶ SimplexCategory.mk r := SimplexCategory.mkHom σHom
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n := SimplexCategory.mkHom ιHom
  refine ⟨r, σ, ι, hrn, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e b).2
    refine ⟨i, ?_⟩
    change e.symm ⟨α.toOrderHom i, _⟩ = b
    apply e.injective
    apply Subtype.ext
    simpa using hi
  · intro a b hab
    apply e.injective
    exact Subtype.ext hab
  · apply SimplexCategory.Hom.ext
    ext i
    apply congrArg Fin.val
    change (e (e.symm ⟨α.toOrderHom i, _⟩)).1 = α.toOrderHom i
    simp

/-- A surjective monotone map `Fin (d + 1) → Fin (d + 1)` is the identity. -/
lemma orderHom_eq_id_of_surj {d : ℕ} (f : Fin (d + 1) →o Fin (d + 1))
    (hsurj : Function.Surjective f) : ∀ i, f i = i := by
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  have hstrict : StrictMono f := f.monotone.strictMono_of_injective hinj
  intro i
  have hle : i ≤ f i := hstrict.id_le i
  by_contra hne
  have hlt : i < f i := lt_of_le_of_ne hle (Ne.symm hne)
  have hge : ∀ k : Fin (d + 1), i ≤ k → k < f k := by
    intro k hk
    induction k using Fin.inductionOn with
    | zero =>
      have : i = 0 := le_antisymm hk (Fin.zero_le _)
      subst this; exact hlt
    | succ k ih =>
      by_cases hki : i ≤ k.castSucc
      · have h1 := ih hki
        have h2 := hstrict (Fin.castSucc_lt_succ k)
        exact lt_of_le_of_lt (Nat.succ_le_of_lt h1) h2
      · have : k.succ = i := by
          have h1 : k.1 < i.1 := not_le.mp hki
          have h2 : i.1 ≤ k.1 + 1 := hk
          ext
          change k.1 + 1 = i.1
          omega
        rw [this]; exact hlt
  have hlast := hge (Fin.last d) (Fin.le_last i)
  exact not_lt_of_ge (Fin.le_last (f (Fin.last d))) hlast

/-- For a surjection `σ : [r] ↠ [d]` and any `j : Fin (r + 1)`, there is a section
`s : [d] ⟶ [r]` with `s ≫ σ = 𝟙` and `s (σ j) = j`. -/
lemma exists_section_through {r d : ℕ}
    (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective σ.toOrderHom) (j : Fin (r + 1)) :
    ∃ s : SimplexCategory.mk d ⟶ SimplexCategory.mk r,
      s ≫ σ = 𝟙 (SimplexCategory.mk d) ∧ s.toOrderHom (σ.toOrderHom j) = j := by
  classical
  let F : Fin (d + 1) → Finset (Fin (r + 1)) := fun a =>
    Finset.univ.filter (fun k : Fin (r + 1) => σ.toOrderHom k = a)
  have hFne : ∀ a : Fin (d + 1), (F a).Nonempty := by
    intro a
    obtain ⟨k, hk⟩ := hsurj a
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let pick : Fin (d + 1) → Fin (r + 1) := fun a =>
    if a = σ.toOrderHom j then j else (F a).min' (hFne a)
  have hpick_mem : ∀ a : Fin (d + 1), σ.toOrderHom (pick a) = a := by
    intro a
    by_cases ha : a = σ.toOrderHom j
    · simp [pick, ha]
    · simp only [pick, ha, ite_false]
      exact (Finset.mem_filter.mp (Finset.min'_mem (F a) (hFne a))).2
  have hmono : Monotone pick := by
    intro a b hab
    by_cases heq : a = b
    · subst heq; exact le_rfl
    · have hlt : a < b := lt_of_le_of_ne hab heq
      by_contra hnot
      have hgt : pick b < pick a := lt_of_not_ge hnot
      have hle' : σ.toOrderHom (pick b) ≤ σ.toOrderHom (pick a) :=
        σ.toOrderHom.monotone (le_of_lt hgt)
      rw [hpick_mem b, hpick_mem a] at hle'
      exact not_lt_of_ge hle' hlt
  let s : SimplexCategory.mk d ⟶ SimplexCategory.mk r := SimplexCategory.mkHom ⟨pick, hmono⟩
  refine ⟨s, ?_, ?_⟩
  · apply SimplexCategory.Hom.ext
    ext a
    exact congrArg Fin.val (hpick_mem a)
  · simp [s, pick]

/-- Eilenberg–Zilber uniqueness for surjective degeneracies on non-degenerate simplices. -/
lemma eilenberg_zilber_unique {S : SimpSet} {r d₁ d₂ : ℕ}
    (σ₁ : SimplexCategory.mk r ⟶ SimplexCategory.mk d₁)
    (σ₂ : SimplexCategory.mk r ⟶ SimplexCategory.mk d₂)
    (hsurj₁ : Function.Surjective σ₁.toOrderHom)
    (hsurj₂ : Function.Surjective σ₂.toOrderHom)
    (y₁ : S.obj d₁) (y₂ : S.obj d₂)
    (hnd₁ : ¬ IsDegenerate S y₁) (hnd₂ : ¬ IsDegenerate S y₂)
    (heq : S.map σ₁ y₁ = S.map σ₂ y₂) :
    ∃ h : d₁ = d₂, (h ▸ σ₁) = σ₂ ∧ (h ▸ y₁) = y₂ := by
  obtain ⟨s₁, hs₁, _⟩ := exists_section_through σ₁ hsurj₁ 0
  obtain ⟨s₂, hs₂, _⟩ := exists_section_through σ₂ hsurj₂ 0
  have hy₁ : S.map (s₁ ≫ σ₂) y₂ = y₁ := by
    rw [S.map_comp, ← heq, ← S.map_comp, hs₁, S.map_id]
  have hy₂ : S.map (s₂ ≫ σ₁) y₁ = y₂ := by
    rw [S.map_comp, heq, ← S.map_comp, hs₂, S.map_id]
  have hd₁₂ : d₁ ≤ d₂ := by
    by_contra hlt
    exact hnd₁ ⟨d₂, s₁ ≫ σ₂, y₂, by omega, hy₁⟩
  have hd₂₁ : d₂ ≤ d₁ := by
    by_contra hlt
    exact hnd₂ ⟨d₁, s₂ ≫ σ₁, y₁, by omega, hy₂⟩
  have hd : d₁ = d₂ := le_antisymm hd₁₂ hd₂₁
  subst hd
  have hcomp_id : ∀ s : SimplexCategory.mk d₁ ⟶ SimplexCategory.mk r,
      s ≫ σ₁ = 𝟙 _ → s ≫ σ₂ = 𝟙 _ := by
    intro s hs
    have hy1' : S.map (s ≫ σ₂) y₂ = y₁ := by
      rw [S.map_comp, ← heq, ← S.map_comp, hs, S.map_id]
    obtain ⟨r', τ, ι, hr', hτ_surj, hι_inj, hfac⟩ := epi_mono_factor (s ≫ σ₂)
    have hsurj_comp : Function.Surjective (s ≫ σ₂).toOrderHom := by
      by_contra hns
      have hr'lt : r' < d₁ := by
        by_contra hge
        have hreq : r' = d₁ := by omega
        subst hreq
        have hι_surj : Function.Surjective ι.toOrderHom :=
          Finite.injective_iff_surjective.mp hι_inj
        exact hns (by rw [← hfac]; exact hι_surj.comp hτ_surj)
      exact hnd₁ ⟨r', τ, S.map ι y₂, hr'lt, by rw [← S.map_comp, hfac, hy1']⟩
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val (orderHom_eq_id_of_surj (s ≫ σ₂).toOrderHom hsurj_comp i)
  have hσ : σ₁ = σ₂ := by
    apply SimplexCategory.Hom.ext
    ext j
    apply congrArg Fin.val
    obtain ⟨s, hs, hsj⟩ := exists_section_through σ₁ hsurj₁ j
    have hid := hcomp_id s hs
    have h1 : (s ≫ σ₂).toOrderHom (σ₁.toOrderHom j) = σ₁.toOrderHom j := by
      rw [hid]; rfl
    change σ₁.toOrderHom j = σ₂.toOrderHom j
    have h2 : (s ≫ σ₂).toOrderHom (σ₁.toOrderHom j) = σ₂.toOrderHom j := by
      change σ₂.toOrderHom (s.toOrderHom (σ₁.toOrderHom j)) = σ₂.toOrderHom j
      rw [hsj]
    exact h1.symm.trans h2
  subst hσ
  have hy : y₁ = y₂ := by
    rw [← hy₁, hcomp_id s₁ hs₁, S.map_id]
  exact ⟨rfl, rfl, hy⟩

/-- Every `t : StdSimplex m` is the image of an interior point `t_int : StdSimplex r` under
an injection `ι : [r] ↪ [m]`. -/
lemma support_decomp {m : ℕ} (t : StdSimplex m) :
    ∃ (r : ℕ) (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) (t_int : StdSimplex r),
      Function.Injective ι.toOrderHom ∧ (∀ j : Fin (r + 1), 0 < t_int.1 j) ∧
      SimplexCategory.toTop.map ι t_int = t := by
  classical
  let supp : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) => 0 < t.1 i)
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ i : Fin (m + 1), t.1 i = 0 := by
      intro i
      by_contra hnz
      have hpos : 0 < t.1 i := pos_iff_ne_zero.mpr hnz
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hemp] at hmem
      exact Finset.not_mem_empty i hmem
    have hsum : ∑ i : Fin (m + 1), t.1 i = 1 := t.2
    simp [hzero] at hsum
  have hpos_card : 0 < supp.card := Finset.Nonempty.card_pos hne
  let r : ℕ := supp.card - 1
  have hr : supp.card = r + 1 := (Nat.sub_add_cancel hpos_card).symm
  let e : Fin (r + 1) ≃o supp := supp.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m :=
    SimplexCategory.mkHom ⟨fun j => (e j).1, fun a b hab => e.monotone hab⟩
  have hι_inj : Function.Injective ι.toOrderHom := fun a b hab => e.injective (Subtype.ext hab)
  have hsum : ∑ j : Fin (r + 1), t.1 (ι.toOrderHom j) = 1 := by
    have h1 : ∑ j : Fin (r + 1), t.1 (e j).1 = ∑ a ∈ supp, t.1 a := by
      refine Finset.sum_bij (fun j _ => (e j).1) (fun j _ => (e j).2) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ hab; exact hι_inj hab
      · intro a ha; exact ⟨e.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩
    have h2 : ∑ a ∈ supp, t.1 a = ∑ a : Fin (m + 1), t.1 a := by
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hnot : ¬ 0 < t.1 a := fun hpos => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩)
      exact le_antisymm (not_lt.mp hnot) (zero_le _)
    have ht2 : ∑ a : Fin (m + 1), t.1 a = 1 := t.2
    exact h1.trans (h2.trans ht2)
  let t_int : StdSimplex r := ⟨fun j => t.1 (ι.toOrderHom j), hsum⟩
  refine ⟨r, ι, t_int, hι_inj, fun j => (Finset.mem_filter.mp (e j).2).2, ?_⟩
  apply Subtype.ext
  funext (a : Fin (m + 1))
  rw [toTopMap_apply]
  by_cases ha : a ∈ supp
  · let j₀ : Fin (r + 1) := e.symm ⟨a, ha⟩
    have hj₀ : ι.toOrderHom j₀ = a := by simp [ι, j₀]
    have hsing : Finset.univ.filter (fun j : Fin (r + 1) => ι.toOrderHom j = a) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hι_inj (h.trans hj₀.symm), fun h => by rw [h, hj₀]⟩
    rw [hsing, Finset.sum_singleton]
    change t.1 (ι.toOrderHom j₀) = t.1 a
    rw [hj₀]
  · have hemp : Finset.univ.filter (fun j : Fin (r + 1) => ι.toOrderHom j = a) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      intro h
      exact ha (h ▸ (e j).2)
    rw [hemp, Finset.sum_empty]
    have hnot : ¬ 0 < t.1 a := fun hpos => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩)
    exact (le_antisymm (not_lt.mp hnot) (zero_le _)).symm

/-- Every `x : S.obj r` factors as `S.map σ y` with `σ` surjective and `y` non-degenerate. -/
lemma nondeg_decomp (S : SimpSet) {r : ℕ} (x : S.obj r) :
    ∃ (d : ℕ) (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (y : S.obj d),
      Function.Surjective σ.toOrderHom ∧ ¬ IsDegenerate S y ∧ S.map σ y = x := by
  classical
  let P : ℕ → Prop := fun d => ∃ (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (y : S.obj d),
    S.map σ y = x
  have hex : ∃ d, P d := ⟨r, 𝟙 _, x, S.map_id x⟩
  let d := Nat.find hex
  obtain ⟨σ, y, hσy⟩ := Nat.find_spec hex
  have hmin : ∀ d' < d, ¬ P d' := fun d' hlt => Nat.find_min hex hlt
  have hnd : ¬ IsDegenerate S y := by
    rintro ⟨d', τ, y', hd', rfl⟩
    exact hmin d' hd' ⟨σ ≫ τ, y', by rw [S.map_comp, hσy]⟩
  obtain ⟨d', σ', ι', hd'le, hsurj', hinj', hfac⟩ := epi_mono_factor σ
  have hd'eq : d' = d := by
    by_contra hne
    have hlt : d' < d := lt_of_le_of_ne hd'le hne
    exact hmin d' hlt ⟨σ', S.map ι' y, by rw [← S.map_comp, hfac, hσy]⟩
  subst hd'eq
  have hι_surj : Function.Surjective ι'.toOrderHom :=
    Finite.injective_iff_surjective.mp hinj'
  have hσ_surj : Function.Surjective σ.toOrderHom := by
    rw [← hfac]
    exact hι_surj.comp hsurj'
  exact ⟨d, σ, y, hσ_surj, hnd, hσy⟩

/-- Surjective simplicial maps preserve strict positivity of barycentric coordinates. -/
lemma toTopMap_pos_of_surj {r d : ℕ} (σ : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective σ.toOrderHom) (t : StdSimplex r)
    (ht : ∀ j : Fin (r + 1), 0 < t.1 j) :
    ∀ a : Fin (d + 1), 0 < (SimplexCategory.toTop.map σ t).1 a := by
  intro a
  rw [toTopMap_apply]
  obtain ⟨j, hj⟩ := hsurj a
  have hmem : j ∈ Finset.univ.filter (fun i : Fin (r + 1) => σ.toOrderHom i = a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact lt_of_lt_of_le (ht j) (Finset.single_le_sum (fun _ _ => zero_le _) hmem)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
