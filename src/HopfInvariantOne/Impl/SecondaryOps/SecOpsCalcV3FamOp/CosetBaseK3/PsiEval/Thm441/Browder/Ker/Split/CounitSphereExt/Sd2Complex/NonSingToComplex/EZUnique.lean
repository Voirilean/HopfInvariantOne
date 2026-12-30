import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace

/-!
# Eilenberg–Zilber Uniqueness for Simplicial Sets

Proves that every simplex `x : B.obj m` has a unique factorization `x = B.map σ y`
with `σ : [m] ↠ [r]` surjective and `y : B.obj r` non-degenerate.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.EZUnique

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace

/-- Monotone endomorphism of `Fin (n + 1)` that is injective is the identity. -/
lemma simp_endo_eq_id_of_inj {n : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk n)
    (hα : Function.Injective α.toOrderHom) : α = 𝟙 (SimplexCategory.mk n) := by
  have hstrict : StrictMono α.toOrderHom := α.toOrderHom.monotone.strictMono_of_injective hα
  have hsurj : Function.Surjective α.toOrderHom := Finite.injective_iff_surjective.mp hα
  have him : Finset.univ.image α.toOrderHom = Finset.univ.image (id : Fin (n + 1) → Fin (n + 1)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, id_eq, exists_eq, iff_true]
    exact hsurj x
  have hfun := strictMono_eq_of_image_eq hstrict strictMono_id him
  apply SimplexCategory.Hom.ext
  ext i
  exact congrArg Fin.val (congrFun hfun i)

/-- Every surjective simplicial operator `σ : [m] ↠ [r]` admits a monotone section passing through
any chosen point `i₀ : Fin (m + 1)`. -/
lemma surj_section_through {m r : ℕ}
    (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk r)
    (hσ : Function.Surjective σ.toOrderHom) (i₀ : Fin (m + 1)) :
    ∃ s : SimplexCategory.mk r ⟶ SimplexCategory.mk m,
      s ≫ σ = 𝟙 (SimplexCategory.mk r) ∧ s.toOrderHom (σ.toOrderHom i₀) = i₀ := by
  have hne : ∀ j : Fin (r + 1), (Finset.univ.filter (fun i : Fin (m + 1) => σ.toOrderHom i = j)).Nonempty := by
    intro j
    obtain ⟨i, hi⟩ := hσ j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let f : Fin (r + 1) → Fin (m + 1) := fun j =>
    if j < σ.toOrderHom i₀ then
      (Finset.univ.filter (fun i : Fin (m + 1) => σ.toOrderHom i = j)).min' (hne j)
    else if j = σ.toOrderHom i₀ then i₀
    else
      (Finset.univ.filter (fun i : Fin (m + 1) => σ.toOrderHom i = j)).max' (hne j)
  have hf_sec : ∀ j, σ.toOrderHom (f j) = j := by
    intro j
    dsimp only [f]
    split_ifs with h1 h2
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne j))).2
    · exact h2.symm
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ (hne j))).2
  have hf_mono : Monotone f := by
    intro j₁ j₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_contra hgt
      have hfl : f j₂ < f j₁ := not_le.mp hgt
      have hσle : σ.toOrderHom (f j₂) ≤ σ.toOrderHom (f j₁) := σ.toOrderHom.monotone (le_of_lt hfl)
      rw [hf_sec j₂, hf_sec j₁] at hσle
      exact not_lt_of_ge hσle hlt
  refine ⟨SimplexCategory.mkHom ⟨f, hf_mono⟩, ?_, ?_⟩
  · apply SimplexCategory.Hom.ext
    ext j
    exact congrArg Fin.val (hf_sec j)
  · show f (σ.toOrderHom i₀) = i₀
    simp [f]

/-- Eilenberg–Zilber uniqueness: the factorization `x = B.map σ y` with `σ` surjective and
`y` non-degenerate is unique. -/
lemma eilenberg_zilber_unique (B : SimpSet) {m r₁ r₂ : ℕ}
    (σ₁ : SimplexCategory.mk m ⟶ SimplexCategory.mk r₁) (y₁ : B.obj r₁)
    (hσ₁ : Function.Surjective σ₁.toOrderHom) (hy₁ : ¬ IsDegenerate B y₁)
    (σ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk r₂) (y₂ : B.obj r₂)
    (hσ₂ : Function.Surjective σ₂.toOrderHom) (hy₂ : ¬ IsDegenerate B y₂)
    (heq : B.map σ₁ y₁ = B.map σ₂ y₂) :
    ∃ h : r₁ = r₂,
      σ₁ ≫ eqToHom (congrArg SimplexCategory.mk h) = σ₂ ∧
      B.map (eqToHom (congrArg SimplexCategory.mk h)) y₂ = y₁ := by
  have hle_aux : ∀ {a b : ℕ}
      (τ₁ : SimplexCategory.mk m ⟶ SimplexCategory.mk a) (z₁ : B.obj a)
      (_ : Function.Surjective τ₁.toOrderHom) (_ : ¬ IsDegenerate B z₁)
      (τ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk b) (z₂ : B.obj b)
      (_ : B.map τ₁ z₁ = B.map τ₂ z₂), a ≤ b := by
    intro a b τ₁ z₁ hτ₁ hz₁ τ₂ z₂ hEq
    obtain ⟨s, hs, _⟩ := surj_section_through τ₁ hτ₁ ⟨0, Nat.succ_pos m⟩
    have hz : z₁ = B.map (s ≫ τ₂) z₂ := by
      calc
        z₁ = B.map (𝟙 _) z₁ := (B.map_id z₁).symm
        _ = B.map (s ≫ τ₁) z₁ := by rw [hs]
        _ = B.map s (B.map τ₁ z₁) := B.map_comp s τ₁ z₁
        _ = B.map s (B.map τ₂ z₂) := by rw [hEq]
        _ = B.map (s ≫ τ₂) z₂ := (B.map_comp s τ₂ z₂).symm
    obtain ⟨c, e, i, hc_le, _, hi_inj, hfac⟩ := epi_mono_factor (s ≫ τ₂)
    by_contra hgt
    have hlt : b < a := not_le.mp hgt
    have hc_lt : c < a := lt_of_le_of_lt hc_le hlt
    exact hz₁ ⟨c, e, B.map i z₂, hc_lt, by rw [← B.map_comp, hfac, ← hz]⟩
  have hr : r₁ = r₂ := le_antisymm
    (hle_aux σ₁ y₁ hσ₁ hy₁ σ₂ y₂ heq)
    (hle_aux σ₂ y₂ hσ₂ hy₂ σ₁ y₁ heq.symm)
  subst hr
  have hs_id : ∀ (i₀ : Fin (m + 1)),
      ∃ s : SimplexCategory.mk r₁ ⟶ SimplexCategory.mk m,
        s ≫ σ₁ = 𝟙 _ ∧ s.toOrderHom (σ₁.toOrderHom i₀) = i₀ ∧ s ≫ σ₂ = 𝟙 _ := by
    intro i₀
    obtain ⟨s, hs, hi₀⟩ := surj_section_through σ₁ hσ₁ i₀
    have hz : y₁ = B.map (s ≫ σ₂) y₂ := by
      calc
        y₁ = B.map (𝟙 _) y₁ := (B.map_id y₁).symm
        _ = B.map (s ≫ σ₁) y₁ := by rw [hs]
        _ = B.map s (B.map σ₁ y₁) := B.map_comp s σ₁ y₁
        _ = B.map s (B.map σ₂ y₂) := by rw [heq]
        _ = B.map (s ≫ σ₂) y₂ := (B.map_comp s σ₂ y₂).symm
    obtain ⟨c, e, i, hc_le, hsurj_e, hi_inj, hfac⟩ := epi_mono_factor (s ≫ σ₂)
    have hceq : c = r₁ := by
      by_contra hne
      have hlt : c < r₁ := lt_of_le_of_ne hc_le hne
      exact hy₁ ⟨c, e, B.map i y₂, hlt, by rw [← B.map_comp, hfac, ← hz]⟩
    subst hceq
    have he_inj : Function.Injective e.toOrderHom :=
      Finite.injective_iff_surjective.mpr hsurj_e
    have hcomp_inj : Function.Injective (s ≫ σ₂).toOrderHom := by
      rw [← hfac]; exact hi_inj.comp he_inj
    exact ⟨s, hs, hi₀, simp_endo_eq_id_of_inj (s ≫ σ₂) hcomp_inj⟩
  refine ⟨rfl, ?_, ?_⟩
  · simp only [eqToHom_refl, Category.comp_id]
    apply SimplexCategory.Hom.ext
    ext i₀
    obtain ⟨s, _, hi₀, hs₂⟩ := hs_id i₀
    have h1 : σ₂.toOrderHom (s.toOrderHom (σ₁.toOrderHom i₀)) = σ₁.toOrderHom i₀ := by
      have := congrArg (fun (q : SimplexCategory.mk r₁ ⟶ SimplexCategory.mk r₁) =>
        q.toOrderHom (σ₁.toOrderHom i₀)) hs₂
      exact this
    rw [hi₀] at h1
    exact congrArg Fin.val h1.symm
  · simp only [eqToHom_refl, B.map_id]
    obtain ⟨s, hs₁, _, hs₂⟩ := hs_id ⟨0, Nat.succ_pos m⟩
    calc
      y₂ = B.map (𝟙 _) y₂ := (B.map_id y₂).symm
      _ = B.map (s ≫ σ₂) y₂ := by rw [hs₂]
      _ = B.map s (B.map σ₂ y₂) := B.map_comp s σ₂ y₂
      _ = B.map s (B.map σ₁ y₁) := by rw [← heq]
      _ = B.map (s ≫ σ₁) y₁ := (B.map_comp s σ₁ y₁).symm
      _ = B.map (𝟙 _) y₁ := by rw [hs₁]
      _ = y₁ := B.map_id y₁

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.EZUnique
