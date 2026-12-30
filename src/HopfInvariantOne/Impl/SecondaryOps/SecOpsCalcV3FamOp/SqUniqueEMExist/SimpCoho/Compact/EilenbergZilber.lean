import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-!
# Eilenberg–Zilber Factorization in `SimplexCategory` and `SimpSet`

Establishes:
1. Epi–mono factorization in `SimplexCategory`.
2. Pointed sections for surjective morphisms in `SimplexCategory`.
3. Existence and uniqueness of the Eilenberg–Zilber factorization of any simplex `x : S.obj n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-- Epi–mono factorization of any morphism in `SimplexCategory`. -/
lemma simplex_epi_mono {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    ∃ (k : ℕ) (π : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
      (ι : SimplexCategory.mk k ⟶ SimplexCategory.mk n),
      k ≤ m ∧ k ≤ n ∧
      Function.Surjective π.toOrderHom ∧ StrictMono ι.toOrderHom ∧ π ≫ ι = α := by
  let I : Finset (Fin (n + 1)) := Finset.univ.image α.toOrderHom
  have hIne : I.Nonempty := ⟨α.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hcard_pos : 0 < I.card := hIne.card_pos
  have hcard_m : I.card ≤ m + 1 := by
    calc I.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
      _ = m + 1 := by simp
  have hcard_n : I.card ≤ n + 1 := by
    simpa using Finset.card_le_univ I
  let k : ℕ := I.card - 1
  have hk : I.card = k + 1 := by omega
  let e : Fin (k + 1) ≃o I := I.orderIsoOfFin hk
  let ι : SimplexCategory.mk k ⟶ SimplexCategory.mk n :=
    SimplexCategory.Hom.mk ⟨fun j => (e j).1, fun _ _ h => e.monotone h⟩
  let π : SimplexCategory.mk m ⟶ SimplexCategory.mk k :=
    SimplexCategory.Hom.mk
      ⟨fun i => e.symm ⟨α.toOrderHom i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
       fun _ _ h => e.symm.monotone (Subtype.mk_le_mk.mpr (α.toOrderHom.monotone h))⟩
  refine ⟨k, π, ι, by omega, by omega, ?_, ?_, ?_⟩
  · intro j
    rcases Finset.mem_image.mp (e j).2 with ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    change e.symm ⟨α.toOrderHom i, _⟩ = j
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hi
  · intro a b hab
    exact e.strictMono hab
  · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    change (e (e.symm ⟨α.toOrderHom i, _⟩)).1 = α.toOrderHom i
    rw [e.apply_symm_apply]

/-- Any surjective morphism in `SimplexCategory` admits a section hitting a prescribed point. -/
lemma exists_pointed_section {n k : ℕ}
    (ρ : SimplexCategory.mk n ⟶ SimplexCategory.mk k)
    (hρ : Function.Surjective ρ.toOrderHom) (i₀ : Fin (n + 1)) :
    ∃ s : SimplexCategory.mk k ⟶ SimplexCategory.mk n,
      s ≫ ρ = 𝟙 (SimplexCategory.mk k) ∧ s.toOrderHom (ρ.toOrderHom i₀) = i₀ := by
  classical
  have hfib : ∀ j : Fin (k + 1),
      (Finset.univ.filter (fun a : Fin (n + 1) => ρ.toOrderHom a = j)).Nonempty := by
    intro j
    rcases hρ j with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  let f : Fin (k + 1) → Fin (n + 1) := fun j =>
    if j = ρ.toOrderHom i₀ then i₀
    else (Finset.univ.filter (fun a : Fin (n + 1) => ρ.toOrderHom a = j)).min' (hfib j)
  have hf_sec : ∀ j, ρ.toOrderHom (f j) = j := by
    intro j
    dsimp only [f]
    split_ifs with h
    · exact h.symm
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ (hfib j))).2
  have hf_mono : Monotone f := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · by_contra hle
      have hba : f b ≤ f a := le_of_not_ge hle
      have h1 : b ≤ a := by
        rw [← hf_sec b, ← hf_sec a]
        exact ρ.toOrderHom.monotone hba
      exact not_lt_of_ge h1 hlt
  refine ⟨SimplexCategory.Hom.mk ⟨f, hf_mono⟩, ?_, ?_⟩
  · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    exact hf_sec j
  · change f (ρ.toOrderHom i₀) = i₀
    simp [f]

/-- A strictly monotone endomorphism of `Fin m` is the identity. -/
lemma strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ i : Fin m, f i = i := by
  have hge : ∀ (j : ℕ) (hj : j < m), j ≤ (f ⟨j, hj⟩).1 := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j < m := by omega
      have h1 := ih hj'
      have hlt : f ⟨j, hj'⟩ < f ⟨j + 1, hj⟩ := hf (Fin.lt_def.mpr (by dsimp; omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
  have hle : ∀ (d : ℕ) (i : Fin m), m - 1 - i.1 = d → (f i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have htop : i.1 = m - 1 := by omega
      have := (f i).2
      omega
    | succ d ih =>
      intro i hi
      have hi1 : i.1 + 1 < m := by omega
      have hnext : (f ⟨i.1 + 1, hi1⟩).1 ≤ i.1 + 1 := ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
      have hlt : f i < f ⟨i.1 + 1, hi1⟩ := hf (Fin.lt_def.mpr (by dsimp; omega))
      exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hnext)
  intro i
  exact Fin.ext (le_antisymm (hle (m - 1 - i.1) i rfl) (hge i.1 i.2))

/-- Existence of Eilenberg–Zilber factorization. -/
lemma ez_exists (S : SimpSet) :
    ∀ (n : ℕ) (x : S.obj n),
      ∃ (k : ℕ) (ρ : SimplexCategory.mk n ⟶ SimplexCategory.mk k) (y : NonDeg S k),
        Function.Surjective ρ.toOrderHom ∧ S.map ρ y.1 = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x
    by_cases hdeg : IsDegenerate S x
    · rcases hdeg with ⟨m, α, z, hmn, rfl⟩
      rcases simplex_epi_mono α with ⟨r, π, ι, _, hrm, hπ, _, rfl⟩
      rcases ih r (lt_of_le_of_lt hrm hmn) (S.map ι z) with ⟨k, ρ', y, hρ', hy⟩
      refine ⟨k, π ≫ ρ', y, hρ'.comp hπ, ?_⟩
      rw [S.map_comp, hy, ← S.map_comp]
    · exact ⟨n, 𝟙 (SimplexCategory.mk n), ⟨x, hdeg⟩, Function.surjective_id, S.map_id x⟩

/-- Uniqueness of Eilenberg–Zilber factorization. -/
lemma ez_unique {S : SimpSet} {n k₁ k₂ : ℕ}
    {ρ₁ : SimplexCategory.mk n ⟶ SimplexCategory.mk k₁}
    {ρ₂ : SimplexCategory.mk n ⟶ SimplexCategory.mk k₂}
    {y₁ : NonDeg S k₁} {y₂ : NonDeg S k₂}
    (hρ₁ : Function.Surjective ρ₁.toOrderHom) (hρ₂ : Function.Surjective ρ₂.toOrderHom)
    (heq : S.map ρ₁ y₁.1 = S.map ρ₂ y₂.1) :
    ∃ hk : k₁ = k₂,
      (hk ▸ y₁ : NonDeg S k₂) = y₂ ∧
      (hk ▸ ρ₁ : SimplexCategory.mk n ⟶ SimplexCategory.mk k₂) = ρ₂ := by
  have hle : ∀ {a b : ℕ}
      (f : SimplexCategory.mk n ⟶ SimplexCategory.mk a)
      (g : SimplexCategory.mk n ⟶ SimplexCategory.mk b)
      (u : NonDeg S a) (v : NonDeg S b),
      Function.Surjective f.toOrderHom → S.map f u.1 = S.map g v.1 → a ≤ b := by
    intro a b f g u v hf huv
    by_contra hlt
    have hba : b < a := lt_of_not_ge hlt
    rcases exists_pointed_section f hf 0 with ⟨s, hs, _⟩
    have hu : S.map (s ≫ g) v.1 = u.1 := by
      rw [S.map_comp, ← huv, ← S.map_comp, hs, S.map_id]
    exact u.2 ⟨b, s ≫ g, v.1, hba, hu⟩
  have hk : k₁ = k₂ := le_antisymm (hle ρ₁ ρ₂ y₁ y₂ hρ₁ heq) (hle ρ₂ ρ₁ y₂ y₁ hρ₂ heq.symm)
  subst hk
  have hsec_id : ∀ s : SimplexCategory.mk k₁ ⟶ SimplexCategory.mk n,
      s ≫ ρ₁ = 𝟙 _ → s ≫ ρ₂ = 𝟙 _ := by
    intro s hs
    have hy : S.map (s ≫ ρ₂) y₂.1 = y₁.1 := by
      rw [S.map_comp, ← heq, ← S.map_comp, hs, S.map_id]
    rcases simplex_epi_mono (s ≫ ρ₂) with ⟨r, π, ι, hrk, _, hπ, hι, hfac⟩
    have hr : r = k₁ := by
      by_contra hne
      have hlt : r < k₁ := lt_of_le_of_ne hrk hne
      rw [← hfac, S.map_comp] at hy
      exact y₁.2 ⟨r, π, S.map ι y₂.1, hlt, hy⟩
    subst hr
    have hι_id : ι = 𝟙 _ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact strictMono_fin_eq_id hι i
    have hsurj : Function.Surjective (s ≫ ρ₂).toOrderHom := by
      rw [← hfac, hι_id, Category.comp_id]
      exact hπ
    have hinj : Function.Injective (s ≫ ρ₂).toOrderHom :=
      Finite.injective_iff_surjective.mpr hsurj
    have hstrict : StrictMono (s ≫ ρ₂).toOrderHom :=
      (s ≫ ρ₂).toOrderHom.monotone.strictMono_of_injective hinj
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact strictMono_fin_eq_id hstrict i
  refine ⟨rfl, ?_, ?_⟩
  · rcases exists_pointed_section ρ₁ hρ₁ 0 with ⟨s, hs, _⟩
    have h1 : y₁.1 = y₂.1 := by
      calc y₁.1 = S.map (𝟙 _) y₁.1 := (S.map_id _).symm
        _ = S.map (s ≫ ρ₁) y₁.1 := by rw [hs]
        _ = S.map s (S.map ρ₁ y₁.1) := S.map_comp _ _ _
        _ = S.map s (S.map ρ₂ y₂.1) := by rw [heq]
        _ = S.map (s ≫ ρ₂) y₂.1 := (S.map_comp _ _ _).symm
        _ = S.map (𝟙 _) y₂.1 := by rw [hsec_id s hs]
        _ = y₂.1 := S.map_id _
    exact Subtype.ext h1
  · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rcases exists_pointed_section ρ₁ hρ₁ i with ⟨s, hs, hsi⟩
    have hsid := hsec_id s hs
    have h1 : (s ≫ ρ₂).toOrderHom (ρ₁.toOrderHom i) = ρ₁.toOrderHom i := by
      rw [hsid]; rfl
    change ρ₂.toOrderHom (s.toOrderHom (ρ₁.toOrderHom i)) = ρ₁.toOrderHom i at h1
    rw [hsi] at h1
    exact h1.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact
