import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

/-!
# Normalized Simplicial Cohomology Isomorphism for Arbitrary `SimpSet`

Proves `NormSimpCohomIsoStatement`: for every simplicial set `S` and degree `q`, the canonical map
`normToSimpCohom S q : NormSimpCohomology S q →ₗ[ZMod 2] SimpCohomology S q` is bijective.

Both surjectivity and injectivity follow from a single cochain normalization lemma:
any `(m + 1)`-cochain `z` whose coboundary `δ z` is normalized can be adjusted by a coboundary `δ b`
so that `z + δ b` is normalized.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

private lemma isDegenerate_zero_false (S : SimpSet) (x : S.obj 0) : ¬ IsDegenerate S x := by
  rintro ⟨m, _, _, hm, _⟩
  exact Nat.not_lt_zero m hm

private lemma mem_norm_of_vanish_sigma (S : SimpSet) {m : ℕ} (z : SimpCochain S (m + 1))
    (hz : ∀ (j : Fin (m + 1)) (τ : S.obj m), z (S.map (SimplexCategory.σ j) τ) = 0) :
    z ∈ NormSimpCochain S (m + 1) := by
  rintro _ ⟨r, α, y, hr, rfl⟩
  have hnotinj : ¬ Function.Injective α.toOrderHom := by
    intro hinj
    have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
    simp only [Fintype.card_fin] at hcard
    change m + 2 ≤ r + 1 at hcard
    omega
  obtain ⟨k, β, hα⟩ := factor_through_sigma α hnotinj
  rw [← hα, S.map_comp]
  exact hz k (S.map β y)

/-- One normalization step on an arbitrary `SimpSet`: given `z : SimpCochain S (m + 1)` whose
coboundary `δ z` is normalized and which vanishes on `S.map (σ j) τ` for all `j < p`, produce
`ψ : SimpCochain S m` so that `z + δ ψ` vanishes on `S.map (σ j) τ` for all `j < p + 1`. -/
private lemma normalize_cochain_step (S : SimpSet) {m : ℕ}
    (p : ℕ) (hp : p < m + 1) (z : SimpCochain S (m + 1))
    (hdz : simpCoboundary S (m + 1) z ∈ NormSimpCochain S (m + 2))
    (hz : ∀ (j : Fin (m + 1)), j.1 < p → ∀ τ : S.obj m, z (S.map (SimplexCategory.σ j) τ) = 0) :
    ∃ ψ : SimpCochain S m,
      ∀ (j : Fin (m + 1)), j.1 < p + 1 → ∀ τ : S.obj m,
        (z + simpCoboundary S m ψ) (S.map (SimplexCategory.σ j) τ) = 0 := by
  let k : Fin (m + 1) := ⟨p, hp⟩
  let ψ : SimpCochain S m := fun ρ => z (S.map (SimplexCategory.σ k) ρ)
  refine ⟨ψ, ?_⟩
  intro j hj τ
  have hcob_eval :
      (simpCoboundary S m ψ) (S.map (SimplexCategory.σ j) τ) =
      ∑ i : Fin (m + 2),
        z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ j) τ) := by
    change ∑ i : Fin (m + 2),
      z (S.map (SimplexCategory.σ k) (S.map (SimplexCategory.δ i) (S.map (SimplexCategory.σ j) τ))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← S.map_comp, ← S.map_comp, Category.assoc]
  by_cases hjk : j.1 < p
  · have hz0 : z (S.map (SimplexCategory.σ j) τ) = 0 := hz j hjk τ
    change z (S.map (SimplexCategory.σ j) τ) +
      (simpCoboundary S m ψ) (S.map (SimplexCategory.σ j) τ) = 0
    rw [hz0, zero_add, hcob_eval]
    have hterm : ∀ i : Fin (m + 2), i ≠ j.castSucc → i ≠ j.succ →
        z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ j) τ) = 0 := by
      intro i hi1 hi2
      by_cases hlt : i.1 < j.1
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [delta_comp_sigma_of_lt hlt, ← Category.assoc,
          sigma_comp_sigma_of_lt (by show j.1 - 1 < k.1; simp [k]; omega),
          Category.assoc, S.map_comp]
        exact hz ⟨j.1 - 1, by omega⟩ (by show j.1 - 1 < p; omega) _
      · have hgt : j.1 + 1 < i.1 := by
          have h1 : i.1 ≠ j.1 := fun h => hi1 (Fin.ext h)
          have h2 : i.1 ≠ j.1 + 1 := fun h => hi2 (Fin.ext h)
          omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [delta_comp_sigma_of_gt hgt, ← Category.assoc,
          sigma_comp_sigma_of_lt (by show j.1 < k.1; simp [k]; omega),
          Category.assoc, S.map_comp]
        exact hz ⟨j.1, by omega⟩ (by show j.1 < p; omega) _
    rw [← Finset.sum_subset (s₁ := {j.castSucc, j.succ}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (Fin.castSucc_lt_succ j).ne,
        delta_castSucc_comp_sigma j, delta_succ_comp_sigma j, Category.comp_id]
      exact CharTwo.add_self_eq_zero _
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hterm i hi.1 hi.2
  · have hjeq : j = k := Fin.ext (by simp [k]; omega)
    subst hjeq
    change z (S.map (SimplexCategory.σ k) τ) +
      (simpCoboundary S m ψ) (S.map (SimplexCategory.σ k) τ) = 0
    rw [hcob_eval]
    let k' : Fin (m + 2) := k.castSucc
    have hcoc :
        ∑ i : Fin (m + 3),
          z (S.map (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ) = 0 := by
      have hdeg : IsDegenerate S (S.map (SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ) :=
        ⟨m, SimplexCategory.σ k' ≫ SimplexCategory.σ k, τ, by omega, rfl⟩
      have h0 : (simpCoboundary S (m + 1) z)
          (S.map (SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ) = 0 :=
        hdz _ hdeg
      change ∑ i : Fin (m + 3),
        z (S.map (SimplexCategory.δ i) (S.map (SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ)) = 0 at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.map_comp]
    have hlow_psi : ∀ i : Fin (m + 2), i.1 < k.1 →
        z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k) τ) = 0 := by
      intro i hi
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [delta_comp_sigma_of_lt hi, ← Category.assoc,
        sigma_comp_sigma_of_lt (by show k.1 - 1 < k.1; omega), Category.assoc, S.map_comp]
      exact hz ⟨k.1 - 1, by omega⟩ (by simp [k]; omega) _
    have hlow_coc : ∀ i : Fin (m + 3), i.1 < k.1 →
        z (S.map (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ) = 0 := by
      intro i hi
      rw [← Category.assoc, delta_comp_sigma_of_lt (by show i.1 < k'.1; simp [k']; exact hi),
        Category.assoc, S.map_comp]
      exact hz ⟨k'.1 - 1, by simp [k']; omega⟩ (by simp [k', k]; omega) _
    have hpsi_sum :
        (∑ i : Fin (m + 2),
          z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k) τ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => k.1 + 1 < i.1),
          z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k) τ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 2) => k.1 + 1 < i.1)]
      have hrest :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => ¬ k.1 + 1 < i.1),
            z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k) τ)) = 0 := by
        have hsub : ({k.castSucc, k.succ} : Finset (Fin (m + 2))) ⊆
            Finset.univ.filter (fun i : Fin (m + 2) => ¬ k.1 + 1 < i.1) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hi with rfl | rfl <;> simp
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (Fin.castSucc_lt_succ k).ne,
            delta_castSucc_comp_sigma k, delta_succ_comp_sigma k, Category.comp_id]
          exact CharTwo.add_self_eq_zero _
        · intro i hi hni
          have hle : i.1 ≤ k.1 + 1 := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
          have hlt : i.1 < k.1 := by
            have h1 : i.1 ≠ k.1 := fun h => hni.1 (Fin.ext h)
            have h2 : i.1 ≠ k.1 + 1 := fun h => hni.2 (Fin.ext h)
            omega
          exact hlow_psi i hlt
      rw [hrest, add_zero]
    have hcoc_split :
        (∑ i : Fin (m + 3),
          z (S.map (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ)) =
        z (S.map (SimplexCategory.σ k) τ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 2 < i.1),
          z (S.map (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 3) => k.1 + 2 < i.1),
        add_comm]
      congr 1
      let a0 : Fin (m + 3) := k'.castSucc
      let a1 : Fin (m + 3) := k'.succ
      let a2 : Fin (m + 3) := ⟨k.1 + 2, by omega⟩
      have hsub : ({a0, a1, a2} : Finset (Fin (m + 3))) ⊆
          Finset.univ.filter (fun i : Fin (m + 3) => ¬ k.1 + 2 < i.1) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hi with rfl | rfl | rfl <;> simp [a0, a1, a2, k']
      rw [← Finset.sum_subset hsub]
      · have h01 : a0 ≠ a1 := (Fin.castSucc_lt_succ k').ne
        have h02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; simp [a0, a2, k'] at this
        have h12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; simp [a1, a2, k'] at this
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
        have ha0 : SimplexCategory.δ a0 ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k = SimplexCategory.σ k := by
          rw [← Category.assoc, delta_castSucc_comp_sigma k', Category.id_comp]
        have ha1 : SimplexCategory.δ a1 ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k = SimplexCategory.σ k := by
          rw [← Category.assoc, delta_succ_comp_sigma k', Category.id_comp]
        have ha2 : SimplexCategory.δ a2 ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k = SimplexCategory.σ k := by
          rw [← Category.assoc, delta_comp_sigma_of_gt (by show k'.1 + 1 < a2.1; simp [k', a2])]
          have hδ : (⟨a2.1 - 1, by simp [a2]⟩ : Fin (m + 2)) = k.succ := Fin.ext (by simp [a2])
          have hσ : (⟨k'.1, by simp [k']⟩ : Fin (m + 1)) = k := Fin.ext (by simp [k'])
          rw [hδ, hσ, Category.assoc, delta_succ_comp_sigma k, Category.comp_id]
        rw [ha0, ha1, ha2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · intro i hi hni
        have hle : i.1 ≤ k.1 + 2 := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        have hlt : i.1 < k.1 := by
          have h1 : i.1 ≠ k.1 := fun h => hni.1 (Fin.ext (by simp [a0, k']; exact h))
          have h2 : i.1 ≠ k.1 + 1 := fun h => hni.2.1 (Fin.ext (by simp [a1, k']; exact h))
          have h3 : i.1 ≠ k.1 + 2 := fun h => hni.2.2 (Fin.ext (by simp [a2]; exact h))
          omega
        exact hlow_coc i hlt
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => k.1 + 1 < i.1),
          z (S.map (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k) τ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 2 < i.1),
          z (S.map (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k) τ) := by
      refine Finset.sum_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp; omega
      · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
      · intro q hq
        have hlt := (Finset.mem_filter.mp hq).2
        refine ⟨⟨q.1 - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp; omega
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        dsimp only
        have hm_eq :
            SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k =
            SimplexCategory.δ i.succ ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k := by
          rw [← Category.assoc (SimplexCategory.δ i.succ),
            delta_comp_sigma_of_gt (by show k'.1 + 1 < i.succ.1; simp [k']; omega)]
          have hσ : (⟨k'.1, by simp [k']⟩ : Fin (m + 1)) = k := Fin.ext (by simp [k'])
          have hδ : (⟨i.succ.1 - 1, by simp⟩ : Fin (m + 2)) = i := Fin.ext (by simp)
          rw [hσ, hδ, Category.assoc]
        rw [hm_eq]
    rw [hpsi_sum, hbij, ← hcoc_split]
    exact hcoc

/-- Any `(m + 1)`-cochain `z` whose coboundary is normalized can be adjusted by a coboundary `δ b`
to become normalized. -/
private lemma exists_normalized_add_coboundary (S : SimpSet) (m : ℕ)
    (z : SimpCochain S (m + 1))
    (hdz : simpCoboundary S (m + 1) z ∈ NormSimpCochain S (m + 2)) :
    ∃ b : SimpCochain S m, z + simpCoboundary S m b ∈ NormSimpCochain S (m + 1) := by
  have hind : ∀ p : ℕ, p ≤ m + 1 →
      ∃ b : SimpCochain S m,
        ∀ (j : Fin (m + 1)), j.1 < p → ∀ τ : S.obj m,
          (z + simpCoboundary S m b) (S.map (SimplexCategory.σ j) τ) = 0 := by
    intro p
    induction p with
    | zero =>
      intro _
      exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ p ih =>
      intro hp
      obtain ⟨b, hb⟩ := ih (by omega)
      have hdz' : simpCoboundary S (m + 1) (z + simpCoboundary S m b) ∈ NormSimpCochain S (m + 2) := by
        rw [map_add]
        have hdd : simpCoboundary S (m + 1) (simpCoboundary S m b) = 0 :=
          LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S m) b
        rw [hdd, add_zero]
        exact hdz
      obtain ⟨ψ, hψ⟩ := normalize_cochain_step S p (by omega) (z + simpCoboundary S m b) hdz' hb
      refine ⟨b + ψ, fun j hj τ => ?_⟩
      rw [map_add, ← add_assoc]
      exact hψ j hj τ
  obtain ⟨b, hb⟩ := hind (m + 1) (le_refl _)
  exact ⟨b, mem_norm_of_vanish_sigma S _ fun j τ => hb j j.2 τ⟩

/-- Normalized mod 2 simplicial cohomology is isomorphic to full simplicial cohomology. -/
theorem normSimpCohomIso : NormSimpCohomIsoStatement := by
  intro S q
  cases q with
  | zero =>
    refine ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x : LinearMap.ker (simpCoboundary S 0) => x.1) hab)), fun y => ?_⟩
    let yNorm : NormSimpCochain S 0 := ⟨y.1, fun x hx => absurd hx (isDegenerate_zero_false S x)⟩
    refine ⟨⟨yNorm, Subtype.ext y.2⟩, Subtype.ext rfl⟩
  | succ m =>
    constructor
    · intro a b hab
      refine Submodule.Quotient.induction_on _ a (fun c =>
        Submodule.Quotient.induction_on _ b (fun d hcd => ?_)) hab
      rw [Submodule.Quotient.eq]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hcd
      rw [Submodule.Quotient.eq] at hcd
      rcases hcd with ⟨u, hu⟩
      have hu_val : simpCoboundary S m u = c.1.1 - d.1.1 := congrArg Subtype.val hu
      cases m with
      | zero =>
        refine ⟨⟨u, fun x hx => absurd hx (isDegenerate_zero_false S x)⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact hu_val
      | succ m' =>
        have hdu : simpCoboundary S (m' + 1) u ∈ NormSimpCochain S (m' + 2) := by
          rw [hu_val]; exact (NormSimpCochain S (m' + 2)).sub_mem c.1.2 d.1.2
        obtain ⟨ψ, hψ⟩ := exists_normalized_add_coboundary S m' u hdu
        refine ⟨⟨u + simpCoboundary S m' ψ, hψ⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        change simpCoboundary S (m' + 1) (u + simpCoboundary S m' ψ) = c.1.1 - d.1.1
        rw [map_add]
        have hdd : simpCoboundary S (m' + 1) (simpCoboundary S m' ψ) = 0 :=
          LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S m') ψ
        rw [hdd, add_zero, hu_val]
    · intro y
      refine Submodule.Quotient.induction_on _ y fun z => ?_
      have hdz : simpCoboundary S (m + 1) z.1 ∈ NormSimpCochain S (m + 2) := by
        rw [z.2]; exact (NormSimpCochain S (m + 2)).zero_mem
      obtain ⟨b, hb⟩ := exists_normalized_add_coboundary S m z.1 hdz
      have hcoc : normSimpCoboundary S (m + 1) ⟨z.1 + simpCoboundary S m b, hb⟩ = 0 := by
        apply Subtype.ext
        change simpCoboundary S (m + 1) (z.1 + simpCoboundary S m b) = 0
        rw [map_add, z.2, zero_add]
        exact LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S m) b
      refine ⟨Submodule.Quotient.mk ⟨⟨z.1 + simpCoboundary S m b, hb⟩, hcoc⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      refine ⟨b, Subtype.ext ?_⟩
      change simpCoboundary S m b = z.1 + simpCoboundary S m b - z.1
      rw [add_sub_cancel_left]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
