import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

/-!
# Normalized Cocycle Representatives and Simplicial Maps `Sing(X) → emSimpSet n`

Proves that every mod 2 singular cohomology class `x ∈ SingCohomology X n` (`n ≥ 1`) has a
normalized cocycle representative, and hence is pulled back from `emFundSimpClass n` along an
explicit simplicial map `φ : SimpMap (singSimpSet X) (emSimpSet n)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

/-- One normalization step: given a cocycle `z` vanishing on `σ_j` for all `j < p`, produce a
cohomologous cocycle `z'` vanishing on `σ_j` for all `j ≤ p`. -/
private lemma normalize_step {X : Type} [TopologicalSpace X] {m : ℕ}
    (p : ℕ) (hp : p < m + 1) (z : LinearMap.ker (coboundary X (m + 1)))
    (hz : ∀ (j : Fin (m + 1)), j.1 < p → ∀ τ : SingSimplex X m,
      z.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) = 0) :
    ∃ z' : LinearMap.ker (coboundary X (m + 1)),
      toCohomologyClass (m + 1) z' = toCohomologyClass (m + 1) z ∧
      ∀ (j : Fin (m + 1)), j.1 < p + 1 → ∀ τ : SingSimplex X m,
        z'.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) = 0 := by
  let k : Fin (m + 1) := ⟨p, hp⟩
  let ψ : SingCochain X m := fun ρ => z.1 (ρ.comp (SimplexCategory.toTop.map (SimplexCategory.σ k)))
  let z' : LinearMap.ker (coboundary X (m + 1)) := z + coboundaryToKer X m ψ
  have hcls : toCohomologyClass (m + 1) z' = toCohomologyClass (m + 1) z := by
    change Submodule.Quotient.mk (z + coboundaryToKer X m ψ) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have : z + coboundaryToKer X m ψ - z = coboundaryToKer X m ψ := add_sub_cancel_left z _
    rw [this]; exact ⟨ψ, rfl⟩
  refine ⟨z', hcls, ?_⟩
  intro j hj τ
  have hcomp_toTop : ∀ {a b c : ℕ} (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
      (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (σ : SingSimplex X c),
      (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
        σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
    intro a b c f g σ
    ext t
    change σ ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t)) =
      σ ((SimplexCategory.toTop.map (f ≫ g)) t)
    rw [SimplexCategory.toTop.map_comp]; rfl
  have hcob_eval :
      (coboundary X m ψ) (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) =
      ∑ i : Fin (m + 2),
        z.1 (τ.comp (SimplexCategory.toTop.map
          (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ j))) := by
    change ∑ i : Fin (m + 2),
      z.1 (((τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))).comp (faceMap i)).comp
        (SimplexCategory.toTop.map (SimplexCategory.σ k))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [faceMap, hcomp_toTop, hcomp_toTop, Category.assoc]
  by_cases hjk : j.1 < p
  · have hz0 : z.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) = 0 := hz j hjk τ
    change z.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) +
      (coboundary X m ψ) (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) = 0
    rw [hz0, zero_add, hcob_eval]
    have hterm : ∀ i : Fin (m + 2),
        i ≠ j.castSucc → i ≠ j.succ →
        z.1 (τ.comp (SimplexCategory.toTop.map
          (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ j))) = 0 := by
      intro i hi1 hi2
      by_cases hlt : i.1 < j.1
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [delta_comp_sigma_of_lt hlt, ← Category.assoc,
          sigma_comp_sigma_of_lt (by show j.1 - 1 < k.1; simp [k]; omega), Category.assoc,
          ← hcomp_toTop]
        exact hz ⟨j.1 - 1, by omega⟩ (by show j.1 - 1 < p; omega) _
      · have hgt : j.1 + 1 < i.1 := by
          have h1 : i.1 ≠ j.1 := fun h => hi1 (Fin.ext h)
          have h2 : i.1 ≠ j.1 + 1 := fun h => hi2 (Fin.ext h)
          omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [delta_comp_sigma_of_gt hgt, ← Category.assoc,
          sigma_comp_sigma_of_lt (by show j.1 < k.1; simp [k]; omega), Category.assoc,
          ← hcomp_toTop]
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
    change z.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ k))) +
      (coboundary X m ψ) (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ k))) = 0
    rw [hcob_eval]
    let k' : Fin (m + 2) := k.castSucc
    have hcoc :
        ∑ i : Fin (m + 3),
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k))) = 0 := by
      have h0 := congrFun z.2 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ k' ≫ SimplexCategory.σ k)))
      change ∑ i : Fin (m + 3),
        z.1 ((τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ k' ≫ SimplexCategory.σ k))).comp (faceMap i)) = 0 at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [faceMap, hcomp_toTop]
    have hlow_psi : ∀ i : Fin (m + 2), i.1 < k.1 →
        z.1 (τ.comp (SimplexCategory.toTop.map
          (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k))) = 0 := by
      intro i hi
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [delta_comp_sigma_of_lt hi, ← Category.assoc,
        sigma_comp_sigma_of_lt (by show k.1 - 1 < k.1; omega), Category.assoc, ← hcomp_toTop]
      exact hz ⟨k.1 - 1, by omega⟩ (by simp [k]; omega) _
    have hlow_coc : ∀ i : Fin (m + 3), i.1 < k.1 →
        z.1 (τ.comp (SimplexCategory.toTop.map
          (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k))) = 0 := by
      intro i hi
      rw [← Category.assoc, delta_comp_sigma_of_lt (by show i.1 < k'.1; simp [k']; exact hi),
        Category.assoc, ← hcomp_toTop]
      exact hz ⟨k'.1 - 1, by simp [k']; omega⟩ (by simp [k', k]; omega) _
    have hpsi_sum :
        (∑ i : Fin (m + 2),
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k)))) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => k.1 + 1 < i.1),
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 2) => k.1 + 1 < i.1)]
      have hrest :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => ¬ k.1 + 1 < i.1),
            z.1 (τ.comp (SimplexCategory.toTop.map
              (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k)))) = 0 := by
        have hsub : ({k.castSucc, k.succ} : Finset (Fin (m + 2))) ⊆
            Finset.univ.filter (fun i : Fin (m + 2) => ¬ k.1 + 1 < i.1) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hi with rfl | rfl <;> simp <;> omega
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
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k)))) =
        z.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ k))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 2 < i.1),
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k))) := by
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
        rcases hi with rfl | rfl | rfl <;> simp [a0, a1, a2, k'] <;> omega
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
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.σ k ≫ SimplexCategory.δ i ≫ SimplexCategory.σ k)))) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 2 < i.1),
          z.1 (τ.comp (SimplexCategory.toTop.map
            (SimplexCategory.δ i ≫ SimplexCategory.σ k' ≫ SimplexCategory.σ k))) := by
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
        congr 3
        rw [← Category.assoc (SimplexCategory.δ i.succ),
          delta_comp_sigma_of_gt (by show k'.1 + 1 < i.succ.1; simp [k']; omega)]
        have hσ : (⟨k'.1, by simp [k']⟩ : Fin (m + 1)) = k := Fin.ext (by simp [k'])
        have hδ : (⟨i.succ.1 - 1, by simp⟩ : Fin (m + 2)) = i := Fin.ext (by simp)
        rw [hσ, hδ, Category.assoc]
    rw [hpsi_sum, hbij, ← hcoc_split]
    exact hcoc

/-- Every singular cohomology class `x ∈ SingCohomology X n` (`n ≥ 1`) is pulled back from
`emFundSimpClass n` along an explicit simplicial map `singSimpSet X → emSimpSet n`. -/
theorem rep_by_simpMap (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X]
    (x : SingCohomology X n) :
    ∃ φ : SimpMap (singSimpSet X) (emSimpSet n),
      simpCohomologyMap φ n (emFundSimpClass n) = x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : LinearMap.ker (coboundary X (m + 1)),
      toCohomologyClass (m + 1) z0 = x := by
    refine Submodule.Quotient.induction_on _ x fun c => ⟨c, rfl⟩
  have hind : ∀ p : ℕ, p ≤ m + 1 →
      ∃ z : LinearMap.ker (coboundary X (m + 1)),
        toCohomologyClass (m + 1) z = x ∧
        ∀ (j : Fin (m + 1)), j.1 < p → ∀ τ : SingSimplex X m,
          z.1 (τ.comp (SimplexCategory.toTop.map (SimplexCategory.σ j))) = 0 := by
    intro p
    induction p with
    | zero =>
      intro _
      exact ⟨z0, hz0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ p ih =>
      intro hp
      obtain ⟨z, hzx, hz⟩ := ih (by omega)
      obtain ⟨z', hcls, hz'⟩ := normalize_step p (by omega) z hz
      exact ⟨z', hcls.trans hzx, hz'⟩
  obtain ⟨z, hzx, hnorm⟩ := hind (m + 1) (le_refl _)
  have hcomp_toTop : ∀ {a b c : ℕ} (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
      (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (σ : SingSimplex X c),
      (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
        σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
    intro a b c f g σ
    ext t
    change σ ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t)) =
      σ ((SimplexCategory.toTop.map (f ≫ g)) t)
    rw [SimplexCategory.toTop.map_comp]; rfl
  let φ : SimpMap (singSimpSet X) (emSimpSet (m + 1)) :=
    { toFun := fun r σ =>
        ⟨fun α => z.1 (σ.comp (SimplexCategory.toTop.map α)),
         fun α hnotinj => by
           obtain ⟨k, β, rfl⟩ := factor_through_sigma α hnotinj
           dsimp only
           rw [← hcomp_toTop]
           exact hnorm k k.2 (σ.comp (SimplexCategory.toTop.map β)),
         fun γ => by
           have h0 := congrFun z.2 (σ.comp (SimplexCategory.toTop.map γ))
           change ∑ i : Fin (m + 3),
             z.1 ((σ.comp (SimplexCategory.toTop.map γ)).comp (faceMap i)) = 0 at h0
           rw [← h0]
           refine Finset.sum_congr rfl fun i _ => ?_
           rw [faceMap, hcomp_toTop]⟩
      naturality := fun α σ => by
        apply Subtype.ext; ext β
        change z.1 ((σ.comp (SimplexCategory.toTop.map α)).comp (SimplexCategory.toTop.map β)) =
          z.1 (σ.comp (SimplexCategory.toTop.map (β ≫ α)))
        rw [hcomp_toTop] }
  refine ⟨φ, ?_⟩
  rw [← hzx]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext; ext σ
  change z.1 (σ.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (m + 1))))) = z.1 σ
  apply congrArg z.1
  apply ContinuousMap.ext; intro t
  let σ' : SingSimplex X (m + 1) := σ
  change σ' ((SimplexCategory.toTop.map (𝟙 _)) t) = σ' t
  rw [SimplexCategory.toTop.map_id]; rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
