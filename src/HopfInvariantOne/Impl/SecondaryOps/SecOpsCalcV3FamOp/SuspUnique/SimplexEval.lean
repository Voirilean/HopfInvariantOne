import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SimplexRelCohom

/-!
# Fundamental Evaluation Isomorphism `H^d(Δ^d, ∂Δ^d; ℤ₂) ≃ₗ[ℤ₂] ℤ₂`

Defines `relEvalSimplex d : RelSingCohomology (StdSimplex d) (bdrySimplex d) d →ₗ[ZMod 2] ZMod 2`
sending `[φ] ↦ φ (ContinuousMap.id (StdSimplex d))`, and proves it is bijective for all `d : ℕ`
by induction on `d` using excision on the horn of `bdrySimplex (d + 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision (barycenter)
open scoped Classical

private abbrev hiB' : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

/-! ### Face map coordinate identities -/

lemma faceMap_coord_val {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (j : Fin (n + 2)) :
    (faceMap i t).1 j = ∑ a : Fin (n + 1), if i.succAbove a = j then t.1 a else 0 := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

lemma faceMap_apply_self {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) :
    (faceMap i t).1 i = 0 := by
  rw [faceMap_coord_val]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [if_neg (Fin.succAbove_ne i a)]

lemma faceMap_apply_succAbove {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (a : Fin (n + 1)) :
    (faceMap i t).1 (i.succAbove a) = t.1 a := by
  rw [faceMap_coord_val, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [if_neg (fun h => hba (Fin.succAbove_right_injective h))]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma range_faceMap_subset_bdry {n : ℕ} (i : Fin (n + 2)) :
    Set.range (faceMap i) ⊆ bdrySimplex (n + 1) := by
  rintro _ ⟨t, rfl⟩; exact ⟨i, faceMap_apply_self i t⟩

/-! ### Evaluation map `relEvalSimplex` -/

/-- Evaluation of a relative `d`-cohomology class on `(StdSimplex d, bdrySimplex d)` at `id`. -/
noncomputable def relEvalSimplex : ∀ d : ℕ,
    RelSingCohomology (StdSimplex d) (bdrySimplex d) d →ₗ[ZMod 2] ZMod 2
  | 0 =>
    { toFun := fun φ => φ.1.1 (ContinuousMap.id (StdSimplex 0))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | n + 1 =>
    Submodule.liftQ (LinearMap.range (relCoboundaryToKer (StdSimplex (n + 1)) (bdrySimplex (n + 1)) n))
      { toFun := fun φ => φ.1.1 (ContinuousMap.id (StdSimplex (n + 1)))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        rintro φ ⟨α, rfl⟩
        change ∑ i : Fin (n + 2), α.1 ((ContinuousMap.id (StdSimplex (n + 1))).comp (faceMap i)) = 0
        exact Finset.sum_eq_zero fun i _ => α.2 _ (range_faceMap_subset_bdry i))

@[simp] lemma relEvalSimplex_succ_mk (n : ℕ)
    (φ : LinearMap.ker (relCoboundary (StdSimplex (n + 1)) (bdrySimplex (n + 1)) (n + 1))) :
    relEvalSimplex (n + 1) (Submodule.Quotient.mk φ) = φ.1.1 (ContinuousMap.id (StdSimplex (n + 1))) :=
  rfl

/-! ### Base cases `d = 0` and `d = 1` -/

private lemma relEvalSimplex_zero_bijective : Function.Bijective (relEvalSimplex 0) := by
  refine bijective_of_finrank_one_of_ne_zero (relEvalSimplex 0)
    ((relCohomology_simplex 0 0).1 rfl) (Module.finrank_self (ZMod 2)) ?_
  intro h0
  let c : RelSingCohomology (StdSimplex 0) (bdrySimplex 0) 0 :=
    ⟨⟨fun _ => 1, fun σ hσ => by
        exfalso; obtain ⟨i, hi⟩ := hσ ⟨barycenter 0, rfl⟩
        have htot : ∑ k : Fin 1, (σ (barycenter 0)).1 k = 1 := (σ (barycenter 0)).2
        rw [Fin.sum_univ_one] at htot
        rw [Fin.eq_zero i, htot] at hi; exact one_ne_zero hi⟩, by
      apply Subtype.ext; ext σ
      change (∑ _ : Fin 2, (1 : ZMod 2)) = 0; rw [Fin.sum_univ_two]; decide⟩
  have h1 := LinearMap.congr_fun h0 c
  change (1 : ZMod 2) = 0 at h1; exact one_ne_zero h1

private lemma relEvalSimplex_one_bijective : Function.Bijective (relEvalSimplex 1) := by
  refine bijective_of_finrank_one_of_ne_zero (relEvalSimplex 1)
    ((relCohomology_simplex 1 1).1 rfl) (Module.finrank_self (ZMod 2)) ?_
  intro h0
  let f : SingCochain (StdSimplex 1) 0 := fun σ =>
    if (σ (barycenter 0)).1 (0 : Fin 2) = 0 then 1 else 0
  have hrel : coboundary (StdSimplex 1) 0 f ∈ RelSingCochain (StdSimplex 1) (bdrySimplex 1) 1 := by
    intro σ hσ
    have h01 : ∀ t : StdSimplex 1, (σ t).1 (0 : Fin 2) = 0 ∨ (σ t).1 (0 : Fin 2) = 1 := by
      intro t; have htot : ∑ k : Fin 2, (σ t).1 k = 1 := (σ t).2; rw [Fin.sum_univ_two] at htot
      obtain ⟨j, hj⟩ := hσ ⟨t, rfl⟩; fin_cases j
      · exact Or.inl hj
      · rw [show (σ t).1 (1 : Fin 2) = 0 from hj, add_zero] at htot; exact Or.inr htot
    let g : C(StdSimplex 1, DiscreteIdx Bool) :=
      ⟨fun t => ⟨decide ((σ t).1 (0 : Fin 2) = 0)⟩, by
        rw [continuous_discrete_rng]; intro ⟨b⟩
        have heq : (fun t => (⟨decide ((σ t).1 (0 : Fin 2) = 0)⟩ : DiscreteIdx Bool)) ⁻¹' {⟨b⟩} =
            if b then {t | (σ t).1 (0 : Fin 2) < 1} else {t | 0 < (σ t).1 (0 : Fin 2)} := by
          ext t; cases b <;> rcases h01 t with h | h <;> simp [h]
        rw [heq]
        have hc : Continuous (fun t => (σ t).1 (0 : Fin 2)) :=
          (continuous_apply (0 : Fin 2)).comp (continuous_subtype_val.comp σ.continuous)
        split_ifs
        · exact isOpen_lt hc continuous_const
        · exact isOpen_lt continuous_const hc⟩
    have hdec : decide ((σ (faceMap (0 : Fin 2) (barycenter 0))).1 (0 : Fin 2) = 0) =
        decide ((σ (faceMap (1 : Fin 2) (barycenter 0))).1 (0 : Fin 2) = 0) :=
      congrArg DiscreteIdx.val
        ((continuous_stdSimplex_discrete_const g _).trans (continuous_stdSimplex_discrete_const g _).symm)
    change ∑ i : Fin 2, f (σ.comp (faceMap i)) = 0
    rw [Fin.sum_univ_two]
    have heq : f (σ.comp (faceMap 0)) = f (σ.comp (faceMap 1)) := by
      change (if (σ (faceMap 0 (barycenter 0))).1 (0 : Fin 2) = 0 then (1 : ZMod 2) else 0) =
        if (σ (faceMap 1 (barycenter 0))).1 (0 : Fin 2) = 0 then 1 else 0
      by_cases h : (σ (faceMap 0 (barycenter 0))).1 (0 : Fin 2) = 0
      · have h' : (σ (faceMap 1 (barycenter 0))).1 (0 : Fin 2) = 0 := by simpa [h] using hdec.symm
        simp [h, h']
      · have h' : (σ (faceMap 1 (barycenter 0))).1 (0 : Fin 2) ≠ 0 := by
          intro h1; simp [h, h1] at hdec
        simp [h, h']
    rw [heq]; exact CharTwo.add_self_eq_zero _
  have hcocyc : relCoboundary (StdSimplex 1) (bdrySimplex 1) 1 ⟨coboundary (StdSimplex 1) 0 f, hrel⟩ = 0 := by
    apply Subtype.ext
    change ((coboundary (StdSimplex 1) 1).comp (coboundary (StdSimplex 1) 0)) f = 0
    rw [coboundary_comp_coboundary]; rfl
  let c : RelSingCohomology (StdSimplex 1) (bdrySimplex 1) 1 :=
    Submodule.Quotient.mk ⟨⟨coboundary (StdSimplex 1) 0 f, hrel⟩, hcocyc⟩
  have h1 := LinearMap.congr_fun h0 c
  rw [LinearMap.zero_apply, relEvalSimplex_succ_mk] at h1
  change ∑ i : Fin 2, f ((ContinuousMap.id (StdSimplex 1)).comp (faceMap i)) = 0 at h1
  rw [Fin.sum_univ_two] at h1
  have hf0 : (faceMap (0 : Fin 2) (barycenter 0)).1 (0 : Fin 2) = 0 := faceMap_apply_self 0 _
  have hf1 : (faceMap (1 : Fin 2) (barycenter 0)).1 (0 : Fin 2) = 1 := by
    have htot : ∑ k : Fin 2, (faceMap (1 : Fin 2) (barycenter 0)).1 k = 1 := (faceMap 1 (barycenter 0)).2
    rw [Fin.sum_univ_two, faceMap_apply_self 1, add_zero] at htot; exact htot
  change (if (faceMap (0 : Fin 2) (barycenter 0)).1 (0 : Fin 2) = 0 then (1 : ZMod 2) else 0) +
    (if (faceMap (1 : Fin 2) (barycenter 0)).1 (0 : Fin 2) = 0 then 1 else 0) = 0 at h1
  rw [hf0, hf1] at h1; simp at h1

/-! ### Inductive step `d + 1 → d + 2` via horn excision on `bdrySimplex (d + 2)` -/

private noncomputable def minPosCoord {d : ℕ} (t : StdSimplex (d + 1)) : NNReal :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (d + 1) => t.1 j.succ)

private lemma minPosCoord_le {d : ℕ} (t : StdSimplex (d + 1)) (j : Fin (d + 1)) :
    minPosCoord t ≤ t.1 j.succ :=
  Finset.inf'_le (f := fun k : Fin (d + 1) => t.1 k.succ) (Finset.mem_univ j)

private lemma minPosCoord_eq_zero_of_pos_zero {d : ℕ} (t : bdrySimplex (d + 1))
    (ht0 : (0 : NNReal) < t.1.1 (0 : Fin (d + 2))) : minPosCoord t.1 = 0 := by
  obtain ⟨i, hi⟩ := t.2
  refine Fin.cases ?_ ?_ i hi
  · intro h0; exact absurd h0 (ne_of_gt ht0)
  · intro j hj; exact le_antisymm (hj ▸ minPosCoord_le t.1 j) (zero_le _)

private lemma continuous_minPosCoord (d : ℕ) : Continuous (minPosCoord (d := d)) := by
  have hfin : ∀ (S : Finset (Fin (d + 1))) (hS : S.Nonempty),
      Continuous (fun t : StdSimplex (d + 1) => S.inf' hS (fun j => t.1 j.succ)) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hS
      by_cases hs : s.Nonempty
      · have heq : (fun t : StdSimplex (d + 1) => (insert a s).inf' hS (fun j => t.1 j.succ)) =
            fun t => min (t.1 a.succ) (s.inf' hs (fun j => t.1 j.succ)) := by
          funext t; exact Finset.inf'_insert hs _
        rw [heq]; exact ((continuous_apply a.succ).comp continuous_subtype_val).min (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        have heq : (fun t : StdSimplex (d + 1) =>
            (insert a (∅ : Finset (Fin (d + 1)))).inf' hS (fun j : Fin (d + 1) => t.1 j.succ)) =
            fun t => t.1 a.succ := by
          funext t; exact Finset.inf'_singleton (f := fun j : Fin (d + 1) => t.1 j.succ)
        rw [heq]; exact (continuous_apply a.succ).comp continuous_subtype_val
  exact hfin Finset.univ Finset.univ_nonempty

private noncomputable def face0Inv (d : ℕ)
    (t : ↑(({t : bdrySimplex (d + 1) | (0 : NNReal) < t.1.1 (0 : Fin (d + 2))} :
      Set (bdrySimplex (d + 1)))ᶜ : Set (bdrySimplex (d + 1)))) : StdSimplex d :=
  ⟨fun j => t.1.1.1 j.succ, by
    have hnot : ¬ (0 : NNReal) < t.1.1.1 (0 : Fin (d + 2)) := t.2
    have ht0 : t.1.1.1 (0 : Fin (d + 2)) = 0 := le_antisymm (not_lt.mp hnot) (zero_le _)
    have htot : ∑ i : Fin (d + 2), t.1.1.1 i = 1 := t.1.1.2
    rw [Fin.sum_univ_succ, ht0, zero_add] at htot; exact htot⟩

private noncomputable def face0Homeo (d : ℕ) :
    StdSimplex d ≃ₜ
      (({t : bdrySimplex (d + 1) | (0 : NNReal) < t.1.1 (0 : Fin (d + 2))} :
        Set (bdrySimplex (d + 1)))ᶜ : Set (bdrySimplex (d + 1))) where
  toFun u := ⟨⟨faceMap (0 : Fin (d + 2)) u, ⟨0, faceMap_apply_self (0 : Fin (d + 2)) u⟩⟩, by
    change ¬ (0 : NNReal) < (faceMap (0 : Fin (d + 2)) u).1 (0 : Fin (d + 2))
    rw [faceMap_apply_self (0 : Fin (d + 2)) u]; exact lt_irrefl 0⟩
  invFun := face0Inv d
  left_inv u := by
    apply Subtype.ext; funext j; exact faceMap_apply_succAbove (0 : Fin (d + 2)) u j
  right_inv t := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i
    refine Fin.cases ?_ ?_ i
    · have hnot : ¬ (0 : NNReal) < t.1.1.1 (0 : Fin (d + 2)) := t.2
      change (faceMap (0 : Fin (d + 2)) (face0Inv d t)).1 (0 : Fin (d + 2)) = t.1.1.1 (0 : Fin (d + 2))
      rw [faceMap_apply_self (0 : Fin (d + 2))]
      exact (le_antisymm (not_lt.mp hnot) (zero_le _)).symm
    · intro j
      exact faceMap_apply_succAbove (0 : Fin (d + 2)) (face0Inv d t) j
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (faceMap (0 : Fin (d + 2))).continuous
        (fun u => ⟨0, faceMap_apply_self (0 : Fin (d + 2)) u⟩))
      (fun u => by
        change ¬ (0 : NNReal) < (faceMap (0 : Fin (d + 2)) u).1 (0 : Fin (d + 2))
        rw [faceMap_apply_self (0 : Fin (d + 2)) u]; exact lt_irrefl 0)
  continuous_invFun :=
    Continuous.subtype_mk (continuous_pi fun j =>
      (continuous_apply j.succ).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))) (fun t => (face0Inv d t).2)

private lemma relEvalSimplex_step (n : ℕ)
    (ih : Function.Bijective (relEvalSimplex (n + 1))) :
    Function.Bijective (relEvalSimplex (n + 2)) := by
  set d := n + 1
  set c : NNReal := ((2 * (d + 1) : ℕ) : NNReal)⁻¹
  have hc_pos : (0 : NNReal) < c := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hc_lt : ((d + 1 : ℕ) : NNReal) * c < 1 := by
    have hpos : (0 : NNReal) < ((2 * (d + 1) : ℕ) : NNReal) := Nat.cast_pos.mpr (by omega)
    rw [show ((d + 1 : ℕ) : NNReal) * c = ((d + 1 : ℕ) : NNReal) / ((2 * (d + 1) : ℕ) : NNReal) by
      rw [div_eq_mul_inv], div_lt_one hpos]
    exact_mod_cast (by omega : d + 1 < 2 * (d + 1))
  let X := bdrySimplex (d + 1)
  let A_horn : Set X := {t | minPosCoord t.1 ≤ c}
  let H_horn : Set X := {t | minPosCoord t.1 = 0}
  let U_horn : Set X := {t | (0 : NNReal) < t.1.1 (0 : Fin (d + 2))}
  -- 1. Excision of U_horn from (X, A_horn)
  have hUA : closure U_horn ⊆ interior A_horn := by
    have hU_sub : U_horn ⊆ H_horn := fun t ht => minPosCoord_eq_zero_of_pos_zero t ht
    have hH_closed : IsClosed H_horn :=
      isClosed_eq ((continuous_minPosCoord d).comp continuous_subtype_val) continuous_const
    have hopen : IsOpen {t : X | minPosCoord t.1 < c} :=
      isOpen_lt ((continuous_minPosCoord d).comp continuous_subtype_val) continuous_const
    have hH_sub_open : H_horn ⊆ {t : X | minPosCoord t.1 < c} := fun t ht => by
      change minPosCoord t.1 < c; rw [ht]; exact hc_pos
    have hopen_sub : {t : X | minPosCoord t.1 < c} ⊆ A_horn :=
      fun _ (ht : minPosCoord _ < c) => (le_of_lt ht : minPosCoord _ ≤ c)
    exact (closure_minimal hU_sub hH_closed).trans
      (hH_sub_open.trans (interior_maximal hopen_sub hopen))
  -- 2. Composition f0 : (StdSimplex d, bdrySimplex d) → (X, A_horn) induces a bijection on H^d
  let f0 : C(StdSimplex d, X) := ⟨fun u => ⟨faceMap (0 : Fin (d + 2)) u, ⟨0, faceMap_apply_self 0 u⟩⟩,
    (faceMap (0 : Fin (d + 2))).continuous.subtype_mk _⟩
  have hf0_collar : Set.MapsTo f0 (simplexCollar d c) A_horn := fun u hu => by
    change minPosCoord (faceMap (0 : Fin (d + 2)) u) ≤ c
    have heq : minPosCoord (faceMap (0 : Fin (d + 2)) u) = minCoord u := by
      unfold minPosCoord minCoord
      exact Finset.inf'_congr Finset.univ_nonempty rfl fun j _ => faceMap_apply_succAbove (0 : Fin (d + 2)) u j
    rw [heq]; exact hu
  have hbdry_collar : Set.MapsTo (ContinuousMap.id (StdSimplex d)) (bdrySimplex d) (simplexCollar d c) :=
    fun t ht => by change minCoord t ≤ c; rw [(minCoord_eq_zero_iff t).mpr ht]; exact zero_le c
  have hf0_bdry : Set.MapsTo f0 (bdrySimplex d) A_horn := fun u hu => hf0_collar (hbdry_collar hu)
  have hf0_bij : Function.Bijective (relCohomologyMap f0 hf0_bdry d) := by
    have h1 := excision U_horn A_horn hUA d
    let A_sub : Set ↑(U_hornᶜ : Set X) := {x | (x : X) ∈ A_horn}
    let e_fwd : C(StdSimplex d, ↑(U_hornᶜ : Set X)) := ⟨face0Homeo d, (face0Homeo d).continuous⟩
    let e_bwd : C(↑(U_hornᶜ : Set X), StdSimplex d) := ⟨(face0Homeo d).symm, (face0Homeo d).symm.continuous⟩
    have hA_fwd : Set.MapsTo e_fwd (simplexCollar d c) A_sub := hf0_collar
    have hA_bwd : Set.MapsTo e_bwd A_sub (simplexCollar d c) := fun t ht => ht
    have h2 : Function.Bijective (relCohomologyMap (A := simplexCollar d c) (B := A_sub) e_fwd hA_fwd d) := by
      have hl : relCohomologyMap (A := simplexCollar d c) (B := simplexCollar d c)
          (e_bwd.comp e_fwd) (fun x hx => hA_bwd (hA_fwd hx)) d = LinearMap.id := by
        have heq : e_bwd.comp e_fwd = ContinuousMap.id (StdSimplex d) :=
          ContinuousMap.ext fun u => (face0Homeo d).left_inv u
        simpa [heq] using relCohomologyMap_id (StdSimplex d) (simplexCollar d c) d
      have hr : relCohomologyMap (A := A_sub) (B := A_sub)
          (e_fwd.comp e_bwd) (fun y hy => hA_fwd (hA_bwd hy)) d = LinearMap.id := by
        have heq : e_fwd.comp e_bwd = ContinuousMap.id ↑(U_hornᶜ : Set X) :=
          ContinuousMap.ext fun t => (face0Homeo d).right_inv t
        simpa [heq] using relCohomologyMap_id ↑(U_hornᶜ : Set X) A_sub d
      rw [relCohomologyMap_comp] at hl hr
      refine ⟨fun x₁ x₂ hx => ?_, fun y => ⟨relCohomologyMap e_bwd hA_bwd d y, LinearMap.congr_fun hl y⟩⟩
      calc x₁ = relCohomologyMap e_bwd hA_bwd d (relCohomologyMap e_fwd hA_fwd d x₁) :=
            (LinearMap.congr_fun hr x₁).symm
        _ = relCohomologyMap e_bwd hA_bwd d (relCohomologyMap e_fwd hA_fwd d x₂) :=
            congrArg (relCohomologyMap e_bwd hA_bwd d) hx
        _ = x₂ := LinearMap.congr_fun hr x₂
    have h3 := relCohomology_collar_bijective d c hc_lt d
    have hcomp_eq : relCohomologyMap (A := bdrySimplex d) (B := A_horn) f0 hf0_bdry d =
        (relCohomologyMap (A := bdrySimplex d) (B := simplexCollar d c)
          (ContinuousMap.id (StdSimplex d)) hbdry_collar d).comp
          ((relCohomologyMap (A := simplexCollar d c) (B := A_sub) e_fwd hA_fwd d).comp
            (relCohomologyMap (A := A_sub) (B := A_horn)
              (subtypeIncl (U_hornᶜ : Set X)) (fun _ hx => hx) d)) := by
      rw [← relCohomologyMap_comp, ← relCohomologyMap_comp]
      congr 1
    rw [hcomp_eq]
    exact h3.comp (h2.comp h1)
  -- 4. Commutativity: relEvalSimplex (d+1) ∘ connectingMap ∘ relToAbsMap = relEvalSimplex d ∘ relCohomologyMap f0
  have hcomm : ∀ x : RelSingCohomology X A_horn d,
      relEvalSimplex (d + 1) (connectingMap (StdSimplex (d + 1)) (bdrySimplex (d + 1)) d
        (relToAbsMap X A_horn d x)) =
      relEvalSimplex d (relCohomologyMap f0 hf0_bdry d x) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ φ =>
      have hmk : relToAbsMap X A_horn (n + 1) (Submodule.Quotient.mk φ) =
          toCohomologyClass (n + 1) ⟨φ.1.1, congrArg Subtype.val φ.2⟩ := rfl
      rw [hmk]
      let β := extendCochain (StdSimplex (d + 1)) (bdrySimplex (d + 1)) d φ.1.1
      have hβ : cochainPullback (subtypeIncl (bdrySimplex (d + 1))) d β = φ.1.1 :=
        pullback_extendCochain _ _ _ _
      have hrelβ : coboundary (StdSimplex (d + 1)) d β ∈
          RelSingCochain (StdSimplex (d + 1)) (bdrySimplex (d + 1)) (d + 1) := by
        rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ]
        exact congrArg Subtype.val φ.2
      have hcocycβ : relCoboundary (StdSimplex (d + 1)) (bdrySimplex (d + 1)) (d + 1)
          ⟨coboundary (StdSimplex (d + 1)) d β, hrelβ⟩ = 0 := by
        apply Subtype.ext
        change ((coboundary (StdSimplex (d + 1)) (d + 1)).comp (coboundary (StdSimplex (d + 1)) d)) β = 0
        rw [coboundary_comp_coboundary]; rfl
      rw [connectingMap_toCohomologyClass_eq_of_lift _ _ _ _ β hβ hrelβ hcocycβ,
        relEvalSimplex_succ_mk, relCohomologyMap_succ_mk, relEvalSimplex_succ_mk]
      change ∑ i : Fin (d + 2), β ((ContinuousMap.id (StdSimplex (d + 1))).comp (faceMap i)) =
        φ.1.1 (f0.comp (ContinuousMap.id (StdSimplex d)))
      rw [Fin.sum_univ_succ]
      have hrest : ∑ j : Fin (d + 1), β ((ContinuousMap.id (StdSimplex (d + 1))).comp (faceMap j.succ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hr : Set.range ((ContinuousMap.id (StdSimplex (d + 1))).comp (faceMap j.succ)) ⊆ bdrySimplex (d + 1) :=
          range_faceMap_subset_bdry j.succ
        change (if h : _ then φ.1.1 (liftSimplex _ _ h) else 0) = 0
        rw [dif_pos hr]
        refine φ.1.2 _ ?_
        rintro _ ⟨u, rfl⟩
        change minPosCoord (faceMap j.succ u) ≤ c
        calc minPosCoord (faceMap j.succ u) ≤ (faceMap j.succ u).1 j.succ := minPosCoord_le _ j
          _ = 0 := faceMap_apply_self j.succ u
          _ ≤ c := zero_le c
      rw [hrest, add_zero]
      have hr0 : Set.range ((ContinuousMap.id (StdSimplex (d + 1))).comp (faceMap (0 : Fin (d + 2)))) ⊆
          bdrySimplex (d + 1) := range_faceMap_subset_bdry 0
      change (if h : _ then φ.1.1 (liftSimplex _ _ h) else 0) = _
      rw [dif_pos hr0]
      congr 1
  -- 5. Conclude relEvalSimplex (n + 2) is nonzero, hence bijective
  refine bijective_of_finrank_one_of_ne_zero (relEvalSimplex (n + 2))
    ((relCohomology_simplex (n + 2) (n + 2)).1 rfl) (Module.finrank_self (ZMod 2)) ?_
  intro h0
  obtain ⟨y, hy⟩ := ih.2 1
  obtain ⟨x, hx⟩ := hf0_bij.2 y
  have h1 := hcomm x
  rw [hx, hy, h0, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- `relEvalSimplex d : H^d(Δ^d, ∂Δ^d; ℤ₂) → ℤ₂` is bijective for all `d : ℕ`. -/
theorem relEvalSimplex_bijective : ∀ d : ℕ, Function.Bijective (relEvalSimplex d)
  | 0 => relEvalSimplex_zero_bijective
  | 1 => relEvalSimplex_one_bijective
  | n + 2 => relEvalSimplex_step n (relEvalSimplex_bijective (n + 1))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
