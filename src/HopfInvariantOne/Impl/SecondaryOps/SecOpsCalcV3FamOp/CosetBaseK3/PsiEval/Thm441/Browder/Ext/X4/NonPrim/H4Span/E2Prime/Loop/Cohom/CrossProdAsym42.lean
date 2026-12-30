import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle

/-!
# Asymmetry of external cross products in degrees `(4, 2)`

Proves that for any topological space `X` and nonzero classes `u ∈ H^4(X; ℤ₂)`,
`v ∈ H^2(X; ℤ₂)`, the external cross products `u × v` and `v × u` in `H^6(X × X; ℤ₂)`
are distinct, following `Step23/PsiSq/KunnethAsym/Basic.lean`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Cohom

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle

private def canonShuffle42 (p q : ℕ) : Fin (p + q) → Bool :=
  fun j => decide (p ≤ j.1)

private lemma canonShuffle42_isShuffle2 (p q : ℕ) : IsShuffle2 p q (canonShuffle42 p q) := by
  constructor
  · have hset : Finset.univ.filter (fun k : Fin (p + q) => canonShuffle42 p q k = false) =
        Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) := by
      ext k; simp [canonShuffle42]
    rw [hset]
    trans (Finset.univ : Finset (Fin p)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin p)) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
    · simp
  · have hset : Finset.univ.filter (fun k : Fin (p + q) => canonShuffle42 p q k = true) =
        Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1) := by
      ext k; simp [canonShuffle42]
    rw [hset]
    trans (Finset.univ : Finset (Fin q)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1 - p, by
          have h := (Finset.mem_filter.mp hk).2; omega⟩ : Fin q)) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        dsimp only at h
        exact Fin.ext (by have := Fin.mk.inj h; omega)
      · intro j _; refine ⟨⟨p + j.1, by omega⟩, by simp, Fin.ext (by simp)⟩
    · simp

private lemma front_comp_shuffleProj1_canon42 (p q : ℕ) :
    frontSimplexHom p q ≫ shuffleProj1 p q (canonShuffle42 p q) (canonShuffle42_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk p) := by
  ext m
  have hm : m.1 ≤ p := Nat.lt_succ_iff.mp m.2
  change shuffle2Idx (canonShuffle42 p q) false ⟨m.1, by omega⟩ = m.1
  unfold shuffle2Idx
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1 ∧ canonShuffle42 p q k = false) =
      Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonShuffle42,
      decide_eq_false_iff_not, not_le, and_iff_left_iff_imp]
    intro hlt; omega
  rw [hset]
  have hbij : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1)).card =
      (Finset.univ : Finset (Fin m.1)).card := by
    refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m.1)) ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma back_comp_shuffleProj2_canon42 (p q : ℕ) :
    backSimplexHom p q ≫ shuffleProj2 p q (canonShuffle42 p q) (canonShuffle42_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk q) := by
  ext m
  have hm : m.1 ≤ q := Nat.lt_succ_iff.mp m.2
  change shuffle2Idx (canonShuffle42 p q) true ⟨p + m.1, by omega⟩ = m.1
  unfold shuffle2Idx
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p + m.1 ∧ canonShuffle42 p q k = true) =
      Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1 ∧ k.1 < p + m.1) := by
    ext k; simp [canonShuffle42]; tauto
  rw [hset]
  have hbij : (Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1 ∧ k.1 < p + m.1)).card =
      (Finset.univ : Finset (Fin m.1)).card := by
    refine Finset.card_bij (fun k hk => (⟨k.1 - p, by
        have h := (Finset.mem_filter.mp hk).2; omega⟩ : Fin m.1)) ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      dsimp only at h
      exact Fin.ext (by have := Fin.mk.inj h; omega)
    · intro j _; refine ⟨⟨p + j.1, by omega⟩, by simp [j.2], Fin.ext (by simp)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma front_comp_shuffleProj1_not_inj_of_ne42 (p q : ℕ)
    (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) (hne : π ≠ canonShuffle42 p q) :
    ¬ Function.Injective (frontSimplexHom p q ≫ shuffleProj1 p q π hπ).toOrderHom := by
  have hex : ∃ j : Fin p, π ⟨j.1, by omega⟩ = true := by
    by_contra hnone
    push_neg at hnone
    have hlow : ∀ j : Fin (p + q), j.1 < p → π j = false := by
      intro j hj
      cases hc : π j
      · rfl
      · exact absurd hc (hnone ⟨j.1, hj⟩)
    have hsub : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) ⊆
        Finset.univ.filter (fun k : Fin (p + q) => π k = false) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hlow k hk
    have hcard_low : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < p)).card = p :=
      (congrArg Finset.card (by ext k; simp [canonShuffle42])).trans (canonShuffle42_isShuffle2 p q).1
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hπ.1, hcard_low])
    apply hne
    funext k
    by_cases hlt : k.1 < p
    · rw [hlow k hlt]; simp [canonShuffle42, show ¬ p ≤ k.1 by omega]
    · have hnotmem : k ∉ Finset.univ.filter (fun j : Fin (p + q) => π j = false) := by
        rw [← heq_set]; simp [hlt]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
      cases hc : π k
      · exact absurd hc hnotmem
      · simp [canonShuffle42, Nat.le_of_not_lt hlt]
  obtain ⟨j, hj⟩ := hex
  intro hinj
  have heq : (frontSimplexHom p q ≫ shuffleProj1 p q π hπ).toOrderHom j.castSucc =
      (frontSimplexHom p q ≫ shuffleProj1 p q π hπ).toOrderHom j.succ := by
    apply Fin.ext
    change shuffle2Idx π false ⟨j.1, by omega⟩ = shuffle2Idx π false ⟨j.1 + 1, by omega⟩
    exact (shuffle2Idx_succ_ne π false ⟨j.1, by omega⟩ (by rw [hj]; decide)).symm
  exact (Fin.castSucc_lt_succ j).ne (hinj heq)

private lemma evalCochain_cup_ezShuffle42 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (φ : SingCochain X p) (ψ : SingCochain Y q) (hφ : IsNormalized φ)
    (α : SingChain X p) (β : SingChain Y q) :
    evalCochain (cupCochain p q (cochainPullback ContinuousMap.fst p φ)
      (cochainPullback ContinuousMap.snd q ψ)) (ezShuffle p q α β) =
    evalCochain φ α * evalCochain ψ β := by
  induction α using Finsupp.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | hsingle σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp [Finsupp.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    congr 1
    induction β using Finsupp.induction_linear with
    | h0 => simp
    | hadd b₁ b₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | hsingle τ s =>
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by simp [Finsupp.smul_single]
      rw [hs, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hcomm : s * (evalCochain φ (Finsupp.single σ 1) * evalCochain ψ (Finsupp.single τ 1)) =
          evalCochain φ (Finsupp.single σ 1) * (s * evalCochain ψ (Finsupp.single τ 1)) := by ring
      rw [← hcomm]; congr 1
      simp only [ezShuffle_single, map_sum, evalCochain_single]
      let π₀ : { π : Fin (p + q) → Bool // IsShuffle2 p q π } :=
        ⟨canonShuffle42 p q, canonShuffle42_isShuffle2 p q⟩
      rw [Finset.sum_eq_single π₀]
      · change φ ((σ.comp (SimplexCategory.toTop.map (shuffleProj1 p q π₀.1 π₀.2))).comp
          (SimplexCategory.toTop.map (frontSimplexHom p q))) *
          ψ ((τ.comp (SimplexCategory.toTop.map (shuffleProj2 p q π₀.1 π₀.2))).comp
          (SimplexCategory.toTop.map (backSimplexHom p q))) = φ σ * ψ τ
        have hcomp : ∀ {Z : Type} [TopologicalSpace Z] {a b c : ℕ}
            (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
            (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (ξ : SingSimplex Z c),
            (ξ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
              ξ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
          intro Z _ a b c f g ξ; ext t
          change ξ ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t)) = _
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [hcomp, hcomp, front_comp_shuffleProj1_canon42, back_comp_shuffleProj2_canon42]
        have hid : ∀ {Z : Type} [TopologicalSpace Z] {a : ℕ} (ξ : SingSimplex Z a),
            ξ.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk a))) = ξ := by
          intro Z _ a ξ; ext t
          change ξ ((SimplexCategory.toTop.map (𝟙 _)) t) = ξ t
          rw [SimplexCategory.toTop.map_id]; rfl
        rw [hid, hid]
      · intro π _ hne
        have hne' : π.1 ≠ canonShuffle42 p q := fun h => hne (Subtype.ext h)
        change φ ((σ.comp (SimplexCategory.toTop.map (shuffleProj1 p q π.1 π.2))).comp
          (SimplexCategory.toTop.map (frontSimplexHom p q))) * _ = 0
        have hcomp : (σ.comp (SimplexCategory.toTop.map (shuffleProj1 p q π.1 π.2))).comp
            (SimplexCategory.toTop.map (frontSimplexHom p q)) =
            σ.comp (SimplexCategory.toTop.map (frontSimplexHom p q ≫ shuffleProj1 p q π.1 π.2)) := by
          ext t; change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [hcomp, hφ σ _ (front_comp_shuffleProj1_not_inj_of_ne42 p q π.1 π.2 hne'), zero_mul]
      · intro h; exact absurd (Finset.mem_univ π₀) h

private lemma evalCochain_swapped_cup_ezShuffle42 {X : Type} [TopologicalSpace X]
    (φ : SingCochain X 4) (ψ : SingCochain X 2) (hφ : IsNormalized φ)
    (α : SingChain X 4) (β : SingChain X 2) :
    evalCochain (cochainCast (by omega : 2 + 4 = 4 + 2)
      (cupCochain 2 4 (cochainPullback ContinuousMap.fst 2 ψ)
        (cochainPullback ContinuousMap.snd 4 φ))) (ezShuffle 4 2 α β) = 0 := by
  induction α using Finsupp.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp [Finsupp.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, map_smul]
    suffices h : evalCochain (cochainCast (by omega : 2 + 4 = 4 + 2)
        (cupCochain 2 4 (cochainPullback ContinuousMap.fst 2 ψ)
          (cochainPullback ContinuousMap.snd 4 φ))) (ezShuffle 4 2 (Finsupp.single σ 1) β) = 0 by
      rw [h, smul_zero]
    induction β using Finsupp.induction_linear with
    | h0 => simp
    | hadd b₁ b₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle τ s =>
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by simp [Finsupp.smul_single]
      rw [hs, map_smul, map_smul]
      suffices h1 : evalCochain (cochainCast (by omega : 2 + 4 = 4 + 2)
          (cupCochain 2 4 (cochainPullback ContinuousMap.fst 2 ψ)
            (cochainPullback ContinuousMap.snd 4 φ)))
          (ezShuffle 4 2 (Finsupp.single σ 1) (Finsupp.single τ 1)) = 0 by
        rw [h1, smul_zero]
      simp only [ezShuffle_single, map_sum, evalCochain_single]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [cochainCast_apply]
      change _ * φ ((((τ.comp (SimplexCategory.toTop.map (shuffleProj2 4 2 π.1 π.2))).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : 2 + 4 = 4 + 2)))))).comp
        (SimplexCategory.toTop.map (backSimplexHom 2 4))) = 0
      let g : SimplexCategory.mk 4 ⟶ SimplexCategory.mk 2 :=
        backSimplexHom 2 4 ≫ eqToHom (congrArg SimplexCategory.mk (by omega : 2 + 4 = 4 + 2)) ≫
          shuffleProj2 4 2 π.1 π.2
      have hcomp : (((τ.comp (SimplexCategory.toTop.map (shuffleProj2 4 2 π.1 π.2))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : 2 + 4 = 4 + 2)))))).comp
          (SimplexCategory.toTop.map (backSimplexHom 2 4)) =
          τ.comp (SimplexCategory.toTop.map g) := by
        ext t
        change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _)
          ((SimplexCategory.toTop.map _) t))) = _
        simp only [g, SimplexCategory.toTop.map_comp]; rfl
      have hnotinj : ¬ Function.Injective g.toOrderHom := by
        intro hinj
        have hcard := Fintype.card_le_of_injective g.toOrderHom hinj
        simp at hcard
      rw [hcomp, hφ τ g hnotinj, mul_zero]

private lemma cochainCast_mem_ker42 {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m)) :
    cochainCast h z.1 ∈ LinearMap.ker (coboundary X n) := by
  subst h; exact z.2

private lemma cohomologyCast_toCohomologyClass42 {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m z) =
      toCohomologyClass n ⟨cochainCast h z.1, cochainCast_mem_ker42 h z⟩ := by
  subst h; rfl

/-- For any topological space `X` and nonzero classes `u ∈ H^4(X; ℤ₂)`, `v ∈ H^2(X; ℤ₂)`,
`u × v ≠ v × u` in `H^6(X × X; ℤ₂)`. -/
theorem crossProd_asym_4_2 {X : Type} [TopologicalSpace X]
    (u : SingCohomology X 4) (v : SingCohomology X 2) (hu : u ≠ 0) (hv : v ≠ 0) :
    crossProd 4 2 u v ≠ cohomologyCast (by omega : 2 + 4 = 4 + 2) (crossProd 2 4 v u) := by
  obtain ⟨z_u, hzu, hnorm_u⟩ := exists_normalized_cocycle u
  obtain ⟨z_v, hzv, _⟩ := exists_normalized_cocycle v
  obtain ⟨α, hα_cyc, hα_eval⟩ := exists_cycle_eval_one u hu z_u hzu
  obtain ⟨β, hβ_cyc, hβ_eval⟩ := exists_cycle_eval_one v hv z_v hzv
  let γ : SingChain (X × X) (4 + 2) := ezShuffle 4 2 α β
  have hγ_cyc : boundary (X × X) (4 + 1) γ = 0 :=
    boundary_ezShuffle_eq_zero_of_cycles 3 1 α β hα_cyc hβ_cyc
  let z_uv : LinearMap.ker (coboundary (X × X) (4 + 2)) :=
    ⟨cupCochain 4 2 (cochainPullback ContinuousMap.fst 4 z_u.1)
      (cochainPullback ContinuousMap.snd 2 z_v.1), by
      change coboundary (X × X) (4 + 2) _ = 0
      rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback, z_u.2, z_v.2,
        map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
        LinearMap.map_zero, add_zero]⟩
  let z_vu_raw : LinearMap.ker (coboundary (X × X) (2 + 4)) :=
    ⟨cupCochain 2 4 (cochainPullback ContinuousMap.fst 2 z_v.1)
      (cochainPullback ContinuousMap.snd 4 z_u.1), by
      change coboundary (X × X) (2 + 4) _ = 0
      rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback, z_v.2, z_u.2,
        map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
        LinearMap.map_zero, add_zero]⟩
  let z_vu : LinearMap.ker (coboundary (X × X) (4 + 2)) :=
    ⟨cochainCast (by omega : 2 + 4 = 4 + 2) z_vu_raw.1,
      cochainCast_mem_ker42 (by omega : 2 + 4 = 4 + 2) z_vu_raw⟩
  have hrep_uv : toCohomologyClass (4 + 2) z_uv = crossProd 4 2 u v := by
    rw [← hzu, ← hzv]; rfl
  have hrep_vu : toCohomologyClass (4 + 2) z_vu =
      cohomologyCast (by omega : 2 + 4 = 4 + 2) (crossProd 2 4 v u) := by
    rw [← hzu, ← hzv]
    exact (cohomologyCast_toCohomologyClass42 (by omega : 2 + 4 = 4 + 2) z_vu_raw).symm
  intro heq
  have hcls : toCohomologyClass (4 + 2) z_uv = toCohomologyClass (4 + 2) z_vu := by
    rw [hrep_uv, hrep_vu, heq]
  have heval_eq := evalCochain_eq_of_toCohomologyClass_eq z_uv z_vu hcls γ hγ_cyc
  have heval_uv : evalCochain z_uv.1 γ = 1 := by
    rw [evalCochain_cup_ezShuffle42 4 2 z_u.1 z_v.1 hnorm_u α β, hα_eval, hβ_eval, mul_one]
  have heval_vu : evalCochain z_vu.1 γ = 0 :=
    evalCochain_swapped_cup_ezShuffle42 z_u.1 z_v.1 hnorm_u α β
  rw [heval_uv, heval_vu] at heval_eq
  exact one_ne_zero heval_eq

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Cohom
