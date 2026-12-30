import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle

/-!
# Proof of `Step23PsiCrossProdAsym`

Proves that for any topological space `X` and nonzero classes `u ∈ H^{12}(X; ℤ₂)`,
`v ∈ H^8(X; ℤ₂)`, the external cross products `u × v` and `v × u` in `H^{20}(X × X; ℤ₂)`
are distinct, by pairing normalized cocycle representatives with the Eilenberg–Zilber
shuffle product of witnessing cycles.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle

/-- Canonical `(p, q)`-shuffle placing all `p` `false` steps before all `q` `true` steps. -/
private def canonShuffle (p q : ℕ) : Fin (p + q) → Bool :=
  fun j => decide (p ≤ j.1)

private lemma canonShuffle_isShuffle2 (p q : ℕ) : IsShuffle2 p q (canonShuffle p q) := by
  constructor
  · have hset : Finset.univ.filter (fun k : Fin (p + q) => canonShuffle p q k = false) =
        Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) := by
      ext k; simp [canonShuffle]
    rw [hset]
    trans (Finset.univ : Finset (Fin p)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin p)) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
      · intro j _
        exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
    · simp
  · have hset : Finset.univ.filter (fun k : Fin (p + q) => canonShuffle p q k = true) =
        Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1) := by
      ext k; simp [canonShuffle]
    rw [hset]
    trans (Finset.univ : Finset (Fin q)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1 - p, by
          have h := (Finset.mem_filter.mp hk).2; omega⟩ : Fin q)) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        dsimp only at h
        have hv := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨p + j.1, by omega⟩, by simp, Fin.ext (by simp)⟩
    · simp

private lemma front_comp_shuffleProj1_canon (p q : ℕ) :
    frontSimplexHom p q ≫ shuffleProj1 p q (canonShuffle p q) (canonShuffle_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk p) := by
  ext m
  have hm : m.1 ≤ p := Nat.lt_succ_iff.mp m.2
  change shuffle2Idx (canonShuffle p q) false ⟨m.1, by omega⟩ = m.1
  unfold shuffle2Idx
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1 ∧ canonShuffle p q k = false) =
      Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonShuffle, decide_eq_false_iff_not,
      not_le, and_iff_left_iff_imp]
    intro hlt; omega
  rw [hset]
  have hbij : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1)).card = (Finset.univ : Finset (Fin m.1)).card := by
    refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m.1)) ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma back_comp_shuffleProj2_canon (p q : ℕ) :
    backSimplexHom p q ≫ shuffleProj2 p q (canonShuffle p q) (canonShuffle_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk q) := by
  ext m
  have hm : m.1 ≤ q := Nat.lt_succ_iff.mp m.2
  change shuffle2Idx (canonShuffle p q) true ⟨p + m.1, by omega⟩ = m.1
  unfold shuffle2Idx
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p + m.1 ∧ canonShuffle p q k = true) =
      Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1 ∧ k.1 < p + m.1) := by
    ext k; simp [canonShuffle]; tauto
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
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j _; refine ⟨⟨p + j.1, by omega⟩, by simp [j.2], Fin.ext (by simp)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma front_comp_shuffleProj1_not_inj_of_ne (p q : ℕ)
    (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) (hne : π ≠ canonShuffle p q) :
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
      (congrArg Finset.card (by ext k; simp [canonShuffle])).trans (canonShuffle_isShuffle2 p q).1
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hπ.1, hcard_low])
    apply hne
    funext k
    by_cases hlt : k.1 < p
    · rw [hlow k hlt]; simp [canonShuffle, show ¬ p ≤ k.1 by omega]
    · have hnotmem : k ∉ Finset.univ.filter (fun j : Fin (p + q) => π j = false) := by
        rw [← heq_set]; simp [hlt]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
      cases hc : π k
      · exact absurd hc hnotmem
      · simp [canonShuffle, Nat.le_of_not_lt hlt]
  obtain ⟨j, hj⟩ := hex
  intro hinj
  have heq : (frontSimplexHom p q ≫ shuffleProj1 p q π hπ).toOrderHom j.castSucc =
      (frontSimplexHom p q ≫ shuffleProj1 p q π hπ).toOrderHom j.succ := by
    apply Fin.ext
    change shuffle2Idx π false ⟨j.1, by omega⟩ = shuffle2Idx π false ⟨j.1 + 1, by omega⟩
    have hstep := shuffle2Idx_succ_ne π false ⟨j.1, by omega⟩ (by rw [hj]; decide)
    exact hstep.symm
  have := hinj heq
  exact (Fin.castSucc_lt_succ j).ne this

/-- Pairing normalized cross-product cocycle with `ezShuffle` recovers the product of pairings. -/
private lemma evalCochain_cup_ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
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
        ⟨canonShuffle p q, canonShuffle_isShuffle2 p q⟩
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
        rw [hcomp, hcomp, front_comp_shuffleProj1_canon, back_comp_shuffleProj2_canon]
        have hid : ∀ {Z : Type} [TopologicalSpace Z] {a : ℕ} (ξ : SingSimplex Z a),
            ξ.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk a))) = ξ := by
          intro Z _ a ξ; ext t
          change ξ ((SimplexCategory.toTop.map (𝟙 _)) t) = ξ t
          rw [SimplexCategory.toTop.map_id]; rfl
        rw [hid, hid]
      · intro π _ hne
        have hne' : π.1 ≠ canonShuffle p q := fun h => hne (Subtype.ext h)
        change φ ((σ.comp (SimplexCategory.toTop.map (shuffleProj1 p q π.1 π.2))).comp
          (SimplexCategory.toTop.map (frontSimplexHom p q))) * _ = 0
        have hcomp : (σ.comp (SimplexCategory.toTop.map (shuffleProj1 p q π.1 π.2))).comp
            (SimplexCategory.toTop.map (frontSimplexHom p q)) =
            σ.comp (SimplexCategory.toTop.map (frontSimplexHom p q ≫ shuffleProj1 p q π.1 π.2)) := by
          ext t; change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _) t)) = _
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [hcomp, hφ σ _ (front_comp_shuffleProj1_not_inj_of_ne p q π.1 π.2 hne'), zero_mul]
      · intro h; exact absurd (Finset.mem_univ π₀) h

/-- Pairing the swapped cross-product cocycle `ψ × φ` with `ezShuffle 12 8 α β` vanishes by pigeonhole. -/
private lemma evalCochain_swapped_cup_ezShuffle {X : Type} [TopologicalSpace X]
    (φ : SingCochain X 12) (ψ : SingCochain X 8) (hφ : IsNormalized φ)
    (α : SingChain X 12) (β : SingChain X 8) :
    evalCochain (cochainCast (by omega : 8 + 12 = 12 + 8)
      (cupCochain 8 12 (cochainPullback ContinuousMap.fst 8 ψ)
        (cochainPullback ContinuousMap.snd 12 φ))) (ezShuffle 12 8 α β) = 0 := by
  induction α using Finsupp.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp [Finsupp.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, map_smul]
    suffices h : evalCochain (cochainCast (by omega : 8 + 12 = 12 + 8)
        (cupCochain 8 12 (cochainPullback ContinuousMap.fst 8 ψ)
          (cochainPullback ContinuousMap.snd 12 φ))) (ezShuffle 12 8 (Finsupp.single σ 1) β) = 0 by
      rw [h, smul_zero]
    induction β using Finsupp.induction_linear with
    | h0 => simp
    | hadd b₁ b₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle τ s =>
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by simp [Finsupp.smul_single]
      rw [hs, map_smul, map_smul]
      suffices h1 : evalCochain (cochainCast (by omega : 8 + 12 = 12 + 8)
          (cupCochain 8 12 (cochainPullback ContinuousMap.fst 8 ψ)
            (cochainPullback ContinuousMap.snd 12 φ)))
          (ezShuffle 12 8 (Finsupp.single σ 1) (Finsupp.single τ 1)) = 0 by
        rw [h1, smul_zero]
      simp only [ezShuffle_single, map_sum, evalCochain_single]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [cochainCast_apply]
      change _ * φ ((((τ.comp (SimplexCategory.toTop.map (shuffleProj2 12 8 π.1 π.2))).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : 8 + 12 = 12 + 8)))))).comp
        (SimplexCategory.toTop.map (backSimplexHom 8 12))) = 0
      let g : SimplexCategory.mk 12 ⟶ SimplexCategory.mk 8 :=
        backSimplexHom 8 12 ≫ eqToHom (congrArg SimplexCategory.mk (by omega : 8 + 12 = 12 + 8)) ≫
          shuffleProj2 12 8 π.1 π.2
      have hcomp : (((τ.comp (SimplexCategory.toTop.map (shuffleProj2 12 8 π.1 π.2))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : 8 + 12 = 12 + 8)))))).comp
          (SimplexCategory.toTop.map (backSimplexHom 8 12)) =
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

private lemma cupProduct_toCohomologyClass_succ {X : Type} [TopologicalSpace X]
    (p q : ℕ) (φ : LinearMap.ker (coboundary X (p + 1))) (ψ : LinearMap.ker (coboundary X (q + 1))) :
    cupProduct (p + 1) (q + 1) (toCohomologyClass (p + 1) φ) (toCohomologyClass (q + 1) ψ) =
      toCohomologyClass ((p + 1) + (q + 1))
        ⟨cupCochain (p + 1) (q + 1) φ.1 ψ.1, by
          change coboundary X ((p + 1) + (q + 1)) (cupCochain (p + 1) (q + 1) φ.1 ψ.1) = 0
          rw [coboundary_cupCochain, φ.2, ψ.2, LinearMap.map_zero, LinearMap.zero_apply,
            LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩ := by
  rfl

private lemma cochainCast_mem_ker {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m)) :
    cochainCast h z.1 ∈ LinearMap.ker (coboundary X n) := by
  subst h; exact z.2

private lemma cohomologyCast_toCohomologyClass {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m z) =
      toCohomologyClass n ⟨cochainCast h z.1, cochainCast_mem_ker h z⟩ := by
  subst h; rfl

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_ASYM`. -/
theorem step23PsiCrossProdAsym : Step23PsiCrossProdAsym := by
  intro X _ u v hu hv
  obtain ⟨z_u, hzu, hnorm_u⟩ := exists_normalized_cocycle u
  obtain ⟨z_v, hzv, _⟩ := exists_normalized_cocycle v
  obtain ⟨α, hα_cyc, hα_eval⟩ := exists_cycle_eval_one u hu z_u hzu
  obtain ⟨β, hβ_cyc, hβ_eval⟩ := exists_cycle_eval_one v hv z_v hzv
  let γ : SingChain (X × X) (12 + 8) := ezShuffle 12 8 α β
  have hγ_cyc : boundary (X × X) (12 + 7) γ = 0 :=
    boundary_ezShuffle_eq_zero_of_cycles 11 7 α β hα_cyc hβ_cyc
  let z_uv : LinearMap.ker (coboundary (X × X) (12 + 8)) :=
    ⟨cupCochain 12 8 (cochainPullback ContinuousMap.fst 12 z_u.1)
      (cochainPullback ContinuousMap.snd 8 z_v.1), by
      change coboundary (X × X) (12 + 8) _ = 0
      rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback, z_u.2, z_v.2,
        map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
        LinearMap.map_zero, add_zero]⟩
  let z_vu_raw : LinearMap.ker (coboundary (X × X) (8 + 12)) :=
    ⟨cupCochain 8 12 (cochainPullback ContinuousMap.fst 8 z_v.1)
      (cochainPullback ContinuousMap.snd 12 z_u.1), by
      change coboundary (X × X) (8 + 12) _ = 0
      rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback, z_v.2, z_u.2,
        map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
        LinearMap.map_zero, add_zero]⟩
  let z_vu : LinearMap.ker (coboundary (X × X) (12 + 8)) :=
    ⟨cochainCast (by omega : 8 + 12 = 12 + 8) z_vu_raw.1,
      cochainCast_mem_ker (by omega : 8 + 12 = 12 + 8) z_vu_raw⟩
  have hrep_uv : toCohomologyClass (12 + 8) z_uv = crossProd 12 8 u v := by
    rw [← hzu, ← hzv]
    rfl
  have hrep_vu : toCohomologyClass (12 + 8) z_vu =
      cohomologyCast (by omega : 8 + 12 = 12 + 8) (crossProd 8 12 v u) := by
    rw [← hzu, ← hzv]
    exact (cohomologyCast_toCohomologyClass (by omega : 8 + 12 = 12 + 8) z_vu_raw).symm
  intro heq
  have hcls : toCohomologyClass (12 + 8) z_uv = toCohomologyClass (12 + 8) z_vu := by
    rw [hrep_uv, hrep_vu, heq]
  have heval_eq := evalCochain_eq_of_toCohomologyClass_eq z_uv z_vu hcls γ hγ_cyc
  have heval_uv : evalCochain z_uv.1 γ = 1 := by
    rw [evalCochain_cup_ezShuffle 12 8 z_u.1 z_v.1 hnorm_u α β, hα_eval, hβ_eval, mul_one]
  have heval_vu : evalCochain z_vu.1 γ = 0 :=
    evalCochain_swapped_cup_ezShuffle z_u.1 z_v.1 hnorm_u α β
  rw [heval_uv, heval_vu] at heval_eq
  exact one_ne_zero heval_eq

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Basic
