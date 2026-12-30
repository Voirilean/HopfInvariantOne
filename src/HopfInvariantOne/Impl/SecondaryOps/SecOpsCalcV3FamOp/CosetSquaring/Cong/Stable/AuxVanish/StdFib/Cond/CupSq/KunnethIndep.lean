import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers

/-!
# General Mod-2 Künneth Linear Independence and Symmetric Off-Diagonal Diagonal Vanishing

Generalizes the Eilenberg–Zilber shuffle pairing argument from `KunnethAsym` to arbitrary
finite sums of cross products `∑ a ∈ S, c a • crossTerm N u a` with `1 ≤ a < N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethIndep

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Shuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers

/-- Cross product `u a × u (N - a)` cast into degree `N` (and `0` when `a > N`). -/
noncomputable def crossTerm {X : Type} [TopologicalSpace X] (N : ℕ)
    (u : ∀ k : ℕ, SingCohomology X k) (a : ℕ) : SingCohomology (X × X) N :=
  if ha : a ≤ N then
    cohomologyCast (by omega : a + (N - a) = N) (crossProd a (N - a) (u a) (u (N - a)))
  else 0

private def canonShuffle (p q : ℕ) : Fin (p + q) → Bool :=
  fun j => decide (p ≤ j.1)

private lemma canonShuffle_isShuffle2 (p q : ℕ) : IsShuffle2 p q (canonShuffle p q) := by
  constructor
  · have hset : Finset.univ.filter (fun k : Fin (p + q) => canonShuffle p q k = false) =
        Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) := by ext k; simp [canonShuffle]
    rw [hset]
    trans (Finset.univ : Finset (Fin p)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin p)) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
    · simp
  · have hset : Finset.univ.filter (fun k : Fin (p + q) => canonShuffle p q k = true) =
        Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1) := by ext k; simp [canonShuffle]
    rw [hset]
    trans (Finset.univ : Finset (Fin q)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1 - p, by
          have h := (Finset.mem_filter.mp hk).2; omega⟩ : Fin q)) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
        dsimp only at h; have hv := Fin.mk.inj h; exact Fin.ext (by omega)
      · intro j _; refine ⟨⟨p + j.1, by omega⟩, by simp, Fin.ext (by simp)⟩
    · simp

private lemma front_comp_shuffleProj1_canon (p q : ℕ) :
    frontSimplexHom p q ≫ shuffleProj1 p q (canonShuffle p q) (canonShuffle_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk p) := by
  ext m; have hm : m.1 ≤ p := Nat.lt_succ_iff.mp m.2
  change shuffle2Idx (canonShuffle p q) false ⟨m.1, by omega⟩ = m.1; unfold shuffle2Idx
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1 ∧ canonShuffle p q k = false) =
      Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonShuffle,
      decide_eq_false_iff_not, not_le, and_iff_left_iff_imp]; intro hlt; omega
  rw [hset]
  have hbij : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1)).card =
      (Finset.univ : Finset (Fin m.1)).card := by
    refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m.1)) ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma back_comp_shuffleProj2_canon (p q : ℕ) :
    backSimplexHom p q ≫ shuffleProj2 p q (canonShuffle p q) (canonShuffle_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk q) := by
  ext m; have hm : m.1 ≤ q := Nat.lt_succ_iff.mp m.2
  change shuffle2Idx (canonShuffle p q) true ⟨p + m.1, by omega⟩ = m.1; unfold shuffle2Idx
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
      have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
      dsimp only at h; have hv := Fin.mk.inj h; exact Fin.ext (by omega)
    · intro j _; refine ⟨⟨p + j.1, by omega⟩, by simp [j.2], Fin.ext (by simp)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma front_comp_shuffleProj1_not_inj_of_ne (p q : ℕ)
    (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) (hne : π ≠ canonShuffle p q) :
    ¬ Function.Injective (frontSimplexHom p q ≫ shuffleProj1 p q π hπ).toOrderHom := by
  have hex : ∃ j : Fin p, π ⟨j.1, by omega⟩ = true := by
    by_contra hnone; push_neg at hnone
    have hlow : ∀ j : Fin (p + q), j.1 < p → π j = false := by
      intro j hj; cases hc : π j
      · rfl
      · exact absurd hc (hnone ⟨j.1, hj⟩)
    have hsub : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) ⊆
        Finset.univ.filter (fun k : Fin (p + q) => π k = false) := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hlow k hk
    have hcard_low : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < p)).card = p :=
      (congrArg Finset.card (by ext k; simp [canonShuffle])).trans (canonShuffle_isShuffle2 p q).1
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hπ.1, hcard_low])
    apply hne; funext k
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
    exact (shuffle2Idx_succ_ne π false ⟨j.1, by omega⟩ (by rw [hj]; decide)).symm
  exact (Fin.castSucc_lt_succ j).ne (hinj heq)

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

private lemma evalCochain_cup_ezShuffle_ne {X : Type} [TopologicalSpace X]
    {a b a₀ b₀ : ℕ} (hab : a + b = a₀ + b₀) (hne : a ≠ a₀)
    (φ : SingCochain X a) (ψ : SingCochain X b) (hφ : IsNormalized φ) (hψ : IsNormalized ψ)
    (α : SingChain X a₀) (β : SingChain X b₀) :
    evalCochain (cochainCast hab (cupCochain a b (cochainPullback ContinuousMap.fst a φ)
      (cochainPullback ContinuousMap.snd b ψ))) (ezShuffle a₀ b₀ α β) = 0 := by
  induction α using Finsupp.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp [Finsupp.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, map_smul]
    suffices h : evalCochain (cochainCast hab (cupCochain a b
        (cochainPullback ContinuousMap.fst a φ) (cochainPullback ContinuousMap.snd b ψ)))
        (ezShuffle a₀ b₀ (Finsupp.single σ 1) β) = 0 by rw [h, smul_zero]
    induction β using Finsupp.induction_linear with
    | h0 => simp
    | hadd b₁ b₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle τ s =>
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by simp [Finsupp.smul_single]
      rw [hs, map_smul, map_smul]
      suffices h1 : evalCochain (cochainCast hab (cupCochain a b
          (cochainPullback ContinuousMap.fst a φ) (cochainPullback ContinuousMap.snd b ψ)))
          (ezShuffle a₀ b₀ (Finsupp.single σ 1) (Finsupp.single τ 1)) = 0 by rw [h1, smul_zero]
      simp only [ezShuffle_single, map_sum, evalCochain_single]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [cochainCast_apply]
      by_cases hgt : a₀ < a
      · change φ ((((σ.comp (SimplexCategory.toTop.map (shuffleProj1 a₀ b₀ π.1 π.2))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hab))))).comp
          (SimplexCategory.toTop.map (frontSimplexHom a b))) * _ = 0
        let g : SimplexCategory.mk a ⟶ SimplexCategory.mk a₀ :=
          frontSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk hab) ≫
            shuffleProj1 a₀ b₀ π.1 π.2
        have hcomp : (((σ.comp (SimplexCategory.toTop.map (shuffleProj1 a₀ b₀ π.1 π.2))).comp
            (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hab))))).comp
            (SimplexCategory.toTop.map (frontSimplexHom a b)) =
            σ.comp (SimplexCategory.toTop.map g) := by
          ext t; change σ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _)
            ((SimplexCategory.toTop.map _) t))) = _
          simp only [g, SimplexCategory.toTop.map_comp]; rfl
        have hnotinj : ¬ Function.Injective g.toOrderHom := by
          intro hinj; have hcard := Fintype.card_le_of_injective g.toOrderHom hinj
          simp at hcard; omega
        rw [hcomp, hφ σ g hnotinj, zero_mul]
      · have hgtb : b₀ < b := by omega
        change _ * ψ ((((τ.comp (SimplexCategory.toTop.map (shuffleProj2 a₀ b₀ π.1 π.2))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hab))))).comp
          (SimplexCategory.toTop.map (backSimplexHom a b))) = 0
        let g : SimplexCategory.mk b ⟶ SimplexCategory.mk b₀ :=
          backSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk hab) ≫
            shuffleProj2 a₀ b₀ π.1 π.2
        have hcomp : (((τ.comp (SimplexCategory.toTop.map (shuffleProj2 a₀ b₀ π.1 π.2))).comp
            (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hab))))).comp
            (SimplexCategory.toTop.map (backSimplexHom a b)) =
            τ.comp (SimplexCategory.toTop.map g) := by
          ext t; change τ ((SimplexCategory.toTop.map _) ((SimplexCategory.toTop.map _)
            ((SimplexCategory.toTop.map _) t))) = _
          simp only [g, SimplexCategory.toTop.map_comp]; rfl
        have hnotinj : ¬ Function.Injective g.toOrderHom := by
          intro hinj; have hcard := Fintype.card_le_of_injective g.toOrderHom hinj
          simp at hcard; omega
        rw [hcomp, hψ τ g hnotinj, mul_zero]

private lemma cochainCast_mem_ker {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m)) :
    cochainCast h z.1 ∈ LinearMap.ker (coboundary X n) := by
  subst h; exact z.2

private lemma cohomologyCast_toCohomologyClass {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m z) =
      toCohomologyClass n ⟨cochainCast h z.1, cochainCast_mem_ker h z⟩ := by
  subst h; rfl

private lemma crossProd_cast_congr {X : Type} [TopologicalSpace X]
    {a₁ a₂ b₁ b₂ K : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h1 : a₁ + b₁ = K) (h2 : a₂ + b₂ = K) (u : ∀ k : ℕ, SingCohomology X k) :
    cohomologyCast h1 (crossProd a₁ b₁ (u a₁) (u b₁)) =
      cohomologyCast h2 (crossProd a₂ b₂ (u a₂) (u b₂)) := by
  subst ha; subst hb; rfl

private lemma mkTerm_val_eq {X : Type} [TopologicalSpace X]
    (Z : ∀ k : ℕ, LinearMap.ker (coboundary X (k + 1)))
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h : (a₁ + 1) + (b₁ + 1) = (a₂ + 1) + (b₂ + 1)) :
    cochainCast h
      (cupCochain (a₁ + 1) (b₁ + 1)
        (cochainPullback ContinuousMap.fst (a₁ + 1) (Z a₁).1)
        (cochainPullback ContinuousMap.snd (b₁ + 1) (Z b₁).1)) =
    cupCochain (a₂ + 1) (b₂ + 1)
      (cochainPullback ContinuousMap.fst (a₂ + 1) (Z a₂).1)
      (cochainPullback ContinuousMap.snd (b₂ + 1) (Z b₂).1) := by
  subst ha; subst hb; rfl

/-- Linear independence of cross products `crossTerm N u a` over `a ∈ S` (`1 ≤ a < N`)
whenever `u a ≠ 0` and `u (N - a) ≠ 0` for all `a ∈ S`. -/
theorem crossProd_sum_coeff_eq_zero {X : Type} [TopologicalSpace X]
    (N : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, 1 ≤ a ∧ a < N)
    (u : ∀ k : ℕ, SingCohomology X k) (hu : ∀ a ∈ S, u a ≠ 0 ∧ u (N - a) ≠ 0)
    (c : ℕ → ZMod 2)
    (hsum : ∑ a ∈ S, c a • crossTerm N u a = 0) :
    ∀ a₀ ∈ S, c a₀ = 0 := by
  classical
  have hnorm : ∀ k : ℕ, ∃ z : LinearMap.ker (coboundary X (k + 1)),
      toCohomologyClass (k + 1) z = u (k + 1) ∧ IsNormalized z.1 :=
    fun k => exists_normalized_cocycle (u (k + 1))
  let Z : ∀ k : ℕ, LinearMap.ker (coboundary X (k + 1)) := fun k => (hnorm k).choose
  have hZ_cls : ∀ k, toCohomologyClass (k + 1) (Z k) = u (k + 1) := fun k => (hnorm k).choose_spec.1
  have hZ_norm : ∀ k, IsNormalized (Z k).1 := fun k => (hnorm k).choose_spec.2
  intro a₀ ha₀
  have ha₀_rng := hS a₀ ha₀
  obtain ⟨a₀', ha₀'⟩ : ∃ a₀', a₀ = a₀' + 1 := ⟨a₀ - 1, by omega⟩
  obtain ⟨b₀', hb₀'⟩ : ∃ b₀', N - a₀ = b₀' + 1 := ⟨N - a₀ - 1, by omega⟩
  have hua₀ : u (a₀' + 1) ≠ 0 := by rw [← ha₀']; exact (hu a₀ ha₀).1
  have hub₀ : u (b₀' + 1) ≠ 0 := by rw [← hb₀']; exact (hu a₀ ha₀).2
  obtain ⟨α, hα_cyc, hα_eval⟩ := exists_cycle_eval_one (u (a₀' + 1)) hua₀ (Z a₀') (hZ_cls a₀')
  obtain ⟨β, hβ_cyc, hβ_eval⟩ := exists_cycle_eval_one (u (b₀' + 1)) hub₀ (Z b₀') (hZ_cls b₀')
  let K := (a₀' + 1) + (b₀' + 1)
  have hKN : K = N := by dsimp only [K]; omega
  let γ : SingChain (X × X) K := ezShuffle (a₀' + 1) (b₀' + 1) α β
  have hγ_cyc : boundary (X × X) ((a₀' + 1) + b₀') γ = 0 :=
    boundary_ezShuffle_eq_zero_of_cycles a₀' b₀' α β hα_cyc hβ_cyc
  let mkTerm : ∀ a : ℕ, 1 ≤ a → a < N → LinearMap.ker (coboundary (X × X) K) :=
    fun a ha1 ha2 =>
      let raw : LinearMap.ker (coboundary (X × X) (((a - 1) + 1) + ((N - a - 1) + 1))) :=
        ⟨cupCochain ((a - 1) + 1) ((N - a - 1) + 1)
          (cochainPullback ContinuousMap.fst ((a - 1) + 1) (Z (a - 1)).1)
          (cochainPullback ContinuousMap.snd ((N - a - 1) + 1) (Z (N - a - 1)).1), by
          change coboundary (X × X) (((a - 1) + 1) + ((N - a - 1) + 1)) _ = 0
          rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback,
            (Z (a - 1)).2, (Z (N - a - 1)).2, map_zero, map_zero, LinearMap.map_zero,
            LinearMap.zero_apply, LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩
      ⟨cochainCast (by dsimp only [K]; omega : ((a - 1) + 1) + ((N - a - 1) + 1) = K) raw.1,
        cochainCast_mem_ker (by dsimp only [K]; omega) raw⟩
  let zSum : LinearMap.ker (coboundary (X × X) K) :=
    ∑ a ∈ S.attach, c a.1 • mkTerm a.1 (hS a.1 a.2).1 (hS a.1 a.2).2
  have hcls : toCohomologyClass K zSum = toCohomologyClass K 0 := by
    have hcast_zero : cohomologyCast hKN.symm (0 : SingCohomology (X × X) N) = 0 := map_zero _
    rw [map_zero, ← hcast_zero, ← hsum, map_sum, ← Finset.sum_attach S]
    simp only [zSum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have ha1 : 1 ≤ a.1 := (hS a.1 a.2).1
    have ha2 : a.1 < N := (hS a.1 a.2).2
    have hterm_eq : cohomologyCast hKN.symm (crossTerm N u a.1) =
        cohomologyCast (by dsimp only [K]; omega : ((a.1 - 1) + 1) + ((N - a.1 - 1) + 1) = K)
          (crossProd ((a.1 - 1) + 1) ((N - a.1 - 1) + 1) (u ((a.1 - 1) + 1)) (u ((N - a.1 - 1) + 1))) := by
      simp only [crossTerm, dif_pos (le_of_lt ha2), cohomologyCast_trans]
      exact crossProd_cast_congr (by omega) (by omega) _ _ u
    rw [hterm_eq, ← hZ_cls (a.1 - 1), ← hZ_cls (N - a.1 - 1)]
    exact (cohomologyCast_toCohomologyClass _ _).symm
  have heval_zero : evalCochain zSum.1 γ = 0 := by
    have heq := evalCochain_eq_of_toCohomologyClass_eq zSum 0 hcls γ hγ_cyc
    simpa [evalCochain] using heq
  have heval_sum : evalCochain zSum.1 γ = c a₀ := by
    have hval : zSum.1 = ∑ a ∈ S.attach, c a.1 • (mkTerm a.1 (hS a.1 a.2).1 (hS a.1 a.2).2).1 := by
      simp [zSum]
    rw [hval]
    have hlin : ∀ (t : Finset { x // x ∈ S }) (f : { x // x ∈ S } → SingCochain (X × X) K),
        evalCochain (∑ a ∈ t, f a) γ = ∑ a ∈ t, evalCochain (f a) γ := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp [evalCochain]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        change evalCochain (f a + ∑ b ∈ s, f b) γ = evalCochain (f a) γ + evalCochain (∑ b ∈ s, f b) γ
        simp [evalCochain, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib,
          mul_add]
    have hsmul : ∀ (r : ZMod 2) (φ : SingCochain (X × X) K),
        evalCochain (r • φ) γ = r * evalCochain φ γ := by
      intro r φ
      simp only [evalCochain, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hlin, Finset.sum_eq_single ⟨a₀, ha₀⟩]
    · rw [hsmul]
      have hterm0 : (mkTerm a₀ (hS a₀ ha₀).1 (hS a₀ ha₀).2).1 =
          cupCochain (a₀' + 1) (b₀' + 1)
            (cochainPullback ContinuousMap.fst (a₀' + 1) (Z a₀').1)
            (cochainPullback ContinuousMap.snd (b₀' + 1) (Z b₀').1) :=
        mkTerm_val_eq Z (by omega) (by omega) _
      rw [hterm0, evalCochain_cup_ezShuffle (a₀' + 1) (b₀' + 1) (Z a₀').1 (Z b₀').1 (hZ_norm a₀') α β,
        hα_eval, hβ_eval, mul_one, mul_one]
    · intro a _ hne
      have hne' : (a.1 - 1) + 1 ≠ a₀' + 1 := by
        have := (hS a.1 a.2).1; intro h; apply hne; apply Subtype.ext; dsimp only; omega
      rw [hsmul, evalCochain_cup_ezShuffle_ne _ hne' (Z (a.1 - 1)).1 (Z (N - a.1 - 1)).1
        (hZ_norm (a.1 - 1)) (hZ_norm (N - a.1 - 1)) α β, mul_zero]
    · intro h; exact absurd (Finset.mem_attach S ⟨a₀, ha₀⟩) h
  rw [← heval_sum, heval_zero]

/-- If `W = ∑ a ∈ S, c a • crossTerm N u a` over a swap-invariant off-diagonal set `S`
satisfies `swapMap^* W = W`, then `diagMap^* W = 0` in `H^N(X; ℤ₂)`. -/
theorem diag_eq_zero_of_sym_offdiag {X : Type} [TopologicalSpace X]
    (N : ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ a < N ∧ a ≠ N - a ∧ N - a ∈ S)
    (u : ∀ k : ℕ, SingCohomology X k) (hu : ∀ a ∈ S, u a ≠ 0)
    (c : ℕ → ZMod 2)
    (W : SingCohomology (X × X) N)
    (hW : W = ∑ a ∈ S, c a • crossTerm N u a)
    (hsym : cohomologyMap (swapMap X) N W = W) :
    cohomologyMap (diagMap X) N W = 0 := by
  have hswapW : cohomologyMap (swapMap X) N W = ∑ a ∈ S, c (N - a) • crossTerm N u a := by
    rw [hW, map_sum]
    refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha; exact (hS a ha).2.2.2
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      have h1 := (hS a₁ ha₁).2.1; have h2 := (hS a₂ ha₂).2.1; omega
    · intro b hb
      refine ⟨N - b, (hS b hb).2.2.2, ?_⟩
      dsimp only; have h := (hS b hb).2.1; omega
    · intro a ha
      have hle1 : a ≤ N := le_of_lt (hS a ha).2.1
      have hle2 : N - a ≤ N := Nat.sub_le N a
      simp only [crossTerm, dif_pos hle1, dif_pos hle2, map_smul, cohomologyMap_cast,
        crossProd_swap, cohomologyCast_trans]
      have hsub : N - (N - a) = a := by omega
      have hsm : c a = c (N - (N - a)) := congrArg c hsub.symm
      rw [hsm]
      exact congrArg (c (N - (N - a)) • ·) (crossProd_cast_congr rfl hsub.symm _ _ u)
  have hdiff : ∑ a ∈ S, (c a - c (N - a)) • crossTerm N u a = 0 := by
    have h0 : W - cohomologyMap (swapMap X) N W = 0 := by rw [hsym, sub_self]
    rw [hswapW, hW, ← Finset.sum_sub_distrib] at h0
    convert h0 using 2 with a _
    rw [sub_smul]
  have hc_sym : ∀ a ∈ S, c a = c (N - a) := fun a ha =>
    sub_eq_zero.mp (crossProd_sum_coeff_eq_zero N S
      (fun x hx => ⟨(hS x hx).1, (hS x hx).2.1⟩)
      u (fun x hx => ⟨hu x hx, hu (N - x) (hS x hx).2.2.2⟩)
      (fun x => c x - c (N - x)) hdiff a ha)
  rw [hW, map_sum]
  let f : ℕ → SingCohomology X N := fun a =>
    if ha : a ≤ N then
      c a • cohomologyCast (by omega : a + (N - a) = N) (cupProduct a (N - a) (u a) (u (N - a)))
    else 0
  have hdiag_eq : (∑ a ∈ S, cohomologyMap (diagMap X) N (c a • crossTerm N u a)) = ∑ a ∈ S, f a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle : a ≤ N := le_of_lt (hS a ha).2.1
    simp only [crossTerm, f, dif_pos hle, map_smul, cohomologyMap_cast, crossProd_diag]
  rw [hdiag_eq]
  let S₁ := S.filter (fun a => a < N - a)
  let S₂ := S.filter (fun a => N - a < a)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
  have hunion : S₁ ∪ S₂ = S := by
    ext a; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      rcases lt_or_gt_of_ne (hS a ha).2.2.1 with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h⟩
  rw [← hunion, Finset.sum_union hdisj]
  have hS₂_eq : ∑ a ∈ S₂, f a = ∑ a ∈ S₁, f a := by
    refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S₁, S₂, Finset.mem_filter] at ha ⊢
      have hlt := (hS a ha.1).2.1
      exact ⟨(hS a ha.1).2.2.2, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [S₂, Finset.mem_filter] at ha₁ ha₂
      have h1 := (hS a₁ ha₁.1).2.1; have h2 := (hS a₂ ha₂.1).2.1; omega
    · intro b hb
      simp only [S₁, S₂, Finset.mem_filter] at hb ⊢
      have hlt := (hS b hb.1).2.1
      exact ⟨N - b, ⟨(hS b hb.1).2.2.2, by omega⟩, by omega⟩
    · intro a ha
      simp only [S₂, Finset.mem_filter] at ha
      have hle1 : a ≤ N := le_of_lt (hS a ha.1).2.1
      have hle2 : N - a ≤ N := Nat.sub_le N a
      simp only [f, dif_pos hle1, dif_pos hle2, hc_sym a ha.1]
      congr 1
      have hsub : N - (N - a) = a := by omega
      have hcomm := cupProduct_comm X a (N - a) (u a) (u (N - a))
      rw [hcomm, cohomologyCast_trans]
      have hterm : ∀ {b : ℕ} (hb : b = a) (h1 : (N - a) + a = N) (h2 : (N - a) + b = N),
          cohomologyCast h1 (cupProduct (N - a) a (u (N - a)) (u a)) =
            cohomologyCast h2 (cupProduct (N - a) b (u (N - a)) (u b)) := by
        intro b hb h1 h2; subst hb; rfl
      exact hterm hsub _ _
  rw [hS₂_eq]
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  rw [← one_smul (ZMod 2) (∑ a ∈ S₁, f a), ← add_smul, htwo, zero_smul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.KunnethIndep
