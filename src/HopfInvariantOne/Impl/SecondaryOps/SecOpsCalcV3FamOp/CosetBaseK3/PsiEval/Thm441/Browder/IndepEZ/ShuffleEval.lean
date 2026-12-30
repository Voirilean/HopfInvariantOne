import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
import HopfInvariantOne.Impl.SteenrodSquares.Adem.ShuffleMaps

/-!
# Eilenberg–Zilber shuffle product and evaluation on normalized cup products

Defines the mod 2 Eilenberg–Zilber shuffle map
`ezShuffle p q : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q)`
and proves its exact evaluation against the Alexander–Whitney cup product of normalized
cocycles: it vanishes for mismatched degrees `p' ≠ p` and equals `⟨φ, c⟩ * ⟨ψ, d⟩` when
`p' = p, q' = q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality

/-- A singular `n`-cochain `φ` is normalized if it vanishes on every degenerate simplex
`σ ∘ α` with `α : Δ^n → Δ^k` non-injective. -/
def IsNormalizedCochain {X : Type} [TopologicalSpace X] {n : ℕ} (φ : SingCochain X n) : Prop :=
  ∀ {k : ℕ} (σ : SingSimplex X k) (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k),
    ¬ Function.Injective α.toOrderHom →
    φ (σ.comp (SimplexCategory.toTop.map α)) = 0

lemma shuffle2Idx_mono {n : ℕ} (π : Fin n → Bool) (c : Bool) {m₁ m₂ : Fin (n + 1)}
    (h : m₁ ≤ m₂) : shuffle2Idx π c m₁ ≤ shuffle2Idx π c m₂ := by
  unfold shuffle2Idx
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 h, hk.2⟩

/-- Left projection simplex morphism `Δ^{p+q} → Δ^p` of a `(p, q)`-shuffle `π`. -/
def shuffleProjL (p q : ℕ) (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p :=
  SimplexCategory.Hom.mk
    ⟨fun m => ⟨shuffle2Idx π false m, Nat.lt_succ_of_le ((shuffle2Idx_le π false m).trans hπ.1.le)⟩,
     fun _ _ h => shuffle2Idx_mono π false h⟩

/-- Right projection simplex morphism `Δ^{p+q} → Δ^q` of a `(p, q)`-shuffle `π`. -/
def shuffleProjR (p q : ℕ) (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk q :=
  SimplexCategory.Hom.mk
    ⟨fun m => ⟨shuffle2Idx π true m, Nat.lt_succ_of_le ((shuffle2Idx_le π true m).trans hπ.2.le)⟩,
     fun _ _ h => shuffle2Idx_mono π true h⟩

/-- Product `(p + q)`-simplex associated to `σ : Δ^p → X`, `τ : Δ^q → Y`, and a `(p, q)`-shuffle `π`. -/
noncomputable def shuffleSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y q)
    (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) : SingSimplex (X × Y) (p + q) :=
  (σ.comp (SimplexCategory.toTop.map (shuffleProjL p q π hπ))).prodMk
    (τ.comp (SimplexCategory.toTop.map (shuffleProjR p q π hπ)))

/-- Bilinear mod 2 Eilenberg–Zilber shuffle product on singular chains. -/
noncomputable def ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) :
    SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q) :=
  Finsupp.linearCombination (ZMod 2) fun σ : SingSimplex X p =>
    Finsupp.linearCombination (ZMod 2) fun τ : SingSimplex Y q =>
      ∑ π : {π : Fin (p + q) → Bool // IsShuffle2 p q π},
        Finsupp.single (shuffleSimplex p q σ τ π.1 π.2) (1 : ZMod 2)

@[simp]
lemma ezShuffle_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    ezShuffle p q (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ π : {π : Fin (p + q) → Bool // IsShuffle2 p q π},
        Finsupp.single (shuffleSimplex p q σ τ π.1 π.2) (1 : ZMod 2) := by
  simp [ezShuffle]

/-- The identity `(p, q)`-shuffle: `p` `false`s followed by `q` `true`s. -/
def idShuffle (p q : ℕ) : Fin (p + q) → Bool :=
  fun k => decide (p ≤ k.1)

lemma idShuffle_isShuffle2 (p q : ℕ) : IsShuffle2 p q (idShuffle p q) := by
  constructor
  · have h : (Finset.univ.filter (fun k : Fin (p + q) => idShuffle p q k = false)).card =
        (Finset.range p).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle,
          decide_eq_false_iff_not, not_le] at hk
        exact Finset.mem_range.mpr hk
      · intro a _ b _ hab; exact Fin.ext hab
      · intro b hb
        rw [Finset.mem_range] at hb
        exact ⟨⟨b, by omega⟩, by simp [idShuffle, Nat.not_le.mpr hb]; exact hb, rfl⟩
    rw [h, Finset.card_range]
  · have h : (Finset.univ.filter (fun k : Fin (p + q) => idShuffle p q k = true)).card =
        (Finset.range q).card := by
      refine Finset.card_bij (fun k _ => k.1 - p) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle,
          decide_eq_true_eq] at hk
        dsimp only; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle,
          decide_eq_true_eq] at ha hb
        dsimp only at hab
        exact Fin.ext (by omega)
      · intro b hb
        rw [Finset.mem_range] at hb
        refine ⟨⟨p + b, by omega⟩, ?_, by dsimp only; omega⟩
        simp [idShuffle]
    rw [h, Finset.card_range]

private lemma toTop_comp_apply {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) (σ : SingSimplex X c) :
    (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
      σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
  ext t
  change σ ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t)) =
    σ ((SimplexCategory.toTop.map (f ≫ g)) t)
  rw [SimplexCategory.toTop.map_comp]; rfl

private lemma idShuffle_front (p q : ℕ) :
    frontSimplexHom p q ≫ shuffleProjL p q (idShuffle p q) (idShuffle_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk p) := by
  ext x
  have hx : x.1 < p + 1 := x.2
  change shuffle2Idx (idShuffle p q) false ⟨x.1, by omega⟩ = x.1
  unfold shuffle2Idx
  have h : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < x.1 ∧ idShuffle p q k = false)).card =
      (Finset.range x.1).card := by
    refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk.1
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle,
        decide_eq_false_iff_not, not_le]
      exact ⟨hb, by omega⟩
  rw [h, Finset.card_range]

private lemma idShuffle_back (p q : ℕ) :
    backSimplexHom p q ≫ shuffleProjR p q (idShuffle p q) (idShuffle_isShuffle2 p q) =
      𝟙 (SimplexCategory.mk q) := by
  ext x
  have hx : x.1 < q + 1 := x.2
  change shuffle2Idx (idShuffle p q) true ⟨p + x.1, by omega⟩ = x.1
  unfold shuffle2Idx
  have h : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < p + x.1 ∧ idShuffle p q k = true)).card =
      (Finset.range x.1).card := by
    refine Finset.card_bij (fun k _ => k.1 - p) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle,
        decide_eq_true_eq] at hk
      dsimp only; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle,
        decide_eq_true_eq] at ha hb
      dsimp only at hab
      exact Fin.ext (by omega)
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨⟨p + b, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idShuffle, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
  rw [h, Finset.card_range]

private lemma eq_idShuffle_of_inj (p q : ℕ) (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π)
    (hL : Function.Injective (frontSimplexHom p q ≫ shuffleProjL p q π hπ).toOrderHom)
    (hR : Function.Injective (backSimplexHom p q ≫ shuffleProjR p q π hπ).toOrderHom) :
    π = idShuffle p q := by
  funext k
  unfold idShuffle
  by_cases hk : p ≤ k.1
  · simp only [hk, decide_true]
    by_contra hne
    have hfalse : π k = false := by cases h : π k <;> simp_all
    let j : Fin q := ⟨k.1 - p, by omega⟩
    have heq : (backSimplexHom p q ≫ shuffleProjR p q π hπ).toOrderHom j.castSucc =
        (backSimplexHom p q ≫ shuffleProjR p q π hπ).toOrderHom j.succ := by
      apply Fin.ext
      change shuffle2Idx π true ⟨p + j.1, by omega⟩ =
        shuffle2Idx π true ⟨p + (j.1 + 1), by omega⟩
      have h1 : (⟨p + j.1, by omega⟩ : Fin (p + q + 1)) = k.castSucc := Fin.ext (by dsimp [j]; omega)
      have h2 : (⟨p + (j.1 + 1), by omega⟩ : Fin (p + q + 1)) = k.succ := Fin.ext (by dsimp [j]; omega)
      rw [h1, h2, shuffle2Idx_succ_ne π true k (by rw [hfalse]; decide)]
    have hne' : j.castSucc ≠ j.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    exact hne' (hR heq)
  · simp only [hk, decide_false]
    by_contra hne
    have htrue : π k = true := by cases h : π k <;> simp_all
    let i : Fin p := ⟨k.1, by omega⟩
    have heq : (frontSimplexHom p q ≫ shuffleProjL p q π hπ).toOrderHom i.castSucc =
        (frontSimplexHom p q ≫ shuffleProjL p q π hπ).toOrderHom i.succ := by
      apply Fin.ext
      change shuffle2Idx π false ⟨i.1, by omega⟩ =
        shuffle2Idx π false ⟨i.1 + 1, by omega⟩
      have h1 : (⟨i.1, by omega⟩ : Fin (p + q + 1)) = k.castSucc := Fin.ext rfl
      have h2 : (⟨i.1 + 1, by omega⟩ : Fin (p + q + 1)) = k.succ := Fin.ext rfl
      rw [h1, h2, shuffle2Idx_succ_ne π false k (by rw [htrue]; decide)]
    have hne' : i.castSucc ≠ i.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    exact hne' (hL heq)

private lemma cochainCast_apply {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n)
    (c : SingCochain Z m) (σ : SingSimplex Z n) :
    cochainCast h c σ =
      c (σ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)))) := by
  subst h
  change c σ = c (σ.comp (SimplexCategory.toTop.map (𝟙 _)))
  congr 1; ext t; change σ t = σ ((SimplexCategory.toTop.map (𝟙 _)) t)
  rw [SimplexCategory.toTop.map_id]; rfl

private lemma cup_on_shuffleSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p' q' : ℕ} (hdeg : p' + q' = p + q)
    (φ : SingCochain X p') (ψ : SingCochain Y q')
    (σ : SingSimplex X p) (τ : SingSimplex Y q)
    (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) :
    cochainCast hdeg
      (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ)
        (cochainPullback ContinuousMap.snd q' ψ))
      (shuffleSimplex p q σ τ π hπ) =
    φ (σ.comp (SimplexCategory.toTop.map
        (frontSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hdeg) ≫
          shuffleProjL p q π hπ))) *
    ψ (τ.comp (SimplexCategory.toTop.map
        (backSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hdeg) ≫
          shuffleProjR p q π hπ))) := by
  rw [cochainCast_apply]
  change φ (ContinuousMap.fst.comp
      (((shuffleSimplex p q σ τ π hπ).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hdeg)))).comp
        (frontFaceMap p' q'))) *
    ψ (ContinuousMap.snd.comp
      (((shuffleSimplex p q σ τ π hπ).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hdeg)))).comp
        (backFaceMap p' q'))) = _
  have h1 : ContinuousMap.fst.comp
      (((shuffleSimplex p q σ τ π hπ).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hdeg)))).comp
        (frontFaceMap p' q')) =
      ((σ.comp (SimplexCategory.toTop.map (shuffleProjL p q π hπ))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hdeg)))).comp
        (frontFaceMap p' q') := by ext t; rfl
  have h2 : ContinuousMap.snd.comp
      (((shuffleSimplex p q σ τ π hπ).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hdeg)))).comp
        (backFaceMap p' q')) =
      ((τ.comp (SimplexCategory.toTop.map (shuffleProjR p q π hπ))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hdeg)))).comp
        (backFaceMap p' q') := by ext t; rfl
  rw [h1, h2, frontFaceMap, backFaceMap, toTop_comp_apply, toTop_comp_apply,
    toTop_comp_apply, toTop_comp_apply]
  simp [Category.assoc]

/-- Evaluation of a normalized cross-product cocycle on `ezShuffle p q` vanishes whenever
`p' ≠ p` (with `p' + q' = p + q`). -/
theorem evalCochain_cup_ezShuffle_ne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p' q' : ℕ} (hdeg : p' + q' = p + q) (hne : p' ≠ p)
    (φ : SingCochain X p') (hφ : IsNormalizedCochain φ)
    (ψ : SingCochain Y q') (hψ : IsNormalizedCochain ψ)
    (c : SingChain X p) (d : SingChain Y q) :
    evalCochain (X × Y) (p + q)
      (cochainCast hdeg
        (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ)
          (cochainPullback ContinuousMap.snd q' ψ)))
      (ezShuffle p q c d) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hsingle σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
      simp [Finsupp.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
    suffices h : evalCochain (X × Y) (p + q)
        (cochainCast hdeg
          (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ)
            (cochainPullback ContinuousMap.snd q' ψ)))
        (ezShuffle p q (Finsupp.single σ 1) d) = 0 by rw [h, mul_zero]
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | hsingle τ s =>
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [hs, map_smul, map_smul, smul_eq_mul, ezShuffle_single, map_sum]
      suffices hsum : ∑ π : {π : Fin (p + q) → Bool // IsShuffle2 p q π},
          evalCochain (X × Y) (p + q)
            (cochainCast hdeg
              (cupCochain p' q' (cochainPullback ContinuousMap.fst p' φ)
                (cochainPullback ContinuousMap.snd q' ψ)))
            (Finsupp.single (shuffleSimplex p q σ τ π.1 π.2) 1) = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [evalCochain_single, cup_on_shuffleSimplex hdeg φ ψ σ τ π.1 π.2]
      by_cases hgt : p < p'
      · have hnotinj : ¬ Function.Injective
            (frontSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hdeg) ≫
              shuffleProjL p q π.1 π.2).toOrderHom := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
          omega
        rw [hφ σ _ hnotinj, zero_mul]
      · have hqgt : q < q' := by omega
        have hnotinj : ¬ Function.Injective
            (backSimplexHom p' q' ≫ eqToHom (congrArg SimplexCategory.mk hdeg) ≫
              shuffleProjR p q π.1 π.2).toOrderHom := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
          omega
        rw [hψ τ _ hnotinj, mul_zero]

/-- Evaluation of a normalized cross-product cocycle of matching bidegree `(p, q)` on
`ezShuffle p q c d` equals `⟨φ, c⟩ * ⟨ψ, d⟩`. -/
theorem evalCochain_cup_ezShuffle_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ)
    (φ : SingCochain X p) (hφ : IsNormalizedCochain φ)
    (ψ : SingCochain Y q) (hψ : IsNormalizedCochain ψ)
    (c : SingChain X p) (d : SingChain Y q) :
    evalCochain (X × Y) (p + q)
      (cupCochain p q (cochainPullback ContinuousMap.fst p φ)
        (cochainPullback ContinuousMap.snd q ψ))
      (ezShuffle p q c d) =
    evalCochain X p φ c * evalCochain Y q ψ d := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; ring
  | hsingle σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
      simp [Finsupp.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    congr 1
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd d₁ d₂ h₁ h₂ => simp only [map_add, h₁, h₂]; ring
    | hsingle τ s =>
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [hs, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
      congr 1
      rw [ezShuffle_single, map_sum, evalCochain_single, evalCochain_single]
      let π₀ : {π : Fin (p + q) → Bool // IsShuffle2 p q π} :=
        ⟨idShuffle p q, idShuffle_isShuffle2 p q⟩
      rw [Finset.sum_eq_single π₀]
      · rw [evalCochain_single]
        have h := cup_on_shuffleSimplex (rfl : p + q = p + q) φ ψ σ τ π₀.1 π₀.2
        simp only [cochainCast, LinearEquiv.refl_apply, eqToHom_refl, Category.id_comp] at h
        rw [h, idShuffle_front, idShuffle_back]
        have hσ : σ.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk p))) = σ := by
          ext t; change σ ((SimplexCategory.toTop.map (𝟙 _)) t) = σ t
          rw [SimplexCategory.toTop.map_id]; rfl
        have hτ : τ.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk q))) = τ := by
          ext t; change τ ((SimplexCategory.toTop.map (𝟙 _)) t) = τ t
          rw [SimplexCategory.toTop.map_id]; rfl
        rw [hσ, hτ]
      · intro π _ hne
        rw [evalCochain_single]
        have h := cup_on_shuffleSimplex (rfl : p + q = p + q) φ ψ σ τ π.1 π.2
        simp only [cochainCast, LinearEquiv.refl_apply, eqToHom_refl, Category.id_comp] at h
        rw [h]
        by_cases hL : Function.Injective (frontSimplexHom p q ≫ shuffleProjL p q π.1 π.2).toOrderHom
        · by_cases hR : Function.Injective (backSimplexHom p q ≫ shuffleProjR p q π.1 π.2).toOrderHom
          · exact absurd (Subtype.ext (eq_idShuffle_of_inj p q π.1 π.2 hL hR)) hne
          · rw [hψ τ _ hR, mul_zero]
        · rw [hφ σ _ hL, zero_mul]
      · intro hnotmem; exact absurd (Finset.mem_univ π₀) hnotmem

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
