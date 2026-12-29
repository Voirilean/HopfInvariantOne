import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.SteenrodSquares.Adem.ChainHomotopy
import HopfInvariantOne.Impl.SteenrodSquares.Adem.OperadAction

/-!
# The Adem Relations for Steenrod Squares (`M4D`)

Assembles the cochain-level proof of the Adem relations in the mod 2 Steenrod algebra
following Brumfiel–Medina-Mardones–Morgan (2021, arXiv:2006.09354):

1. `bmmSymCycle_isCoinvariantBoundary` (`Adem.ChainHomotopy`): the symmetric Adem cycle
   `bmmSymCycle p q` in `N_{p+q}(EΣ₄)` is a boundary in `N_*(BΣ₄)`.
2. `barE4ActionBundle` (`Adem.OperadAction`): the Barratt–Eccles `E₄` operad action on
   mod 2 singular cocycles via Berger–Fresse table reduction and surjection evaluation.
3. `bmmTheorem03`: applying `barE4ActionBundle` to `bmmSymCycle_isCoinvariantBoundary`
   yields the symmetric cohomological Adem identity `BMMTheorem03 S` (Theorem 0.3).
4. `adem_relations`: applying `adem_from_bmm03` (`Adem.Reduction`) yields
   `SteenrodAdemAxiom S`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

private lemma cochainCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (φ : SingCochain X a) :
    cochainCast h2 (cochainCast h1 φ) = cochainCast (h1.trans h2) φ := by
  subst h1; subst h2; rfl

private lemma cohomologyCast_sq2_eq (S : SteenrodSquareOperations)
    {X : Type} [TopologicalSpace X] {n N M : ℕ}
    {k₁ k₂ k₁' k₂' : ℕ} (h1 : k₁ = k₁') (h2 : k₂ = k₂')
    (hM : M = N) (hM1 : (n + k₁) + k₂ = M) (hd2 : (n + k₁') + k₂' = N)
    (x : SingCohomology X n) :
    cohomologyCast hM (cohomologyCast hM1 (S.sq k₂ (n + k₁) (S.sq k₁ n x))) =
      cohomologyCast hd2 (S.sq k₂' (n + k₁') (S.sq k₁' n x)) := by
  subst h1; subst h2; subst hM; rfl

private lemma coboundary_cochainCast {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (φ : SingCochain X a) :
    coboundary X b (cochainCast h φ) =
      cochainCast (congrArg (· + 1) h) (coboundary X a φ) := by
  subst h; rfl

private lemma coboundary_coboundary_apply {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) :
    coboundary X (n + 1) (coboundary X n φ) = 0 := by
  change ((coboundary X (n + 1)).comp (coboundary X n)) φ = 0
  rw [coboundary_comp_coboundary]; rfl

private lemma toCohomologyClass_cochainCast {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (α : LinearMap.ker (coboundary X a)) :
    cohomologyCast h (toCohomologyClass a α) =
      toCohomologyClass b ⟨cochainCast h α.1, LinearMap.mem_ker.mpr (by
        rw [coboundary_cochainCast, α.2, map_zero])⟩ := by
  subst h; rfl

private lemma cupI_iter_cast_congr {X : Type} [TopologicalSpace X] {n N : ℕ}
    {r₁ s₁ r₂ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (h₁ : (n + n - s₁) + (n + n - s₁) - r₁ = N)
    (h₂ : (n + n - s₂) + (n + n - s₂) - r₂ = N)
    (φ : SingCochain X n) :
    cochainCast h₁ (cupI r₁ (n + n - s₁) (n + n - s₁) (cupI s₁ n n φ φ) (cupI s₁ n n φ φ)) =
    cochainCast h₂ (cupI r₂ (n + n - s₂) (n + n - s₂) (cupI s₂ n n φ φ) (cupI s₂ n n φ φ)) := by
  subst hr; subst hs; rfl

private lemma toCohomologyClass_coboundary' {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) :
    toCohomologyClass (n + 1) ⟨coboundary X n φ, coboundary_coboundary_apply n φ⟩ = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩

private lemma act_barE4Cast
    (act : ∀ {X : Type} [TopologicalSpace X] (n d : ℕ), d ≤ 4 * n →
      NormBarE 4 d →ₗ[ZMod 2] (LinearMap.ker (coboundary X n) → SingCochain X (4 * n - d)))
    {X : Type} [TopologicalSpace X] (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (hd₁ : d₁ ≤ 4 * n) (hd₂ : d₂ ≤ 4 * n) (c : NormBarE 4 d₁)
    (α : LinearMap.ker (coboundary X n)) :
    act n d₂ hd₂ (barE4Cast h c) α =
      cochainCast (by omega : 4 * n - d₁ = 4 * n - d₂) (act n d₁ hd₁ c α) := by
  subst h
  simp [barE4Cast, cochainCast]

/-- `cupI i p q φ ψ = 0` whenever `p < i`, since every `i`-regular first set contains `i + 1` vertices. -/
private lemma cupI_eq_zero_of_gt_left {X : Type} [TopologicalSpace X] {i p q : ℕ}
    (hi : p < i) (φ : SingCochain X p) (ψ : SingCochain X q) :
    cupI i p q φ ψ = 0 := by
  funext σ
  change cupICochain i p q φ ψ σ = 0
  unfold cupICochain
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with hs hA
  · exfalso
    have hsub : Finset.univ.image s ⊆ cupIFirstSet i (p + q - i) s := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact mem_cupIFirstSet_of_mem_range' hs k
    have hcard : i + 1 ≤ (cupIFirstSet i (p + q - i) s).card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hs.injective, Finset.card_univ, Fintype.card_fin] at this
    omega
  all_goals rfl

private lemma toCohomologyClass_cupI_sq2 (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S)
    {X : Type} [TopologicalSpace X] (n k₁ k₂ : ℕ)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n + k₁)
    (α : LinearMap.ker (coboundary X n)) :
    ∃ hcoc : coboundary X ((n + k₁) + k₂)
      (cochainCast (by omega : (n + n - (n - k₁)) + (n + n - (n - k₁)) - (n + k₁ - k₂) = (n + k₁) + k₂)
        (cupI (n + k₁ - k₂) (n + n - (n - k₁)) (n + n - (n - k₁))
          (cupI (n - k₁) n n α.1 α.1) (cupI (n - k₁) n n α.1 α.1))) = 0,
      S.sq k₂ (n + k₁) (S.sq k₁ n (toCohomologyClass n α)) =
        toCohomologyClass ((n + k₁) + k₂) ⟨_, hcoc⟩ := by
  have hcast :
      cochainCast (by omega : (n + n - (n - k₁)) + (n + n - (n - k₁)) - (n + k₁ - k₂) = (n + k₁) + k₂)
        (cupI (n + k₁ - k₂) (n + n - (n - k₁)) (n + n - (n - k₁))
          (cupI (n - k₁) n n α.1 α.1) (cupI (n - k₁) n n α.1 α.1)) =
      (cupISqCocycle hc (n + k₁) k₂ hk₂ (cupISqCocycle hc n k₁ hk₁ α)).1 := by
    dsimp only [cupISqCocycle]
    have hgen : ∀ (m : ℕ) (hm : m = n + k₁) (φ : SingCochain X m),
        cochainCast (by omega : m + m - (n + k₁ - k₂) = (n + k₁) + k₂)
          (cupI (n + k₁ - k₂) m m φ φ) =
        cochainCast (by omega : (n + k₁) + (n + k₁) - (n + k₁ - k₂) = (n + k₁) + k₂)
          (cupI (n + k₁ - k₂) (n + k₁) (n + k₁) (cochainCast hm φ) (cochainCast hm φ)) := by
      rintro m rfl φ
      simp [cochainCast]
    exact hgen (n + n - (n - k₁)) (cupISqDeg hk₁) (cupI (n - k₁) n n α.1 α.1)
  refine ⟨by rw [hcast]; exact (cupISqCocycle hc (n + k₁) k₂ hk₂ (cupISqCocycle hc n k₁ hk₁ α)).2, ?_⟩
  rw [hS.2 k₁ n hk₁ α, hS.2 k₂ (n + k₁) hk₂ (cupISqCocycle hc n k₁ hk₁ α)]
  congr 1
  exact Subtype.ext hcast.symm

private lemma toCohomologyClass_surj {X : Type} [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (toCohomologyClass (X := X) n) := by
  cases n with
  | zero => exact Function.surjective_id
  | succ n => exact Submodule.mkQ_surjective _

private lemma toCohomologyClass_eq_of_eq {X : Type} [TopologicalSpace X] {d : ℕ}
    {a b : SingCochain X d} (ha : coboundary X d a = 0) (hb : coboundary X d b = 0)
    (h : a = b) :
    toCohomologyClass d ⟨a, ha⟩ = toCohomologyClass d ⟨b, hb⟩ := by
  subst h; rfl

private lemma barComp22_cohomology (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S)
    (act : ∀ {X : Type} [TopologicalSpace X] (n d : ℕ), d ≤ 4 * n →
      NormBarE 4 d →ₗ[ZMod 2] (LinearMap.ker (coboundary X n) → SingCochain X (4 * n - d)))
    (hcomp : ∀ {X : Type} [TopologicalSpace X] (n r s t : ℕ) (h : r + s + t ≤ 4 * n)
      (α : LinearMap.ker (coboundary X n)),
      act n (r + s + t) h (barComp22 r s t (tildeX r) (tildeX s) (tildeX t)) α =
        if hs : s ≤ n then
          if ht : t ≤ n then
            cochainCast (by omega : (n + n - s) + (n + n - t) - r = 4 * n - (r + s + t))
              (cupI r (n + n - s) (n + n - t) (cupI s n n α.1 α.1) (cupI t n n α.1 α.1))
          else 0
        else 0)
    {X : Type} [TopologicalSpace X] (n p q : ℕ) (hpq : p + q ≤ 4 * n)
    (α : LinearMap.ker (coboundary X n)) (r s : ℕ) (hrs : r + s + s = p + q) :
    ∃ hcoc : coboundary X (4 * n - (p + q))
      (act n (p + q) hpq
        (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α) = 0,
    toCohomologyClass (4 * n - (p + q)) ⟨_, hcoc⟩ =
      if hs : s ≤ n ∧ r + s ≤ 2 * n then
        cohomologyCast (by omega : (n + (n - s)) + (2 * n - s - r) = 4 * n - (p + q))
          (S.sq (2 * n - s - r) (n + (n - s)) (S.sq (n - s) n (toCohomologyClass n α)))
      else 0 := by
  have hact_eq : act n (p + q) hpq
      (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α =
      if hs : s ≤ n then
        cochainCast (by omega : (n + n - s) + (n + n - s) - r = 4 * n - (p + q))
          (cupI r (n + n - s) (n + n - s) (cupI s n n α.1 α.1) (cupI s n n α.1 α.1))
      else 0 := by
    rw [act_barE4Cast act n hrs (by omega) hpq, hcomp n r s s (by omega) α]
    split_ifs with hs
    · rw [cochainCast_trans]
    · simp
  by_cases hs : s ≤ n
  · by_cases hr : r + s ≤ 2 * n
    · have hk₁ : n - s ≤ n := by omega
      have hk₂ : 2 * n - s - r ≤ n + (n - s) := by omega
      obtain ⟨hcoc2, hsq2⟩ := toCohomologyClass_cupI_sq2 hc S hS n (n - s) (2 * n - s - r) hk₁ hk₂ α
      have hsub_s : n - (n - s) = s := by omega
      have hsub_r : n + (n - s) - (2 * n - s - r) = r := by omega
      have hdeg_eq : (n + (n - s)) + (2 * n - s - r) = 4 * n - (p + q) := by omega
      have hcoch : act n (p + q) hpq
          (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α =
          cochainCast hdeg_eq
            (cochainCast (by omega : (n + n - (n - (n - s))) + (n + n - (n - (n - s))) -
                (n + (n - s) - (2 * n - s - r)) = (n + (n - s)) + (2 * n - s - r))
              (cupI (n + (n - s) - (2 * n - s - r))
                (n + n - (n - (n - s))) (n + n - (n - (n - s)))
                (cupI (n - (n - s)) n n α.1 α.1) (cupI (n - (n - s)) n n α.1 α.1))) := by
        rw [hact_eq, dif_pos hs, cochainCast_trans]
        exact cupI_iter_cast_congr hsub_r.symm hsub_s.symm _ _ α.1
      have hcoc_r : coboundary X (4 * n - (p + q))
          (act n (p + q) hpq (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α) = 0 := by
        rw [hcoch, coboundary_cochainCast, hcoc2, map_zero]
      refine ⟨hcoc_r, ?_⟩
      simp only [hs, hr, and_self, ↓reduceDIte]
      rw [hsq2, toCohomologyClass_cochainCast]
      exact toCohomologyClass_eq_of_eq hcoc_r _ hcoch
    · have hzero : cupI r (n + n - s) (n + n - s) (cupI s n n α.1 α.1) (cupI s n n α.1 α.1) = 0 :=
        cupI_eq_zero_of_gt_left (by omega) _ _
      have hact0 : act n (p + q) hpq
          (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α = 0 := by
        rw [hact_eq, dif_pos hs, hzero, map_zero]
      have hcoc0 : coboundary X (4 * n - (p + q))
          (act n (p + q) hpq (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α) = 0 := by
        rw [hact0, map_zero]
      refine ⟨hcoc0, ?_⟩
      simp only [hs, hr, and_false, ↓reduceDIte]
      exact (toCohomologyClass_eq_of_eq hcoc0 (map_zero _) hact0).trans (map_zero _)
  · have hact0 : act n (p + q) hpq
        (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α = 0 := by
      rw [hact_eq, dif_neg hs]
    have hcoc0 : coboundary X (4 * n - (p + q))
        (act n (p + q) hpq (barE4Cast hrs (barComp22 r s s (tildeX r) (tildeX s) (tildeX s))) α) = 0 := by
      rw [hact0, map_zero]
    refine ⟨hcoc0, ?_⟩
    simp only [hs, false_and, ↓reduceDIte]
    exact (toCohomologyClass_eq_of_eq hcoc0 (map_zero _) hact0).trans (map_zero _)

set_option maxHeartbeats 400000 in
/-- BMM (2021) Theorem 0.3: the symmetric Adem identity in mod 2 singular cohomology. -/
theorem bmmTheorem03 (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S) :
    BMMTheorem03 S := by
  rcases barE4ActionBundle with ⟨act, hinv, hdiff, hcomp⟩
  intro X _ n p q hp hq x
  rcases toCohomologyClass_surj n x with ⟨α, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, le_refl, and_self,
      ↓reduceDIte, Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_smul]
    have h2 : ∀ v : SingCohomology X 0, v + v = 0 := fun v => by
      have h11 : ((1 : ZMod 2) + 1) • v = 0 := by rw [CharTwo.add_self_eq_zero, zero_smul]
      simpa [add_smul] using h11
    exact h2 _
  · have hpq : p + q ≤ 4 * n := by omega
    have hpq1 : p + q + 1 ≤ 4 * n := by omega
    rcases bmmSymCycle_isCoinvariantBoundary p q with ⟨z, w, hcyc⟩
    -- Evaluate `act n (p + q) hpq` on `bmmSymCycle p q`
    have hact_bd : act n (p + q) hpq (bmmSymCycle p q) α =
        cochainCast (by omega : 4 * n - (p + q + 1) + 1 = 4 * n - (p + q))
          (coboundary X (4 * n - (p + q + 1)) (act n (p + q + 1) hpq1 z α)) := by
      rw [hcyc, map_add, Pi.add_apply, hdiff n (p + q) hpq1 z α]
      have hsum_eq : act n (p + q) hpq
          (∑ σ : Equiv.Perm (Fin 4), (normBarAction 4 (p + q) σ (w σ) + w σ)) α = 0 := by
        rw [map_sum]
        simp only [LinearMap.map_add, Pi.add_apply, Finset.sum_apply, hinv]
        funext τ
        simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro σ _
        exact CharTwo.add_self_eq_zero _
      rw [hsum_eq, add_zero]
    have hact_cocycle : coboundary X (4 * n - (p + q)) (act n (p + q) hpq (bmmSymCycle p q) α) = 0 := by
      rw [hact_bd, coboundary_cochainCast, coboundary_coboundary_apply, map_zero]
    have hact_class0 : toCohomologyClass (4 * n - (p + q))
        ⟨act n (p + q) hpq (bmmSymCycle p q) α, hact_cocycle⟩ = 0 := by
      have h1 := toCohomologyClass_cochainCast
        (by omega : 4 * n - (p + q + 1) + 1 = 4 * n - (p + q))
        ⟨coboundary X (4 * n - (p + q + 1)) (act n (p + q + 1) hpq1 z α),
          coboundary_coboundary_apply _ _⟩
      have h0 : toCohomologyClass (4 * n - (p + q + 1) + 1)
          ⟨coboundary X (4 * n - (p + q + 1)) (act n (p + q + 1) hpq1 z α),
            coboundary_coboundary_apply _ _⟩ = 0 :=
        toCohomologyClass_coboundary' _ _
      have hsub : (⟨act n (p + q) hpq (bmmSymCycle p q) α, hact_cocycle⟩ :
            LinearMap.ker (coboundary X (4 * n - (p + q)))) =
          ⟨cochainCast (by omega : 4 * n - (p + q + 1) + 1 = 4 * n - (p + q))
            (coboundary X (4 * n - (p + q + 1)) (act n (p + q + 1) hpq1 z α)),
            LinearMap.mem_ker.mpr (by rw [coboundary_cochainCast, coboundary_coboundary_apply, map_zero])⟩ :=
        Subtype.ext hact_bd
      rw [hsub, ← h1, h0, map_zero]
    -- Helper: each `barComp22 r s s` term is a cocycle whose cohomology class is `Sq^{2n-s-r} Sq^{n-s} [α]` (or 0)
    have hterm := barComp22_cohomology hc S hS act hcomp n p q hpq α
    -- Assemble cocycle sums for the two halves of `bmmSymCycle p q`
    let f1 : ℕ → LinearMap.ker (coboundary X (4 * n - (p + q))) := fun ℓ =>
      if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
        ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
          ⟨act n (p + q) hpq
            (barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
              (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
                (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))) α,
           (hterm (p + 2 * ℓ - q) (q - ℓ) (by omega)).choose⟩
      else 0
    let f2 : ℕ → LinearMap.ker (coboundary X (4 * n - (p + q))) := fun ℓ =>
      if hℓ : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p then
        ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) •
          ⟨act n (p + q) hpq
            (barE4Cast (by omega : (q + 2 * ℓ - p) + (p - ℓ) + (p - ℓ) = p + q)
              (barComp22 (q + 2 * ℓ - p) (p - ℓ) (p - ℓ)
                (tildeX (q + 2 * ℓ - p)) (tildeX (p - ℓ)) (tildeX (p - ℓ)))) α,
           (hterm (q + 2 * ℓ - p) (p - ℓ) (by omega)).choose⟩
      else 0
    have hsum_val : ((∑ ℓ ∈ Finset.range (q / 2 + 1), f1 ℓ) +
        (∑ ℓ ∈ Finset.range (p / 2 + 1), f2 ℓ) :
          LinearMap.ker (coboundary X (4 * n - (p + q)))).1 =
        act n (p + q) hpq (bmmSymCycle p q) α := by
      let actα : NormBarE 4 (p + q) →ₗ[ZMod 2] SingCochain X (4 * n - (p + q)) :=
        { toFun := fun c => act n (p + q) hpq c α
          map_add' := fun c₁ c₂ => by dsimp only; rw [map_add]; rfl
          map_smul' := fun r c => by dsimp only; rw [map_smul]; rfl }
      change ((∑ ℓ ∈ Finset.range (q / 2 + 1), f1 ℓ) +
          (∑ ℓ ∈ Finset.range (p / 2 + 1), f2 ℓ)).1 = actα (bmmSymCycle p q)
      rw [bmmSymCycle, map_add, map_sum, map_sum]
      simp only [Submodule.coe_add, AddSubmonoidClass.coe_finset_sum]
      congr 1
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        dsimp only [f1]
        by_cases hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q
        · simp only [dif_pos hℓ, SetLike.val_smul, map_smul]; rfl
        · simp only [dif_neg hℓ, ZeroMemClass.coe_zero, map_zero]
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        dsimp only [f2]
        by_cases hℓ : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p
        · simp only [dif_pos hℓ, SetLike.val_smul, map_smul]; rfl
        · simp only [dif_neg hℓ, ZeroMemClass.coe_zero, map_zero]
    have hsum_class0 : toCohomologyClass (4 * n - (p + q))
        ((∑ ℓ ∈ Finset.range (q / 2 + 1), f1 ℓ) +
         (∑ ℓ ∈ Finset.range (p / 2 + 1), f2 ℓ)) = 0 := by
      have hsub : (∑ ℓ ∈ Finset.range (q / 2 + 1), f1 ℓ) +
          (∑ ℓ ∈ Finset.range (p / 2 + 1), f2 ℓ) =
          ⟨act n (p + q) hpq (bmmSymCycle p q) α, hact_cocycle⟩ :=
        Subtype.ext hsum_val
      rw [hsub, hact_class0]
    rw [map_add, map_sum, map_sum] at hsum_class0
    -- Match each summand with `BMMTheorem03`
    have hdeg_pq : 4 * n - p - q = 4 * n - (p + q) := by omega
    apply (cohomologyCast hdeg_pq).injective
    rw [map_zero, ← hsum_class0, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ hℓmem => ?_
      have hℓ_le : 2 * ℓ ≤ q := by have := Finset.mem_range.mp hℓmem; omega
      dsimp only [f1]
      by_cases h1 : q ≤ p + 2 * ℓ
      · have h12 : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q := ⟨h1, hℓ_le⟩
        rw [dif_pos h12, map_smul, (hterm (p + 2 * ℓ - q) (q - ℓ) (by omega)).choose_spec]
        by_cases h2 : q ≤ n + ℓ ∧ p + ℓ ≤ 2 * n
        · have h2' : q - ℓ ≤ n ∧ (p + 2 * ℓ - q) + (q - ℓ) ≤ 2 * n := by omega
          rw [dif_pos h2, dif_pos h2', map_smul]
          exact congrArg (((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) • ·)
            (cohomologyCast_sq2_eq S (by omega) (by omega) hdeg_pq _ _ (toCohomologyClass n α))
        · have h2' : ¬ (q - ℓ ≤ n ∧ (p + 2 * ℓ - q) + (q - ℓ) ≤ 2 * n) := by omega
          rw [dif_neg h2, dif_neg h2', map_zero, smul_zero]
      · have h12 : ¬ (q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q) := fun h => h1 h.1
        rw [dif_neg h12, map_zero]
        split_ifs with h2
        · rw [hS.1 (2 * n - p - ℓ) (n + (n + ℓ - q)) (by omega), map_zero, smul_zero, map_zero]
        · rw [map_zero]
    · refine Finset.sum_congr rfl fun ℓ hℓmem => ?_
      have hℓ_le : 2 * ℓ ≤ p := by have := Finset.mem_range.mp hℓmem; omega
      dsimp only [f2]
      by_cases h1 : p ≤ q + 2 * ℓ
      · have h12 : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p := ⟨h1, hℓ_le⟩
        rw [dif_pos h12, map_smul, (hterm (q + 2 * ℓ - p) (p - ℓ) (by omega)).choose_spec]
        by_cases h2 : q + ℓ ≤ 2 * n
        · have h2' : p - ℓ ≤ n ∧ (q + 2 * ℓ - p) + (p - ℓ) ≤ 2 * n := by omega
          rw [dif_pos h2, dif_pos h2', map_smul]
          exact congrArg (((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) • ·)
            (cohomologyCast_sq2_eq S (by omega) (by omega) hdeg_pq _ _ (toCohomologyClass n α))
        · have h2' : ¬ (p - ℓ ≤ n ∧ (q + 2 * ℓ - p) + (p - ℓ) ≤ 2 * n) := by omega
          rw [dif_neg h2, dif_neg h2', map_zero, smul_zero]
      · have h12 : ¬ (p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p) := fun h => h1 h.1
        rw [dif_neg h12, map_zero]
        split_ifs with h2
        · rw [hS.1 (2 * n - q - ℓ) (n + (n - p + ℓ)) (by omega), map_zero, smul_zero, map_zero]
        · rw [map_zero]

/-- Main theorem for card M4D: the Adem relations for Steenrod squares. -/
theorem adem_relations (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S) :
    SteenrodAdemAxiom S :=
  adem_from_bmm03 hb hc S hS (bmmTheorem03 hc S hS)

end HopfInvariantOne.Impl.SteenrodSquares.Adem
