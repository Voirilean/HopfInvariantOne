import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.LocalSection

/-!
# Cube Lifting for the Path-Loop Fibration `|pathProj n|`

Using the local continuous sections of `|pathProj n|` over finite skeleta (`LocalSection`),
the Lebesgue number lemma on the compact cube `I^m`, and lexicographic subcube gluing via the
fiberwise `ZMod 2`-action (`FiberAction`), proves that every continuous map
`f : I^m → skSet (emSimpSet (n + 1)) K` lifts continuously to `GeomReal (pathEM n)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.LocalSection

/-- The `m`-dimensional unit cube `I^m = (Fin m → unitInterval)`. -/
abbrev Cube (m : ℕ) : Type := Fin m → unitInterval

/-- Base-`N` lexicographic index of a multi-index `k : Fin m → Fin N`. -/
private def baseN {N : ℕ} : ∀ {m : ℕ}, (Fin m → Fin N) → ℕ
  | 0, _ => 0
  | m + 1, k => (k 0).1 * N ^ m + baseN (fun i : Fin m => k i.succ)

private lemma baseN_lt {N : ℕ} : ∀ {m : ℕ} (k : Fin m → Fin N), baseN k < N ^ m
  | 0, _ => by simp [baseN]
  | m + 1, k => by
    simp only [baseN, pow_succ']
    have h1 : (k 0).1 + 1 ≤ N := (k 0).2
    have h2 : baseN (fun i : Fin m => k i.succ) < N ^ m := baseN_lt _
    have h3 : ((k 0).1 + 1) * N ^ m ≤ N * N ^ m := Nat.mul_le_mul_right _ h1
    linarith

private lemma baseN_lt_iff {N : ℕ} : ∀ {m : ℕ} (j k : Fin m → Fin N),
    baseN j < baseN k ↔ ∃ i₀ : Fin m, (∀ i < i₀, j i = k i) ∧ (j i₀).1 < (k i₀).1
  | 0, j, k => by simp [baseN]
  | m + 1, j, k => by
    have hj := baseN_lt (fun i : Fin m => j i.succ)
    have hk := baseN_lt (fun i : Fin m => k i.succ)
    simp only [baseN]
    constructor
    · intro h
      by_cases h0 : (j 0).1 < (k 0).1
      · exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), h0⟩
      · have heq0 : j 0 = k 0 := by
          apply Fin.ext
          by_contra hne
          have hgt : (k 0).1 < (j 0).1 := by omega
          have hge : ((k 0).1 + 1) * N ^ m ≤ (j 0).1 * N ^ m := Nat.mul_le_mul_right _ hgt
          linarith
        have htail : baseN (fun i : Fin m => j i.succ) < baseN (fun i : Fin m => k i.succ) := by
          rw [heq0] at h; omega
        obtain ⟨i₀, hlt, hval⟩ := (baseN_lt_iff _ _).mp htail
        refine ⟨i₀.succ, fun i hi => ?_, hval⟩
        refine Fin.cases (fun _ => heq0) (fun i' hi' => hlt i' (Fin.succ_lt_succ_iff.mp hi')) i hi
    · rintro ⟨i₀, hlt, hval⟩
      refine Fin.cases ?_ ?_ i₀ hlt hval
      · intro _ h0
        have hge : ((j 0).1 + 1) * N ^ m ≤ (k 0).1 * N ^ m := Nat.mul_le_mul_right _ h0
        linarith
      · intro i₀' hlt' hval'
        have heq0 : j 0 = k 0 := hlt' 0 (Fin.succ_pos i₀')
        rw [heq0]
        have htail : baseN (fun i : Fin m => j i.succ) < baseN (fun i : Fin m => k i.succ) :=
          (baseN_lt_iff _ _).mpr ⟨i₀', fun i hi => hlt' i.succ (Fin.succ_lt_succ_iff.mpr hi), hval'⟩
        omega

/-- Closed grid subcube indexed by `k : Fin m → Fin N` in the `N`-subdivision of `Cube m`. -/
private def subcube {m : ℕ} (N : ℕ) (k : Fin m → Fin N) : Set (Cube m) :=
  { x | ∀ i : Fin m, ((k i).1 : ℝ) / N ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (((k i).1 : ℝ) + 1) / N }

private lemma isClosed_subcube {m : ℕ} (N : ℕ) (k : Fin m → Fin N) : IsClosed (subcube N k) := by
  have hEq : subcube N k = ⋂ i : Fin m,
      ({ x : Cube m | ((k i).1 : ℝ) / N ≤ (x i : ℝ) } ∩
       { x : Cube m | (x i : ℝ) ≤ (((k i).1 : ℝ) + 1) / N }) := by
    ext x; simp [subcube]
  rw [hEq]
  refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply i))
  · exact isClosed_le (continuous_subtype_val.comp (continuous_apply i)) continuous_const

private lemma iUnion_subcube_eq_univ {m N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin m → Fin N, subcube N k) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let k : Fin m → Fin N := fun i =>
    ⟨min (N - 1) ⌊(N : ℝ) * (x i : ℝ)⌋₊, by omega⟩
  refine ⟨k, fun i => ?_⟩
  have hx0 : 0 ≤ (x i : ℝ) := (x i).2.1
  have hx1 : (x i : ℝ) ≤ 1 := (x i).2.2
  have hprod0 : 0 ≤ (N : ℝ) * (x i : ℝ) := mul_nonneg (le_of_lt hNpos) hx0
  by_cases hlt : ⌊(N : ℝ) * (x i : ℝ)⌋₊ < N
  · have hki : (k i).1 = ⌊(N : ℝ) * (x i : ℝ)⌋₊ := by dsimp [k]; omega
    rw [hki, div_le_iff₀ hNpos, le_div_iff₀ hNpos]
    constructor
    · calc (⌊(N : ℝ) * (x i : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (x i : ℝ) := Nat.floor_le hprod0
        _ = (x i : ℝ) * (N : ℝ) := mul_comm _ _
    · calc (x i : ℝ) * (N : ℝ) = (N : ℝ) * (x i : ℝ) := mul_comm _ _
        _ ≤ (⌊(N : ℝ) * (x i : ℝ)⌋₊ : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one _)
  · have hki : (k i).1 = N - 1 := by dsimp [k]; omega
    have hge : (N : ℝ) ≤ (N : ℝ) * (x i : ℝ) := by
      have : N ≤ ⌊(N : ℝ) * (x i : ℝ)⌋₊ := Nat.le_of_not_lt hlt
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hprod0)
    have hxe1 : (x i : ℝ) = 1 := by nlinarith
    rw [hki, hxe1, div_le_iff₀ hNpos, le_div_iff₀ hNpos]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]; constructor <;> linarith

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hEq : (fun x => (insert a s).inf' (Finset.insert_nonempty a s) (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hs' (fun i => f i x)) := by
        funext x; exact Finset.inf'_insert hs' (fun i => f i x)
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hs0
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- Pasting lemma for two closed subsets of a topological space. -/
lemma continuous_paste_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (fA : C(A, Y)) (fB : C(B, Y))
    (hagree : ∀ x (hxA : x ∈ A) (hxB : x ∈ B), fA ⟨x, hxA⟩ = fB ⟨x, hxB⟩) :
    ∃ f : C(↑(A ∪ B), Y),
      (∀ x (hxA : x ∈ A), f ⟨x, Or.inl hxA⟩ = fA ⟨x, hxA⟩) ∧
      (∀ x (hxB : x ∈ B), f ⟨x, Or.inr hxB⟩ = fB ⟨x, hxB⟩) := by
  classical
  let g : ↑(A ∪ B) → Y := fun x =>
    if hxA : x.1 ∈ A then fA ⟨x.1, hxA⟩
    else fB ⟨x.1, x.2.resolve_left hxA⟩
  have hgA : ∀ x (hxA : x ∈ A), g ⟨x, Or.inl hxA⟩ = fA ⟨x, hxA⟩ := fun x hxA => dif_pos hxA
  have hgB : ∀ x (hxB : x ∈ B), g ⟨x, Or.inr hxB⟩ = fB ⟨x, hxB⟩ := fun x hxB => by
    dsimp only [g]
    by_cases hxA : x ∈ A
    · rw [dif_pos hxA]; exact hagree x hxA hxB
    · exact dif_neg hxA
  have hg_cont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro F hF
    let A' : Set ↑(A ∪ B) := Subtype.val ⁻¹' A
    let B' : Set ↑(A ∪ B) := Subtype.val ⁻¹' B
    have hA' : IsClosed A' := hA.preimage continuous_subtype_val
    have hB' : IsClosed B' := hB.preimage continuous_subtype_val
    have hcov : g ⁻¹' F = (g ⁻¹' F ∩ A') ∪ (g ⁻¹' F ∩ B') := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, A', B']
      exact ⟨fun hx => x.2.imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hcov]
    refine IsClosed.union ?_ ?_
    · have h1 : g ⁻¹' F ∩ A' = Subtype.val ⁻¹' (Subtype.val '' (fA ⁻¹' F)) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, A']
        constructor
        · rintro ⟨hxF, hxA⟩
          refine ⟨⟨x, hxA⟩, ?_, rfl⟩
          simpa only [Set.mem_preimage, hgA x hxA] using hxF
        · rintro ⟨⟨x', hx'A⟩, hx'F, rfl⟩
          exact ⟨by simpa only [hgA x' hx'A] using hx'F, hx'A⟩
      rw [h1]
      exact (hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage fA.continuous)).preimage
        continuous_subtype_val
    · have h2 : g ⁻¹' F ∩ B' = Subtype.val ⁻¹' (Subtype.val '' (fB ⁻¹' F)) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, B']
        constructor
        · rintro ⟨hxF, hxB⟩
          refine ⟨⟨x, hxB⟩, ?_, rfl⟩
          simpa only [Set.mem_preimage, hgB x hxB] using hxF
        · rintro ⟨⟨x', hx'B⟩, hx'F, rfl⟩
          exact ⟨by simpa only [hgB x' hx'B] using hx'F, hx'B⟩
      rw [h2]
      exact (hB.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage fB.continuous)).preimage
        continuous_subtype_val
  exact ⟨⟨g, hg_cont⟩, hgA, hgB⟩

/-- Every continuous map from `I^m` into `skSet (emSimpSet (n + 1)) K` lifts continuously across
`geomRealMap (pathProj n)` to `GeomReal (pathEM n)`. -/
theorem lift_cube_sk (n K m : ℕ) (f : C(Cube m, skSet (emSimpSet (n + 1)) K)) :
    ∃ g : C(Cube m, GeomReal (pathEM n)),
      ∀ x : Cube m, geomRealMap (pathProj n) (g x) = (f x).1 := by
  classical
  -- Step 1: Lebesgue number for the pullback of the local-section open cover.
  have hcov : ∀ x : Cube m, ∃ (W : Set (skSet (emSimpSet (n + 1)) K)),
      IsOpen W ∧ f x ∈ W ∧
      ∃ s : C(W, GeomReal (pathEM n)), ∀ y : W, geomRealMap (pathProj n) (s y) = y.1.1 :=
    fun x => exists_localSection_sk n K (f x)
  choose W hW_open hfxW s hs using hcov
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Cube m))
    (c := fun x : Cube m => f ⁻¹' W x)
    (fun x => (hW_open x).preimage f.continuous)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hfxW x⟩)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hlt : 1 / δ < (N : ℝ) := lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
    rw [div_lt_iff₀ hN_real_pos]
    rw [div_lt_iff₀ hδ_pos] at hlt
    linarith
  -- Step 2: Construct a continuous local lift on every grid subcube `subcube N k`.
  have hlocal : ∀ k : Fin m → Fin N, ∃ L : C(subcube N k, GeomReal (pathEM n)),
      ∀ x : subcube N k, geomRealMap (pathProj n) (L x) = (f x.1).1 := by
    intro k
    let c : Cube m := fun i => ⟨((k i).1 : ℝ) / (N : ℝ),
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_real_pos),
      (div_le_one hN_real_pos).mpr (by exact_mod_cast le_of_lt (k i).2)⟩
    obtain ⟨y, hy⟩ := hleb c (Set.mem_univ c)
    have hsub : subcube N k ⊆ f ⁻¹' W y := by
      intro x hx
      apply hy
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i
      have hxi := hx i
      have hdist : dist (x i) (c i) ≤ (1 : ℝ) / (N : ℝ) := by
        change |(x i : ℝ) - ((k i).1 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ)
        rw [abs_of_nonneg (sub_nonneg.mpr hxi.1)]
        have h1 : (((k i).1 : ℝ) + 1) / (N : ℝ) - ((k i).1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          ring
        linarith
      exact lt_of_le_of_lt hdist hinv_lt
    refine ⟨⟨fun x => s y ⟨f x.1, hsub x.2⟩,
      (s y).continuous.comp (Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _)⟩,
      fun x => hs y ⟨f x.1, hsub x.2⟩⟩
  choose L hL using hlocal
  -- Step 3: Lexicographic induction over `r ≤ N^m` on `S r = ⋃_{baseN k < r} subcube N k`.
  let S (r : ℕ) : Set (Cube m) := ⋃ (k : Fin m → Fin N) (_ : baseN k < r), subcube N k
  have hS_closed : ∀ r : ℕ, IsClosed (S r) := fun r =>
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => isClosed_subcube N k
  have hstep : ∀ r : ℕ, ∃ g : C(S r, GeomReal (pathEM n)),
      ∀ x : S r, geomRealMap (pathProj n) (g x) = (f x.1).1 := by
    intro r
    induction r with
    | zero =>
      have hemp : IsEmpty (S 0) := ⟨fun x => by
        rcases Set.mem_iUnion.mp x.2 with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp hk with ⟨hlt, _⟩
        exact Nat.not_lt_zero _ hlt⟩
      exact ⟨⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩, fun x => isEmptyElim x⟩
    | succ r ih =>
      obtain ⟨gprev, hgprev⟩ := ih
      by_cases hex : ∃ k : Fin m → Fin N, baseN k = r
      · obtain ⟨k, hk⟩ := hex
        have hS_eq : S (r + 1) = S r ∪ subcube N k := by
          ext x; simp only [S, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro ⟨j, hj, hxj⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact Or.inl ⟨j, hlt, hxj⟩
            · have hjk : j = k := by
                have hnot : ¬ baseN j < baseN k ∧ ¬ baseN k < baseN j := by omega
                funext i; by_contra hi
                let bad := Finset.univ.filter (fun t : Fin m => j t ≠ k t)
                have hne_bad : bad.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
                let i₀ := bad.min' hne_bad
                have hi₀_mem : i₀ ∈ bad := Finset.min'_mem bad hne_bad
                have hi₀_ne : j i₀ ≠ k i₀ := (Finset.mem_filter.mp hi₀_mem).2
                have hlt_eq : ∀ t < i₀, j t = k t := fun t ht => by
                  by_contra hne'
                  have := Finset.min'_le bad t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
                  exact not_lt.mpr this ht
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi₀_ne) with hlt' | hgt'
                · exact hnot.1 ((baseN_lt_iff j k).mpr ⟨i₀, hlt_eq, hlt'⟩)
                · exact hnot.2 ((baseN_lt_iff k j).mpr ⟨i₀, fun t ht => (hlt_eq t ht).symm, hgt'⟩)
              exact Or.inr (hjk ▸ hxj)
          · rintro (⟨j, hj, hxj⟩ | hxk)
            · exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
            · exact ⟨k, by omega, hxk⟩
        -- Build continuous lift `gk` on `subcube N k` agreeing with `gprev` on `S r ∩ subcube N k`.
        let Ik : Finset (Fin m) := Finset.univ.filter (fun i => 0 < (k i).1)
        have hgk_exists : ∃ gk : C(subcube N k, GeomReal (pathEM n)),
            (∀ x : subcube N k, geomRealMap (pathProj n) (gk x) = (f x.1).1) ∧
            (∀ x (hxS : x ∈ S r) (hxk : x ∈ subcube N k), gprev ⟨x, hxS⟩ = gk ⟨x, hxk⟩) := by
          by_cases hIk : Ik.Nonempty
          · -- Retract `subcube N k` onto `subcube N k ∩ S r` via `u_i ↦ u_i - min_{j ∈ Ik} (u_j - k_j/N)`.
            let δfun (x : subcube N k) : ℝ :=
              Ik.inf' hIk (fun i => (x.1 i : ℝ) - ((k i).1 : ℝ) / (N : ℝ))
            have hδ_cont : Continuous δfun :=
              continuous_finset_inf' Ik hIk (fun i (x : subcube N k) => (x.1 i : ℝ) - ((k i).1 : ℝ) / (N : ℝ))
                (fun i _ => (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub continuous_const)
            have hδ_nonneg : ∀ x : subcube N k, 0 ≤ δfun x := fun x =>
              (Finset.le_inf'_iff hIk _).mpr fun i _ => sub_nonneg.mpr (x.2 i).1
            have hδ_le : ∀ (x : subcube N k) (i : Fin m), i ∈ Ik →
                δfun x ≤ (x.1 i : ℝ) - ((k i).1 : ℝ) / (N : ℝ) := fun x i hi =>
              Finset.inf'_le (fun j => (x.1 j : ℝ) - ((k j).1 : ℝ) / (N : ℝ)) hi
            let retFun (x : subcube N k) : Cube m := fun i =>
              if hi : i ∈ Ik then
                ⟨(x.1 i : ℝ) - δfun x,
                  le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_real_pos))
                    (by linarith [hδ_le x i hi]),
                  le_trans (sub_le_self _ (hδ_nonneg x)) (x.1 i).2.2⟩
              else x.1 i
            have hret_mem_k : ∀ x : subcube N k, retFun x ∈ subcube N k := fun x i => by
              dsimp only [retFun]
              split_ifs with hi
              · exact ⟨by linarith [hδ_le x i hi], by linarith [hδ_nonneg x, (x.2 i).2]⟩
              · exact x.2 i
            have hret_mem_S : ∀ x : subcube N k, retFun x ∈ S r := fun x => by
              obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hIk
                (fun i => (x.1 i : ℝ) - ((k i).1 : ℝ) / (N : ℝ))
              have hi₀_pos : 0 < (k i₀).1 := (Finset.mem_filter.mp hi₀_mem).2
              let j : Fin m → Fin N := fun i =>
                if i = i₀ then ⟨(k i₀).1 - 1, by omega⟩ else k i
              have hjk_lt : baseN j < r := by
                rw [← hk, baseN_lt_iff]
                refine ⟨i₀, fun i hi => by dsimp [j]; rw [if_neg (ne_of_lt hi)], ?_⟩
                dsimp [j]; rw [if_pos rfl]; dsimp only; omega
              refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjk_lt, fun i => ?_⟩⟩
              by_cases hii : i = i₀
              · subst hii
                have hval : (retFun x i : ℝ) = ((k i).1 : ℝ) / (N : ℝ) := by
                  dsimp only [retFun]; rw [dif_pos hi₀_mem]; dsimp only [δfun]
                  rw [hi₀_eq]; ring
                have hji : (j i).1 = (k i).1 - 1 := by dsimp [j]; rw [if_pos rfl]
                rw [hval, hji]
                have hcast : (((k i).1 - 1 : ℕ) : ℝ) = ((k i).1 : ℝ) - 1 := by
                  rw [Nat.cast_sub hi₀_pos, Nat.cast_one]
                rw [hcast]
                constructor
                · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_real_pos)
                · exact le_of_eq (by ring)
              · have hji : j i = k i := by dsimp [j]; rw [if_neg hii]
                rw [hji]; exact hret_mem_k x i
            have hret_eq_self : ∀ (x : subcube N k), x.1 ∈ S r → retFun x = x.1 := fun x hxS => by
              rcases Set.mem_iUnion.mp hxS with ⟨j, hj⟩
              rcases Set.mem_iUnion.mp hj with ⟨hjr, hxj⟩
              rw [← hk, baseN_lt_iff] at hjr
              obtain ⟨i₀, _, hi₀_lt⟩ := hjr
              have hi₀_mem : i₀ ∈ Ik := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              have hle1 : ((j i₀).1 : ℝ) + 1 ≤ ((k i₀).1 : ℝ) := by exact_mod_cast hi₀_lt
              have hxe : (x.1 i₀ : ℝ) = ((k i₀).1 : ℝ) / (N : ℝ) := by
                have h1 := (x.2 i₀).1
                have h2 := (hxj i₀).2
                have h3 : (((j i₀).1 : ℝ) + 1) / (N : ℝ) ≤ ((k i₀).1 : ℝ) / (N : ℝ) :=
                  div_le_div_of_nonneg_right hle1 (le_of_lt hN_real_pos)
                linarith
              have hδ0 : δfun x = 0 := by
                apply le_antisymm _ (hδ_nonneg x)
                calc δfun x ≤ (x.1 i₀ : ℝ) - ((k i₀).1 : ℝ) / (N : ℝ) := hδ_le x i₀ hi₀_mem
                  _ = 0 := by rw [hxe]; ring
              funext i
              dsimp only [retFun]
              split_ifs with hi
              · apply Subtype.ext; dsimp only; rw [hδ0, sub_zero]
              · rfl
            have hret_cont : Continuous retFun := by
              refine continuous_pi fun i => ?_
              dsimp only [retFun]
              split_ifs with hi
              · exact Continuous.subtype_mk
                  ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub hδ_cont) _
              · exact (continuous_apply i).comp continuous_subtype_val
            -- Compactness of `L k '' Set.univ` puts `L k` into some `skSet (pathEM n) M`.
            haveI : CompactSpace (subcube N k) :=
              isCompact_iff_compactSpace.mp (isClosed_subcube N k).isCompact
            obtain ⟨M, hM⟩ := geomReal_compact_subset_skSet (pathEM n) (L k '' Set.univ)
              (isCompact_univ.image (L k).continuous)
            have hL_sk : ∀ x : subcube N k, L k x ∈ skSet (pathEM n) M :=
              fun x => hM ⟨x, Set.mem_univ x, rfl⟩
            let retK : C(subcube N k, subcube N k) := ⟨fun x => ⟨retFun x, hret_mem_k x⟩,
              hret_cont.subtype_mk _⟩
            let retS : C(subcube N k, S r) := ⟨fun x => ⟨retFun x, hret_mem_S x⟩,
              hret_cont.subtype_mk _⟩
            let Lsk : C(subcube N k, skSet (pathEM n) M) := ⟨fun x => ⟨L k x, hL_sk x⟩,
              (L k).continuous.subtype_mk _⟩
            let gk : C(subcube N k, GeomReal (pathEM n)) :=
              ⟨fun x => pathAddSk n M (Lsk x, pathAddSk n M (Lsk (retK x), gprev (retS x))),
                (pathAddSk n M).continuous.comp
                  (Lsk.continuous.prod_mk
                    ((pathAddSk n M).continuous.comp
                      ((Lsk.continuous.comp retK.continuous).prod_mk
                        (gprev.continuous.comp retS.continuous))))⟩
            refine ⟨gk, fun x => ?_, fun x hxS hxk => ?_⟩
            · change geomRealMap (pathProj n)
                (pathAddFun n (L k x) (pathAddFun n (L k (retK x)) (gprev (retS x)))) = (f x.1).1
              have hfib : geomRealMap (pathProj n) (pathAddFun n (L k (retK x)) (gprev (retS x))) =
                  emBasePt (n + 1) := by
                apply pathProj_pathAddFun_eq_of_eq
                rw [hL k (retK x), hgprev (retS x)]; rfl
              rw [pathAddFun_comm, pathProj_pathAddFun_fiber n _ _ hfib, hL k x]
            · change gprev ⟨x, hxS⟩ =
                pathAddFun n (L k ⟨x, hxk⟩)
                  (pathAddFun n (L k (retK ⟨x, hxk⟩)) (gprev (retS ⟨x, hxk⟩)))
              have hrk : retK ⟨x, hxk⟩ = ⟨x, hxk⟩ := Subtype.ext (hret_eq_self ⟨x, hxk⟩ hxS)
              have hrs : retS ⟨x, hxk⟩ = ⟨x, hxS⟩ := Subtype.ext (hret_eq_self ⟨x, hxk⟩ hxS)
              rw [hrk, hrs, pathAddFun_cancel_left]
          · -- `Ik = ∅` means `k = 0`, so `S r ∩ subcube N k = ∅` (in fact `S r = ∅`).
            refine ⟨L k, hL k, fun x hxS _ => ?_⟩
            exfalso
            rcases Set.mem_iUnion.mp hxS with ⟨j, hj⟩
            rcases Set.mem_iUnion.mp hj with ⟨hjr, _⟩
            rw [← hk, baseN_lt_iff] at hjr
            obtain ⟨i₀, _, hi₀_lt⟩ := hjr
            exact hIk ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        obtain ⟨gk, hgk_lift, hgk_agree⟩ := hgk_exists
        obtain ⟨gnext, hgA, hgB⟩ := continuous_paste_closed (hS_closed r) (isClosed_subcube N k)
          gprev gk hgk_agree
        let e : S (r + 1) ≃ₜ ↑(S r ∪ subcube N k) := Homeomorph.setCongr hS_eq
        refine ⟨gnext.comp (e : C(S (r + 1), ↑(S r ∪ subcube N k))), fun x => ?_⟩
        rcases (Set.ext_iff.mp hS_eq x.1).mp x.2 with hxS | hxk
        · have he : e x = ⟨x.1, Or.inl hxS⟩ := rfl
          change geomRealMap (pathProj n) (gnext (e x)) = (f x.1).1
          rw [he, hgA x.1 hxS, hgprev ⟨x.1, hxS⟩]
        · have he : e x = ⟨x.1, Or.inr hxk⟩ := rfl
          change geomRealMap (pathProj n) (gnext (e x)) = (f x.1).1
          rw [he, hgB x.1 hxk, hgk_lift ⟨x.1, hxk⟩]
      · -- No `k` has `baseN k = r`, so `S (r + 1) = S r`.
        have hS_eq : S (r + 1) = S r := by
          ext x; simp only [S, Set.mem_iUnion]
          constructor
          · rintro ⟨j, hj, hxj⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact ⟨j, hlt, hxj⟩
            · exact absurd ⟨j, heq⟩ hex
          · rintro ⟨j, hj, hxj⟩
            exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
        let e : S (r + 1) ≃ₜ S r := Homeomorph.setCongr hS_eq
        exact ⟨gprev.comp (e : C(S (r + 1), S r)), fun x => hgprev (e x)⟩
  -- Step 4: Evaluate at `r = N ^ m`, where `S (N ^ m) = Set.univ`.
  obtain ⟨gall, hgall⟩ := hstep (N ^ m)
  have hSuniv : S (N ^ m) = Set.univ := by
    rw [← iUnion_subcube_eq_univ (m := m) hN_pos]
    ext x; simp only [S, Set.mem_iUnion]
    exact ⟨fun ⟨k, _, hxk⟩ => ⟨k, hxk⟩, fun ⟨k, hxk⟩ => ⟨k, baseN_lt k, hxk⟩⟩
  refine ⟨⟨fun x => gall ⟨x, hSuniv.symm ▸ Set.mem_univ x⟩,
    gall.continuous.comp (Continuous.subtype_mk continuous_id _)⟩,
    fun x => hgall ⟨x, hSuniv.symm ▸ Set.mem_univ x⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift
