import HopfInvariantOne.Specs.CupCommAux
import Mathlib.Algebra.CharP.Two
import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# Shared reverse-prism operators for cup-product commutativity

Hatcher, *Algebraic Topology*, §3.2, Theorem 3.11. These constructions are the
common input for the split of card `M3E2`: the dual reverse-prism operator `H`
and the two degree blocks of the cochain-homotopy identity `δH + Hδ = ρ* + id`.
-/

namespace HopfInvariantOne.Specs.ReversePrism

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupCommAux

/-- Coordinate access on `StdSimplex (n+1)`, indexed by `Fin (n+2)`. -/
noncomputable def coord {n : ℕ} (t : StdSimplex (n + 1)) (j : Fin (n + 2)) : NNReal :=
  t.1 j

/-! ### Barycentric coordinates of the reverse prism -/

/-- Coordinate `m` of the `k`-th reverse-prism simplex `Δ^{n+1} → Δ^n`.

The simplex is `[v₀,…,vₖ, wₙ,…,wₖ]`. Vertex `vₘ` contributes only for `m ≤ k`,
and vertex `wₘ` contributes only for `m ≥ k`. -/
noncomputable def revPrismCoord {n : ℕ} (k : Fin (n + 1)) (t : StdSimplex (n + 1))
    (m : Fin (n + 1)) : NNReal :=
  if hlt : m.1 < k.1 then
    coord t ⟨m.1, Nat.lt_succ_of_lt m.2⟩
  else if heq : m.1 = k.1 then
    coord t ⟨k.1, Nat.lt_succ_of_lt k.2⟩ + coord t (Fin.last (n + 1))
  else
    coord t ⟨n + k.1 + 1 - m.1, by
      have hm : m.1 ≤ n := Nat.lt_succ_iff.mp m.2
      have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
      have hgt : k.1 < m.1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq)
      omega⟩

lemma revPrismCoord_of_lt {n : ℕ} {k : Fin (n + 1)} {m : Fin (n + 1)}
    (h : m.1 < k.1) (t : StdSimplex (n + 1)) :
    revPrismCoord k t m = coord t ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := by
  simp [revPrismCoord, h]

lemma revPrismCoord_of_eq {n : ℕ} {k : Fin (n + 1)} {m : Fin (n + 1)}
    (h : m.1 = k.1) (t : StdSimplex (n + 1)) :
    revPrismCoord k t m =
      coord t ⟨k.1, Nat.lt_succ_of_lt k.2⟩ + coord t (Fin.last (n + 1)) := by
  have hnot : ¬ m.1 < k.1 := by omega
  simp [revPrismCoord, hnot, h]

lemma revPrismCoord_of_gt {n : ℕ} {k : Fin (n + 1)} {m : Fin (n + 1)}
    (h : k.1 < m.1) (t : StdSimplex (n + 1)) :
    revPrismCoord k t m =
      coord t ⟨n + k.1 + 1 - m.1, by
        have _hm : m.1 ≤ n := Nat.le_of_lt_succ m.2
        have _hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
        omega⟩ := by
  have hnotlt : ¬ m.1 < k.1 := Nat.not_lt.mpr (Nat.le_of_lt h)
  have hne : ¬ m.1 = k.1 := Nat.ne_of_gt h
  simp [revPrismCoord, hnotlt, hne]

lemma coord_sum {n : ℕ} (t : StdSimplex (n + 1)) :
    ∑ j : Fin (n + 2), coord t j = 1 := by
  change ∑ j : Fin (n + 2), t.1 j = 1
  exact t.2

lemma revPrismCoord_sum {n : ℕ} (k : Fin (n + 1)) (t : StdSimplex (n + 1)) :
    ∑ m : Fin (n + 1), revPrismCoord k t m = 1 := by
  let f : Fin (n + 1) → NNReal := fun m => revPrismCoord k t m
  have hsplit :
      ∑ m : Fin (n + 1), f m =
        (∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => m.1 < k.1), f m) +
        f k +
        (∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => k.1 < m.1), f m) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun m : Fin (n + 1) => m.1 < k.1)]
    have hrest :
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => ¬ m.1 < k.1), f m =
          f k + ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => k.1 < m.1), f m := by
      have hunion :
          Finset.univ.filter (fun m : Fin (n + 1) => ¬ m.1 < k.1) =
            insert k (Finset.univ.filter (fun m : Fin (n + 1) => k.1 < m.1)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases heq : m = k
          · exact Or.inl heq
          · refine Or.inr ?_
            have : m.1 ≠ k.1 := fun hv => heq (Fin.ext hv)
            omega
        · rintro (rfl | h)
          · exact Nat.not_lt.mpr le_rfl
          · exact Nat.not_lt.mpr (Nat.le_of_lt h)
      have hnotmem : k ∉ Finset.univ.filter (fun m : Fin (n + 1) => k.1 < m.1) := by
        simp
      rw [hunion, Finset.sum_insert hnotmem]
    rw [hrest]
    ac_rfl
  have hlt :
      ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => m.1 < k.1), f m =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1), coord t j := by
    refine Finset.sum_bij
      (fun m _ => (⟨m.1, Nat.lt_succ_of_lt m.2⟩ : Fin (n + 2))) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
    · intro m₁ _ m₂ _ h
      apply Fin.ext
      simpa using congrArg Fin.val h
    · intro j hj
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hkle : k.1 ≤ n := Nat.le_of_lt_succ k.2
      refine ⟨⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hjlt) hkle)⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
      · rfl
    · intro m hm
      exact revPrismCoord_of_lt (Finset.mem_filter.mp hm).2 t
  have heq : f k =
      coord t ⟨k.1, Nat.lt_succ_of_lt k.2⟩ + coord t (Fin.last (n + 1)) :=
    revPrismCoord_of_eq (m := k) rfl t
  have hgt :
      ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => k.1 < m.1), f m =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1 ∧ j.1 < n + 1),
          coord t j := by
    refine Finset.sum_bij
      (fun m hm =>
        (⟨n + k.1 + 1 - m.1, by
          have hmle : m.1 ≤ n := Nat.lt_succ_iff.mp m.2
          have hkle : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
          have hmk : k.1 < m.1 := (Finset.mem_filter.mp hm).2
          omega⟩ : Fin (n + 2)))
      ?_ ?_ ?_ ?_
    · intro m hm
      have hmk : k.1 < m.1 := (Finset.mem_filter.mp hm).2
      have hmle : m.1 ≤ n := Nat.le_of_lt_succ m.2
      have hkle : k.1 ≤ n := Nat.le_of_lt_succ k.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      constructor
      · change k.1 < n + k.1 + 1 - m.1
        omega
      · change n + k.1 + 1 - m.1 < n + 1
        omega
    · intro m₁ hm₁ m₂ hm₂ heq'
      have hmk₁ : k.1 < m₁.1 := (Finset.mem_filter.mp hm₁).2
      have hmk₂ : k.1 < m₂.1 := (Finset.mem_filter.mp hm₂).2
      have hm₁le : m₁.1 ≤ n := Nat.le_of_lt_succ m₁.2
      have hm₂le : m₂.1 ≤ n := Nat.le_of_lt_succ m₂.2
      have hkle : k.1 ≤ n := Nat.le_of_lt_succ k.2
      apply Fin.ext
      have hval : n + k.1 + 1 - m₁.1 = n + k.1 + 1 - m₂.1 := by
        simpa using congrArg Fin.val heq'
      omega
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hkle : k.1 ≤ n := Nat.le_of_lt_succ k.2
      have hjle : j.1 ≤ n := Nat.le_of_lt_succ hj'.2
      refine ⟨⟨n + k.1 + 1 - j.1, by omega⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change k.1 < n + k.1 + 1 - j.1
        omega
      · apply Fin.ext
        change n + k.1 + 1 - (n + k.1 + 1 - j.1) = j.1
        omega
    · intro m hm
      exact revPrismCoord_of_gt (Finset.mem_filter.mp hm).2 t
  have hblockk :
      coord t ⟨k.1, Nat.lt_succ_of_lt k.2⟩ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1), coord t j := by
    have hset :
        Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1) =
          {⟨k.1, Nat.lt_succ_of_lt k.2⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Fin.ext h
      · intro h; subst h; rfl
    rw [hset, Finset.sum_singleton]
  have hblocklast :
      coord t (Fin.last (n + 1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 = n + 1), coord t j := by
    have hset :
        Finset.univ.filter (fun j : Fin (n + 2) => j.1 = n + 1) =
          {Fin.last (n + 1)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Fin.ext (by simpa [Fin.val_last] using h)
      · intro h; subst h; simp [Fin.val_last]
    rw [hset, Finset.sum_singleton]
  have hcover :
      (Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1) ∪
        Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1) ∪
        Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1 ∧ j.1 < n + 1) ∪
        Finset.univ.filter (fun j : Fin (n + 2) => j.1 = n + 1)) =
        (Finset.univ : Finset (Fin (n + 2))) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : j.1 ≤ n + 1 := Nat.lt_succ_iff.mp j.2
    omega
  have hdisj01 :
      Disjoint (Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1))
        (Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := (Finset.mem_filter.mp hj1).2
    have := (Finset.mem_filter.mp hj2).2
    omega
  have hdisj012 :
      Disjoint
        (Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1) ∪
          Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1))
        (Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1 ∧ j.1 < n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have h2 := (Finset.mem_filter.mp hj2).2
    rcases Finset.mem_union.mp hj1 with h | h
    · have := (Finset.mem_filter.mp h).2; omega
    · have := (Finset.mem_filter.mp h).2; omega
  have hdisj0123 :
      Disjoint
        (Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1) ∪
          Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1) ∪
          Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1 ∧ j.1 < n + 1))
        (Finset.univ.filter (fun j : Fin (n + 2) => j.1 = n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have h2 := (Finset.mem_filter.mp hj2).2
    have hkle : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    rcases Finset.mem_union.mp hj1 with h | h
    · rcases Finset.mem_union.mp h with h' | h'
      · have := (Finset.mem_filter.mp h').2; omega
      · have := (Finset.mem_filter.mp h').2; omega
    · have := (Finset.mem_filter.mp h).2; omega
  calc
    ∑ m : Fin (n + 1), revPrismCoord k t m
        = (∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => m.1 < k.1), f m) +
            f k +
            (∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => k.1 < m.1), f m) := hsplit
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1), coord t j) +
          (coord t ⟨k.1, Nat.lt_succ_of_lt k.2⟩ + coord t (Fin.last (n + 1))) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1 ∧ j.1 < n + 1),
            coord t j) := by
          rw [hlt, heq, hgt]
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 < k.1), coord t j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 = k.1), coord t j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1 ∧ j.1 < n + 1),
            coord t j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.1 = n + 1), coord t j) := by
          rw [hblockk, hblocklast]; ac_rfl
    _ = ∑ j : Fin (n + 2), coord t j := by
          rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012,
            ← Finset.sum_union hdisj0123, hcover]
    _ = 1 := coord_sum t

lemma continuous_coord {n : ℕ} (j : Fin (n + 2)) :
    Continuous fun t : StdSimplex (n + 1) => coord t j :=
  (continuous_apply j).comp continuous_subtype_val

lemma continuous_revPrismCoord {n : ℕ} (k : Fin (n + 1)) (m : Fin (n + 1)) :
    Continuous fun t : StdSimplex (n + 1) => revPrismCoord k t m := by
  by_cases hlt : m.1 < k.1
  · have : (fun t : StdSimplex (n + 1) => revPrismCoord k t m) =
        fun t => coord t ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := by
      funext t; exact revPrismCoord_of_lt hlt t
    rw [this]
    exact continuous_coord _
  · by_cases heq : m.1 = k.1
    · have : (fun t : StdSimplex (n + 1) => revPrismCoord k t m) =
          fun t =>
            coord t ⟨k.1, Nat.lt_succ_of_lt k.2⟩ + coord t (Fin.last (n + 1)) := by
        funext t; exact revPrismCoord_of_eq heq t
      rw [this]
      exact (continuous_coord _).add (continuous_coord _)
    · have hgt : k.1 < m.1 := by omega
      have : (fun t : StdSimplex (n + 1) => revPrismCoord k t m) =
          fun t => coord t ⟨n + k.1 + 1 - m.1, by
            have hm : m.1 ≤ n := Nat.lt_succ_iff.mp m.2
            have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
            omega⟩ := by
        funext t; exact revPrismCoord_of_gt hgt t
      rw [this]
      exact continuous_coord _

/-- The `k`-th reverse-prism affine map `Δ^{n+1} → Δ^n`. -/
noncomputable def revPrismFun {n : ℕ} (k : Fin (n + 1)) (t : StdSimplex (n + 1)) :
    StdSimplex n :=
  ⟨fun m => revPrismCoord k t m, by
    change ∑ m : Fin (n + 1), revPrismCoord k t m = 1
    exact revPrismCoord_sum k t⟩

lemma continuous_revPrismFun {n : ℕ} (k : Fin (n + 1)) :
    Continuous (revPrismFun k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro m
  exact continuous_revPrismCoord k m

/-- Continuous reverse-prism map `Δ^{n+1} → Δ^n` (Hatcher §3.2, Thm 3.11). -/
noncomputable def revPrismMap {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), StdSimplex n) :=
  ⟨revPrismFun k, continuous_revPrismFun k⟩

/-! ### Dual reverse-prism operator -/

/-- Dual reverse-prism operator `Hⁿ : Cⁿ⁺¹(X; ℤ₂) → Cⁿ(X; ℤ₂)`. -/
noncomputable def reversePrismOp {X : Type} [TopologicalSpace X] (n : ℕ) :
    SingCochain X (n + 1) →ₗ[ZMod 2] SingCochain X n where
  toFun φ σ := ∑ k : Fin (n + 1), φ (σ.comp (revPrismMap k))
  map_add' φ ψ := by
    ext σ
    simp [Finset.sum_add_distrib]
  map_smul' r φ := by
    ext σ
    simp [Finset.mul_sum]

/-- Degree-1 block of the reverse-prism cochain homotopy (Hatcher §3.2, Thm 3.11). -/
def DegreeOneReverseHomotopy : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (φ : SingCochain X 1),
    reverseCochain 1 φ + φ =
      coboundary X 0 (reversePrismOp 0 φ) + reversePrismOp 1 (coboundary X 1 φ)

/-- Higher-degree block of the reverse-prism cochain homotopy (Hatcher §3.2, Thm 3.11). -/
def HigherReverseHomotopy : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (φ : SingCochain X (n + 2)),
    reverseCochain (n + 2) φ + φ =
      coboundary X (n + 1) (reversePrismOp (n + 1) φ) +
        reversePrismOp (n + 2) (coboundary X (n + 2) φ)

end HopfInvariantOne.Specs.ReversePrism
