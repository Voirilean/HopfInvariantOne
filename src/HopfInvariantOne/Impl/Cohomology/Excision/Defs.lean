import HopfInvariantOne.Specs.CohomologyBundles
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace HopfInvariantOne.Impl.Cohomology.Excision

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

universe u v w

/-- Mod 2 singular `n`-chains `C_n(X; ℤ₂) = ℤ₂[Sing_n(X)]`. -/
abbrev SingChain (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  SingSimplex X n →₀ ZMod 2

/-- Pushforward of mod 2 singular chains along a continuous map `f : X → Y`. -/
noncomputable def mapChain {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : SingChain X n →ₗ[ZMod 2] SingChain Y n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun σ => f.comp σ)

@[simp]
theorem mapChain_single {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : SingSimplex X n) (r : ZMod 2) :
    mapChain f n (Finsupp.single σ r) = Finsupp.single (f.comp σ) r := by
  simp [mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem mapChain_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (c : SingChain X n) :
    mapChain g n (mapChain f n c) = mapChain (g.comp f) n c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r => simp [ContinuousMap.comp_assoc]

theorem mapChain_id {X : Type u} [TopologicalSpace X] (n : ℕ) (c : SingChain X n) :
    mapChain (ContinuousMap.id X) n c = c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r => simp

/-- Mod 2 singular boundary operator `∂_n : C_{n+1}(X; ℤ₂) → C_n(X; ℤ₂)`. -/
noncomputable def boundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ZMod 2] SingChain X n :=
  Finsupp.linearCombination (ZMod 2)
    (fun σ : SingSimplex X (n + 1) =>
      ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2))

@[simp]
theorem boundary_single {X : Type u} [TopologicalSpace X] (n : ℕ)
    (σ : SingSimplex X (n + 1)) :
    boundary X n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2) := by
  simp [boundary]

theorem mapChain_boundary {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingChain X (n + 1)) :
    mapChain f n (boundary X n c) = boundary Y n (mapChain f (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp [boundary_single, map_sum, ContinuousMap.comp_assoc]

theorem boundary_comp_boundary (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : SingChain X (n + 2)) :
    boundary X n (boundary X (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul]
      suffices h : boundary X n (boundary X (n + 1) (Finsupp.single σ 1)) = 0 by
        rw [h, smul_zero]
      simp only [boundary_single, map_sum]
      have hsplit :
          (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
            Finsupp.single ((σ.comp (faceMap j)).comp (faceMap i)) (1 : ZMod 2)) =
          ∑ p : Fin (n + 3) × Fin (n + 2),
            Finsupp.single (σ.comp ((faceMap p.1).comp (faceMap p.2))) (1 : ZMod 2) := by
        rw [Fintype.sum_prod_type]
        rfl
      rw [hsplit]
      let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
        Finset.univ.filter (fun p => p.2.1 < p.1.1)
      let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
        Finset.univ.filter (fun p => ¬ p.2.1 < p.1.1)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)]
      have heq :
          (∑ p ∈ S₁, Finsupp.single (σ.comp ((faceMap p.1).comp (faceMap p.2))) (1 : ZMod 2)) =
          (∑ p ∈ S₂, Finsupp.single (σ.comp ((faceMap p.1).comp (faceMap p.2))) (1 : ZMod 2)) := by
        refine Finset.sum_bij
          (fun p hp => (p.2.castSucc, p.1.pred (by
            intro h0
            have hlt := (Finset.mem_filter.mp hp).2
            rw [h0] at hlt
            simp at hlt)))
          ?_ ?_ ?_ ?_
        · intro p hp
          have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Fin.coe_castSucc, Fin.coe_pred]
          omega
        · intro p₁ hp₁ p₂ hp₂ heq_pair
          have h1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
          rcases Prod.mk.inj heq_pair with ⟨ha, hb⟩
          ext
          · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by
              simpa [Fin.coe_pred] using congrArg Fin.val hb
            omega
          · simpa [Fin.coe_castSucc] using congrArg Fin.val ha
        · intro q hq
          have hge : q.1.1 ≤ q.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Fin.val_succ]
            omega
          · ext <;> simp
        · intro p hp
          have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
          have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
          let j : Fin (n + 2) := p.1.pred hpne
          have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
          have hij : p.2 ≤ j := by
            show p.2.1 ≤ p.1.1 - 1
            omega
          have hface := faceMap_comp_faceMap hij
          rw [hj] at hface
          rw [hface]
      rw [heq]
      ext τ
      simp only [Finsupp.add_apply, Finsupp.zero_apply]
      exact CharTwo.add_self_eq_zero _

/-- The `i`-th standard vertex of `StdSimplex n`. -/
noncomputable def stdVertex (n : ℕ) (i : Fin (n + 1)) : StdSimplex n :=
  ⟨fun j : Fin (n + 1) => if j = i then 1 else 0, by
    change ∑ j : Fin (n + 1), (if j = i then (1 : NNReal) else 0) = 1
    simp⟩

/-- The barycenter of `StdSimplex n`, with all coordinates equal to `(n + 1)⁻¹`. -/
noncomputable def barycenter (n : ℕ) : StdSimplex n :=
  ⟨fun _ : Fin (n + 1) => ((n + 1 : ℕ) : NNReal)⁻¹, by
    change ∑ _ : Fin (n + 1), ((n + 1 : ℕ) : NNReal)⁻¹ = 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩

/-- Affine singular `n`-simplex in `StdSimplex m` determined by `n + 1` vertices. -/
noncomputable def affineSimplex {n m : ℕ} (v : Fin (n + 1) → StdSimplex m) :
    SingSimplex (StdSimplex m) n where
  toFun t := ⟨fun j => ∑ i : Fin (n + 1), t.1 i * (v i).1 j, by
    change ∑ j : Fin (m + 1), ∑ i : Fin (n + 1), t.1 i * (v i).1 j = 1
    rw [Finset.sum_comm]
    have hsum : ∀ i : Fin (n + 1),
        ∑ j : Fin (m + 1), t.1 i * (v i).1 j = t.1 i := by
      intro i
      rw [← Finset.mul_sum]
      have hv : ∑ j : Fin (m + 1), (v i).1 j = 1 := (v i).2
      rw [hv, mul_one]
    simp_rw [hsum]
    exact t.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => ?_
    refine continuous_finset_sum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

/-- Vertex-tuple representation of the universal barycentric subdivision of `Δ^n` over `ℤ₂`. -/
noncomputable def barySubdivVertices :
    ∀ n : ℕ, (Fin (n + 1) → StdSimplex n) →₀ ZMod 2
  | 0 => Finsupp.single (stdVertex 0) 1
  | n + 1 =>
      ∑ i : Fin (n + 2),
        Finsupp.mapDomain
          (fun v : Fin (n + 1) → StdSimplex n =>
            Fin.cons (barycenter (n + 1)) (fun j => faceMap i (v j)))
          (barySubdivVertices n)

/-- Universal barycentric subdivision `S_n(id_{Δ^n}) ∈ C_n(Δ^n; ℤ₂)`. -/
noncomputable def barySubdiv (n : ℕ) : SingChain (StdSimplex n) n :=
  Finsupp.mapDomain affineSimplex (barySubdivVertices n)

/-- Natural subdivision operator `S_n : C_n(X; ℤ₂) → C_n(X; ℤ₂)` induced by a universal family `S`. -/
noncomputable def subdivOp (S : ∀ n : ℕ, SingChain (StdSimplex n) n)
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X n :=
  Finsupp.linearCombination (ZMod 2) (fun σ : SingSimplex X n => mapChain σ n (S n))

/-- `k`-fold iterated universal subdivision `S^k(id_{Δ^n}) ∈ C_n(Δ^n; ℤ₂)`. -/
noncomputable def subdivIter (S : ∀ n : ℕ, SingChain (StdSimplex n) n)
    (n : ℕ) : ℕ → SingChain (StdSimplex n) n
  | 0 => Finsupp.single (ContinuousMap.id (StdSimplex n)) 1
  | k + 1 => subdivOp S (StdSimplex n) n (subdivIter S n k)

end HopfInvariantOne.Impl.Cohomology.Excision
