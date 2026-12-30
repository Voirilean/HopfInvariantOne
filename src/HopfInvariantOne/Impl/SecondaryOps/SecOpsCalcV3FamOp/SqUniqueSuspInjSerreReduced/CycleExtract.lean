import Mathlib.Topology.Connected.PathConnected
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Relative Mod-2 Cycle Extraction

For a path-connected space `B` with basepoint `b₁`:
1. `RelSingCohomology B {b₁} 0` is trivial (`relCohomology_zero_eq_zero`), so any nonzero class
   must have degree `q = m + 1`.
2. For any nonzero `z ∈ H^{m+1}(B, {b₁}; ℤ₂)` represented by a relative cocycle `φ`, linear
   duality over `ZMod 2` yields a finite set `S : Finset (SingSimplex B (m + 1))` of singular
   `(m+1)`-simplices forming a relative mod-2 cycle on which `φ` evaluates to `1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

open Classical
open HopfInvariantOne.Specs.SingularCohomology

/-- The unique point of `StdSimplex 0`. -/
noncomputable def stdSimplex0Pt : StdSimplex 0 :=
  ⟨fun _ => 1, by
    simp only [SimplexCategory.toTopObj, Set.mem_setOf_eq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Fintype.card_fin 1⟩

lemma stdSimplex0_eq (t : StdSimplex 0) : t = stdSimplex0Pt := by
  apply Subtype.ext
  funext i
  fin_cases i
  have h : ∑ j : Fin 1, t.1 j = 1 := t.2
  rw [Fin.sum_univ_one] at h
  exact h

/-- Build a singular 1-simplex from a path `p : Path x y` with `d₀ = y` and `d₁ = x`. -/
noncomputable def pathToSimplex1 {B : Type} [TopologicalSpace B] {x y : B} (p : Path x y) :
    SingSimplex B 1 where
  toFun t := p ⟨(t.1 (1 : Fin 2) : ℝ), ⟨(t.1 (1 : Fin 2)).2, by
    have hsum : (t.1 (0 : Fin 2) : ℝ) + (t.1 (1 : Fin 2) : ℝ) = 1 := by
      have h : ∑ i : Fin 2, t.1 i = 1 := t.2
      rw [Fin.sum_univ_two] at h
      exact_mod_cast h
    have h0 : (0 : ℝ) ≤ (t.1 (0 : Fin 2) : ℝ) := (t.1 (0 : Fin 2)).2
    linarith⟩⟩
  continuous_toFun := by
    refine p.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    exact NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)

private lemma toTop_faceMap_coord {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n)
    (j : Fin (n + 2)) :
    ((faceMap i t).1 j : ℝ) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), (t.1 a : ℝ) := by
  have h : (faceMap i t).1 j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), t.1 a := by
    change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
    simp only [SimplexCategory.toTopMap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h2 h1 h3
    · rfl
    · exact absurd h2 h1
    · exact absurd h3 h2
    · rfl
  exact_mod_cast h

lemma pathToSimplex1_face0 {B : Type} [TopologicalSpace B] {x y : B} (p : Path x y) :
    (pathToSimplex1 p).comp (faceMap (0 : Fin 2)) = ContinuousMap.const (StdSimplex 0) y := by
  ext t
  have ht : t = stdSimplex0Pt := stdSimplex0_eq t
  subst ht
  have h1 : ((faceMap (0 : Fin 2) stdSimplex0Pt).1 (1 : Fin 2) : ℝ) = 1 := by
    rw [toTop_faceMap_coord]
    have hfilt : Finset.univ.filter (fun a : Fin 1 => (0 : Fin 2).succAbove a = (1 : Fin 2)) = {0} := by
      ext a; fin_cases a; simp [Fin.succAbove]
    rw [hfilt, Finset.sum_singleton]
    rfl
  change p ⟨_, _⟩ = y
  rw [show (⟨((faceMap (0 : Fin 2) stdSimplex0Pt).1 (1 : Fin 2) : ℝ), _⟩ : unitInterval) = 1 from
    Subtype.ext h1]
  exact p.target

lemma pathToSimplex1_face1 {B : Type} [TopologicalSpace B] {x y : B} (p : Path x y) :
    (pathToSimplex1 p).comp (faceMap (1 : Fin 2)) = ContinuousMap.const (StdSimplex 0) x := by
  ext t
  have ht : t = stdSimplex0Pt := stdSimplex0_eq t
  subst ht
  have h1 : ((faceMap (1 : Fin 2) stdSimplex0Pt).1 (1 : Fin 2) : ℝ) = 0 := by
    rw [toTop_faceMap_coord]
    have hfilt : Finset.univ.filter (fun a : Fin 1 => (1 : Fin 2).succAbove a = (1 : Fin 2)) = ∅ := by
      ext a; fin_cases a; simp [Fin.succAbove]
    rw [hfilt, Finset.sum_empty]
  change p ⟨_, _⟩ = x
  rw [show (⟨((faceMap (1 : Fin 2) stdSimplex0Pt).1 (1 : Fin 2) : ℝ), _⟩ : unitInterval) = 0 from
    Subtype.ext h1]
  exact p.source

/-- In a path-connected space `B`, `H⁰(B, {b₁}; ℤ₂) = 0`. -/
theorem relCohomology_zero_eq_zero {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    (b₁ : B) (z : RelSingCohomology B {b₁} 0) : z = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  ext σ
  let p : Path b₁ (σ stdSimplex0Pt) := (PathConnectedSpace.joined b₁ (σ stdSimplex0Pt)).somePath
  let τ : SingSimplex B 1 := pathToSimplex1 p
  have hδ : (relCoboundary B {b₁} 0 z.1).1 τ = 0 :=
    congrArg (fun f : RelSingCochain B {b₁} 1 => f.1 τ) z.2
  change ∑ i : Fin 2, z.1.1 (τ.comp (faceMap i)) = 0 at hδ
  rw [Fin.sum_univ_two, pathToSimplex1_face0, pathToSimplex1_face1] at hδ
  have hσ : ContinuousMap.const (StdSimplex 0) (σ stdSimplex0Pt) = σ := by
    ext t; rw [stdSimplex0_eq t]; rfl
  have hb₁ : z.1.1 (ContinuousMap.const (StdSimplex 0) b₁) = 0 := by
    apply z.1.2
    rintro _ ⟨_, rfl⟩
    exact Set.mem_singleton b₁
  rw [hσ, hb₁, add_zero] at hδ
  exact hδ

/-! ### Relative mod-2 chain duality in degree `m + 1` -/

/-- Singular `k`-simplices whose image is not contained in `A`. -/
abbrev NonRelSimplex (B : Type) [TopologicalSpace B] (A : Set B) (k : ℕ) :=
  { σ : SingSimplex B k // ¬ Set.range σ ⊆ A }

/-- Free mod-2 relative chains on simplices not contained in `A`. -/
abbrev FreeRelChain (B : Type) [TopologicalSpace B] (A : Set B) (k : ℕ) :=
  NonRelSimplex B A k →₀ ZMod 2

/-- Evaluate a relative `k`-cochain on a free relative `k`-chain. -/
noncomputable def evalRelCochain {B : Type} [TopologicalSpace B] {A : Set B} {k : ℕ}
    (φ : RelSingCochain B A k) : FreeRelChain B A k →ₗ[ZMod 2] ZMod 2 where
  toFun c := c.sum (fun σ r => r * φ.1 σ.1)
  map_add' c₁ c₂ := Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r c := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- Relative mod-2 boundary operator on free relative chains. -/
noncomputable def freeRelBoundary {B : Type} [TopologicalSpace B] (A : Set B) (m : ℕ) :
    FreeRelChain B A (m + 1) →ₗ[ZMod 2] FreeRelChain B A m :=
  Finsupp.lsum (ZMod 2) fun σ =>
    (LinearMap.id.smulRight
      (∑ i : Fin (m + 2),
        if h : Set.range (σ.1.comp (faceMap i)) ⊆ A then 0
        else Finsupp.single ⟨σ.1.comp (faceMap i), h⟩ (1 : ZMod 2)))

lemma evalRelCochain_coboundary {B : Type} [TopologicalSpace B] {A : Set B} {m : ℕ}
    (ψ : RelSingCochain B A m) (c : FreeRelChain B A (m + 1)) :
    evalRelCochain (relCoboundary B A m ψ) c = evalRelCochain ψ (freeRelBoundary A m c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hsingle σ r =>
    simp only [evalRelCochain, freeRelBoundary, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      Finsupp.sum_single_index, zero_mul, map_smul, map_sum, smul_eq_mul]
    change r * (∑ i : Fin (m + 2), ψ.1 (σ.1.comp (faceMap i))) =
      r * (∑ i : Fin (m + 2),
        (if h : Set.range (σ.1.comp (faceMap i)) ⊆ A then (0 : FreeRelChain B A m)
         else Finsupp.single ⟨σ.1.comp (faceMap i), h⟩ (1 : ZMod 2)).sum
          (fun τ s => s * ψ.1 τ.1))
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Set.range (σ.1.comp (faceMap i)) ⊆ A
    · rw [dif_pos h, ψ.2 _ h]; simp
    · rw [dif_neg h]; simp

/-- A finite set `S` of `(m+1)`-simplices is a relative mod-2 cycle in `(B, A)` if every
non-`A` `m`-simplex appears as a face of `S` an even number of times. -/
def IsRelMod2Cycle {B : Type} [TopologicalSpace B] (A : Set B) {m : ℕ}
    (S : Finset (SingSimplex B (m + 1))) : Prop :=
  ∀ τ : SingSimplex B m, ¬ Set.range τ ⊆ A →
    (∑ σ ∈ S, ∑ i : Fin (m + 2), if σ.comp (faceMap i) = τ then (1 : ZMod 2) else 0) = 0

/-- Given a relative `(m+1)`-cocycle `φ` not in the range of `relCoboundaryToKer`, extract a
finite relative mod-2 cycle `S` on which `φ` sums to `1`. -/
theorem exists_relMod2Cycle_eval_ne_zero {B : Type} [TopologicalSpace B] (A : Set B) (m : ℕ)
    (φ : LinearMap.ker (relCoboundary B A (m + 1)))
    (hφ : φ ∉ LinearMap.range (relCoboundaryToKer B A m)) :
    ∃ S : Finset (SingSimplex B (m + 1)),
      IsRelMod2Cycle A S ∧ (∑ σ ∈ S, φ.1.1 σ) ≠ 0 := by
  have hnot : ∃ c : FreeRelChain B A (m + 1),
      freeRelBoundary A m c = 0 ∧ evalRelCochain φ.1 c ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hker : LinearMap.ker (freeRelBoundary A m) ≤ LinearMap.ker (evalRelCochain φ.1) :=
      fun c hc => hall c hc
    let L₀ : LinearMap.range (freeRelBoundary A m) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => evalRelCochain φ.1 (Classical.choose y.2)
        map_add' := fun y₁ y₂ => by
          have hsub : Classical.choose (y₁ + y₂).2 -
              (Classical.choose y₁.2 + Classical.choose y₂.2) ∈
              LinearMap.ker (freeRelBoundary A m) := by
            rw [LinearMap.mem_ker, map_sub, map_add,
              Classical.choose_spec (y₁ + y₂).2, Classical.choose_spec y₁.2,
              Classical.choose_spec y₂.2]
            exact sub_self _
          have hev := hker hsub
          rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at hev
          exact hev
        map_smul' := fun r y => by
          have hsub : Classical.choose (r • y).2 - r • Classical.choose y.2 ∈
              LinearMap.ker (freeRelBoundary A m) := by
            rw [LinearMap.mem_ker, map_sub, map_smul,
              Classical.choose_spec (r • y).2, Classical.choose_spec y.2]
            exact sub_self _
          have hev := hker hsub
          rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hev
          exact hev }
    obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
    let ψ : RelSingCochain B A m :=
      ⟨fun τ => if h : Set.range τ ⊆ A then 0 else L (Finsupp.single ⟨τ, h⟩ 1), by
        intro τ hτ; simp [hτ]⟩
    have hψ_eval : ∀ c : FreeRelChain B A m, evalRelCochain ψ c = L c := by
      intro c
      induction c using Finsupp.induction_linear with
      | h0 => simp
      | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | hsingle τ r =>
        simp only [evalRelCochain, LinearMap.coe_mk, AddHom.coe_mk,
          Finsupp.sum_single_index, zero_mul, ψ, τ.2, ↓reduceDIte]
        rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hcob : relCoboundaryToKer B A m ψ = φ := by
      apply Subtype.ext; apply Subtype.ext; ext σ
      change (relCoboundary B A m ψ).1 σ = φ.1.1 σ
      by_cases hσ : Set.range σ ⊆ A
      · rw [(relCoboundary B A m ψ).2 σ hσ, φ.1.2 σ hσ]
      · have h1 : (relCoboundary B A m ψ).1 σ =
            evalRelCochain (relCoboundary B A m ψ) (Finsupp.single ⟨σ, hσ⟩ 1) := by
          simp [evalRelCochain]
        rw [h1, evalRelCochain_coboundary, hψ_eval]
        have hmem : freeRelBoundary A m (Finsupp.single ⟨σ, hσ⟩ 1) ∈
            LinearMap.range (freeRelBoundary A m) := ⟨Finsupp.single ⟨σ, hσ⟩ 1, rfl⟩
        have hL_eq : L (freeRelBoundary A m (Finsupp.single ⟨σ, hσ⟩ 1)) =
            L₀ ⟨freeRelBoundary A m (Finsupp.single ⟨σ, hσ⟩ 1), hmem⟩ :=
          LinearMap.congr_fun hL ⟨freeRelBoundary A m (Finsupp.single ⟨σ, hσ⟩ 1), hmem⟩
        rw [hL_eq]
        change evalRelCochain φ.1 (Classical.choose hmem) = φ.1.1 σ
        have hsub : Classical.choose hmem - Finsupp.single ⟨σ, hσ⟩ 1 ∈
            LinearMap.ker (freeRelBoundary A m) := by
          rw [LinearMap.mem_ker, map_sub, Classical.choose_spec hmem, sub_self]
        have hev := hker hsub
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hev
        rw [hev]
        simp [evalRelCochain]
    exact hφ ⟨ψ, hcob⟩
  obtain ⟨c, hc_bdry, hc_eval⟩ := hnot
  let S : Finset (SingSimplex B (m + 1)) := c.support.image Subtype.val
  have hval_one : ∀ x ∈ c.support, c x = 1 := by
    intro x hx
    have hne : c x ≠ 0 := Finsupp.mem_support_iff.mp hx
    generalize hr : c x = r at hne ⊢
    fin_cases r
    · exact absurd rfl hne
    · rfl
  have hinj : Set.InjOn (Subtype.val : NonRelSimplex B A (m + 1) → SingSimplex B (m + 1))
      c.support := fun _ _ _ _ h => Subtype.ext h
  refine ⟨S, ?_, ?_⟩
  · intro τ hτ
    let ψ_τ : RelSingCochain B A m :=
      ⟨fun τ' => if τ' = τ then 1 else 0, by
        intro τ' hτ'
        dsimp only
        split_ifs with heq
        · subst heq; exact absurd hτ' hτ
        · rfl⟩
    have hzero : evalRelCochain (relCoboundary B A m ψ_τ) c = 0 := by
      rw [evalRelCochain_coboundary, hc_bdry, map_zero]
    rw [Finset.sum_image hinj]
    have heq : evalRelCochain (relCoboundary B A m ψ_τ) c =
        ∑ x ∈ c.support, ∑ i : Fin (m + 2), if x.1.comp (faceMap i) = τ then (1 : ZMod 2) else 0 := by
      change ∑ x ∈ c.support, c x * (∑ i : Fin (m + 2), ψ_τ.1 (x.1.comp (faceMap i))) = _
      apply Finset.sum_congr rfl
      intro x hx
      rw [hval_one x hx, one_mul]
    rw [← heq]
    exact hzero
  · rw [Finset.sum_image hinj]
    have heq : evalRelCochain φ.1 c = ∑ x ∈ c.support, φ.1.1 x.1 := by
      change ∑ x ∈ c.support, c x * φ.1.1 x.1 = _
      apply Finset.sum_congr rfl
      intro x hx
      rw [hval_one x hx, one_mul]
    rw [← heq]
    exact hc_eval

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
