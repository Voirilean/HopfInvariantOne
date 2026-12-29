import HopfInvariantOne.Specs.Chapter4V2SecOpsAux

/-!
# Adams §3.6: `RelOf` — minimal cycle relations as cohomology operation identities

For any family `S` of Steenrod squares with `SteenrodSquaresAxioms S`, any compatible
graded left action `α` with `SteenrodActionProps S α`, and any syzygy `d : SyzygyData S α k`,
each minimal cycle `Z_p` satisfies `RelHolds S α (d.Z p) (pairDeg p) (d.hN p)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Rel

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux

private lemma sqMonomial_append (I J : List ℕ) :
    sqMonomial (I ++ J) = sqMonomial I * sqMonomial J := by
  simp [sqMonomial, List.map_append, List.prod_append]

private lemma mul_mem_steenrodDegreePiece {d d' : ℕ} {a b : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece d) (hb : b ∈ steenrodDegreePiece d') :
    a * b ∈ steenrodDegreePiece (d + d') := by
  refine Submodule.span_induction (p := fun x _ => x * b ∈ steenrodDegreePiece (d + d'))
    ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => sqMonomial I * y ∈ steenrodDegreePiece (I.sum + d'))
      ?_ ?_ ?_ ?_ hb
    · rintro y ⟨J, rfl, rfl⟩
      rw [← sqMonomial_append]
      exact Submodule.subset_span ⟨I ++ J, List.sum_append, rfl⟩
    · simp
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [mul_add]
      exact Submodule.add_mem _ hy₁ hy₂
    · intro c y _ hy
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  · simp
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [add_mul]
    exact Submodule.add_mem _ hx₁ hx₂
  · intro c x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (y : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 y) = cohomologyCast (h1.trans h2) y := by
  subst h1
  subst h2
  rfl

private lemma act_cast_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    cohomologyCast (by omega : n + d₁ = n + d₂) (α.act d₁ ⟨a, ha₁⟩ n x) =
      α.act d₂ ⟨a, ha₂⟩ n x := by
  subst hd
  rfl

private lemma act_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  exact (add_left_eq_self (a := α.act d 0 n x)).mp h.symm

private lemma act_sum {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {ι : Type} (s : Finset ι)
    (f : ι → ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d (∑ i ∈ s, f i) n x = ∑ i ∈ s, α.act d (f i) n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [act_zero hα]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, hα.act_add, ih]

private lemma relHolds_of_minimalCycle
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hz : IsMinimalCycle z) :
    RelHolds S α z N hN := by
  intro X _ n x
  have hterm : ∀ r ∈ z.support,
      ∃ hmem : z r * Specs.SteenrodAlgebra.sq (2 ^ r) ∈ steenrodDegreePiece N,
        relTerm S α z N hN n r x = α.act N ⟨z r * Specs.SteenrodAlgebra.sq (2 ^ r), hmem⟩ n x := by
    intro r hr_supp
    have hzr_ne : z r ≠ 0 := Finsupp.mem_support_iff.mp hr_supp
    have hr : 2 ^ r ≤ N := by
      by_contra hgt
      push_neg at hgt
      exact hzr_ne ((hN r).1 hgt)
    have hdeg_eq : (N - 2 ^ r) + 2 ^ r = N := Nat.sub_add_cancel hr
    have hmem_add : z r * Specs.SteenrodAlgebra.sq (2 ^ r) ∈ steenrodDegreePiece ((N - 2 ^ r) + 2 ^ r) :=
      mul_mem_steenrodDegreePiece (hN r).2 (sq_mem_degreePiece (2 ^ r))
    have hmemN : z r * Specs.SteenrodAlgebra.sq (2 ^ r) ∈ steenrodDegreePiece N := by
      rwa [hdeg_eq] at hmem_add
    refine ⟨hmemN, ?_⟩
    unfold relTerm coefActHigh
    rw [dif_pos hr]
    rw [← hα.act_sq (2 ^ r) n x]
    rw [← hα.act_mul (N - 2 ^ r) (2 ^ r) ⟨z r, (hN r).2⟩
      ⟨Specs.SteenrodAlgebra.sq (2 ^ r), sq_mem_degreePiece (2 ^ r)⟩ n x hmem_add]
    rw [cohomologyCast_trans]
    exact act_cast_deg hdeg_eq (z r * Specs.SteenrodAlgebra.sq (2 ^ r)) hmem_add hmemN n x
  have hmem_all : ∀ r : ℕ, r ∈ z.support → z r * Specs.SteenrodAlgebra.sq (2 ^ r) ∈ steenrodDegreePiece N :=
    fun r hr => (hterm r hr).1
  let f : ℕ → ↥(steenrodDegreePiece N) := fun r =>
    if hr : r ∈ z.support then ⟨z r * Specs.SteenrodAlgebra.sq (2 ^ r), hmem_all r hr⟩ else 0
  have hsum_eq :
      ∑ r ∈ z.support, relTerm S α z N hN n r x =
        ∑ r ∈ z.support, α.act N (f r) n x := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    simp only [f, dif_pos hr]
    exact (hterm r hr).2
  rw [hsum_eq, ← act_sum hα N z.support f n x]
  have hval_zero : (∑ r ∈ z.support, f r : ↥(steenrodDegreePiece N)) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finset_sum]
    have h1 : (∑ r ∈ z.support, (f r : SteenrodAlgebra)) =
        ∑ r ∈ z.support, z r * Specs.SteenrodAlgebra.sq (2 ^ r) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      simp [f, dif_pos hr]
    rw [h1]
    have hd1 : d1Free z = ∑ r ∈ z.support, z r * Specs.SteenrodAlgebra.sq (2 ^ r) := by
      simp [d1Free, Finsupp.lsum_apply, Finsupp.sum]
    rw [← hd1]
    exact hz.1
  rw [hval_zero]
  exact act_zero hα N n x

/-- Adams (1960) §3.6: every minimal cycle in a `SyzygyData` satisfies `RelHolds`. -/
theorem relOf : RelOfStatement := by
  intro S _ α hα k d p
  exact relHolds_of_minimalCycle S α hα (d.Z p) (pairDeg p) (d.hN p) (d.hz p)

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Rel
