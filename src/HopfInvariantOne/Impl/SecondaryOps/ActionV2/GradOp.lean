import HopfInvariantOne.Specs.SecondaryOpsV2

/-!
# Graded cohomology operations (Adams 1960, §3.2–3.5)

A *graded operation* of degree `d` is a family of `ℤ₂`-linear maps
`H^n(X; ℤ₂) → H^{n+d}(X; ℤ₂)` indexed by the space `X` and the degree `n`.
This file develops the calculus of such operations: composition `compOp`,
transport `castGradOp` along equalities of degrees, and the compatibilities
between them.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.ActionV2

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2

/-! ### Casts between cohomology groups -/

theorem cohomologyCast_rfl_apply {X : Type} [TopologicalSpace X] {m : ℕ}
    (y : SingCohomology X m) : cohomologyCast rfl y = y := rfl

theorem cohomologyCast_self {X : Type} [TopologicalSpace X] {m n : ℕ} (h₁ h₂ : m = n)
    (y : SingCohomology X m) : cohomologyCast h₁ y = cohomologyCast h₂ y := rfl

theorem cohomologyCast_trans {X : Type} [TopologicalSpace X] {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (y : SingCohomology X m) :
    cohomologyCast h₂ (cohomologyCast h₁ y) = cohomologyCast (h₁.trans h₂) y := by
  cases h₁; cases h₂; rfl

theorem congrArg_rfl {α : Type} (f : α → ℕ) (a : α) :
    congrArg f (Eq.refl a) = Eq.refl (f a) := rfl

theorem congrArg_trans {α : Type} (f : α → ℕ) {a b c : α} (h₁ : a = b) (h₂ : b = c) :
    (congrArg f h₁).trans (congrArg f h₂) = congrArg f (h₁.trans h₂) := by
  cases h₁; cases h₂; rfl

/-! ### Graded operations -/

/-- A graded cohomology operation of degree `d`: for every topological space `X`
and every degree `n`, a `ℤ₂`-linear map `H^n(X; ℤ₂) → H^{n+d}(X; ℤ₂)`. -/
structure GradOp (d : ℕ) : Type 1 where
  /-- The component of the operation in degree `n` of the space `X`. -/
  app : ∀ {X : Type} [TopologicalSpace X] (n : ℕ),
    SingCohomology X n →ₗ[ZMod 2] SingCohomology X (n + d)

theorem GradOp.ext {d : ℕ} {u v : GradOp d}
    (h : ∀ {X : Type} [inst : TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      u.app n x = v.app n x) : u = v := by
  cases u
  cases v
  apply congrArg
  apply funext
  intro X
  apply funext
  intro inst
  apply funext
  intro n
  apply LinearMap.ext
  intro x
  exact @h _ _ _ x

noncomputable instance (d : ℕ) : Zero (GradOp d) :=
  ⟨⟨fun {X : Type} [inst : TopologicalSpace X] (n : ℕ) => 0⟩⟩

noncomputable instance (d : ℕ) : Add (GradOp d) where
  add u v := ⟨fun {X : Type} [inst : TopologicalSpace X] (n : ℕ) => u.app n + v.app n⟩

noncomputable instance (d : ℕ) : SMul (ZMod 2) (GradOp d) where
  smul r u := ⟨fun {X : Type} [inst : TopologicalSpace X] (n : ℕ) => r • u.app n⟩

@[simp] theorem GradOp.zero_app {d : ℕ} {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) : (0 : GradOp d).app n x = 0 := rfl

@[simp] theorem GradOp.add_app {d : ℕ} {X : Type} [TopologicalSpace X] (u v : GradOp d) (n : ℕ)
    (x : SingCohomology X n) : (u + v).app n x = u.app n x + v.app n x := rfl

@[simp] theorem GradOp.smul_app {d : ℕ} {X : Type} [TopologicalSpace X] (r : ZMod 2) (u : GradOp d)
    (n : ℕ) (x : SingCohomology X n) : (r • u).app n x = r • u.app n x := rfl

noncomputable instance (d : ℕ) : AddCommMonoid (GradOp d) where
  add_assoc a b c := by
    apply GradOp.ext; intro X inst n x; simp; exact add_assoc _ _ _
  add_comm a b := by
    apply GradOp.ext; intro X inst n x; simp; exact add_comm _ _
  zero_add a := by apply GradOp.ext; intro X inst n x; simp
  add_zero a := by apply GradOp.ext; intro X inst n x; simp
  nsmul := fun n u => (n : ZMod 2) • u
  nsmul_zero u := by apply GradOp.ext; intro X inst n x; simp
  nsmul_succ n u := by
    apply GradOp.ext; intro X inst m x
    show (((n + 1 : ℕ) : ZMod 2) • u.app m x) = (n : ZMod 2) • u.app m x + u.app m x
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

noncomputable instance (d : ℕ) : Module (ZMod 2) (GradOp d) where
  one_smul a := by apply GradOp.ext; intro X inst n x; simp
  mul_smul r s a := by apply GradOp.ext; intro X inst n x; simp; exact mul_smul _ _ _
  smul_add r a b := by apply GradOp.ext; intro X inst n x; simp
  smul_zero r := by apply GradOp.ext; intro X inst n x; simp
  add_smul r s a := by apply GradOp.ext; intro X inst n x; simp; exact add_smul _ _ _
  zero_smul a := by apply GradOp.ext; intro X inst n x; simp

/-! ### Composition of graded operations -/

/-- Composition of two graded operations: first apply `g` (degree `e`), then `f`
(degree `d`); the result has degree `d + e`. -/
noncomputable def compOp {d e : ℕ} (f : GradOp d) (g : GradOp e) : GradOp (d + e) where
  app := fun {X : Type} [instX : TopologicalSpace X] (n : ℕ) =>
    (cohomologyCast (by omega : (n + e) + d = n + (d + e))).toLinearMap ∘ₗ (f.app (n + e)) ∘ₗ
      (g.app n)

theorem compOp_apply {d e : ℕ} (f : GradOp d) (g : GradOp e) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    (compOp f g).app n x =
      cohomologyCast (by omega : (n + e) + d = n + (d + e)) (f.app (n + e) (g.app n x)) := rfl

/-! ### Transport of graded operations along equalities of degrees -/

/-- Transport a graded operation of degree `d₁` to degree `d₂` along `d₁ = d₂`. -/
noncomputable def castGradOp {d₁ d₂ : ℕ} (h : d₁ = d₂) (u : GradOp d₁) : GradOp d₂ := by
  cases h; exact u

theorem castGradOp_apply {d₁ d₂ : ℕ} (h : d₁ = d₂) (u : GradOp d₁) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    (castGradOp h u).app n x = cohomologyCast (congrArg (fun k => n + k) h) (u.app n x) := by
  cases h
  rw [congrArg_rfl]
  rfl

/-- Pointwise description of a transported operation with an arbitrary cast proof. -/
theorem castGradOp_apply' {d₁ d₂ : ℕ} (h : d₁ = d₂) (u : GradOp d₁) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) (h' : n + d₁ = n + d₂) :
    (castGradOp h u).app n x = cohomologyCast h' (u.app n x) :=
  (castGradOp_apply h u n x).trans (cohomologyCast_self _ h' _)

theorem castGradOp_rfl {d : ℕ} (u : GradOp d) : castGradOp (rfl : d = d) u = u := by
  apply GradOp.ext; intro X inst n x
  rw [castGradOp_apply (rfl : d = d) u n x, congrArg_rfl]
  rfl

theorem castGradOp_reindex {d₁ d₂ : ℕ} (g : (k : ℕ) → GradOp k) (h : d₁ = d₂) :
    castGradOp h (g d₁) = g d₂ := by
  cases h
  apply GradOp.ext; intro X inst n x
  rw [castGradOp_apply (rfl : d₁ = d₁) (g d₁) n x, congrArg_rfl]
  rfl

theorem castGradOp_trans {d₁ d₂ d₃ : ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (u : GradOp d₁) :
    (castGradOp h₂ (castGradOp h₁ u)) = castGradOp (h₁.trans h₂) u := by
  apply GradOp.ext; intro X inst n x
  simp only [castGradOp_apply, cohomologyCast_trans, congrArg_trans]

/-- Two transports along the *same* equation coincide. -/
theorem castGradOp_self {d₁ d₂ : ℕ} {h h' : d₁ = d₂} (u : GradOp d₁) :
    castGradOp h u = castGradOp h' u := by
  apply GradOp.ext; intro X inst n x
  exact (castGradOp_apply h u n x).trans
    ((cohomologyCast_self (congrArg (fun k => n + k) h) (congrArg (fun k => n + k) h')
      (u.app n x)).trans (castGradOp_apply h' u n x).symm)

@[simp] theorem castGradOp_zero {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    (castGradOp h (0 : GradOp d₁)) = 0 := by
  apply GradOp.ext; intro X inst n x
  rw [castGradOp_apply h 0 n x]
  simp

/-! ### Reindexing a graded operation along an equality of source degrees -/

theorem GradOp_reindex {d : ℕ} (u : GradOp d) {X : Type} [TopologicalSpace X] (n₁ n₂ : ℕ)
    (h : n₁ = n₂) (x : SingCohomology X n₁) :
    cohomologyCast (congrArg (fun k => k + d) h) (u.app n₁ x) =
      u.app n₂ (cohomologyCast h x) := by
  cases h
  rw [congrArg_rfl]
  rfl

/-! ### The identity operation -/

/-- The identity operation, of degree `0`. -/
noncomputable def idOp : GradOp 0 where
  app n := LinearMap.id

theorem idOp_apply {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    idOp.app n x = x := rfl

end HopfInvariantOne.Impl.SecondaryOps.ActionV2
