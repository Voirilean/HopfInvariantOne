import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
import HopfInvariantOne.Impl.SteenrodSquares.CupI.Main
import HopfInvariantOne.Impl.SteenrodSquares.Coboundary.Main

/-!
# Cochain-level relative `cupI` identities for `M10M_STEP23_EM16_KUDO_REL_SQ`

Provides the cochain-level `cupI` identities over `ℤ₂` needed to define relative Steenrod squares
`relSq` on `RelSingCohomology X A n` and prove commutation with `pairConnectingMap`:
1. Relative closure: `φ ∈ C^p(X, A)` or `ψ ∈ C^q(X, A)` implies `φ ⌣ᵢ ψ ∈ C^{p+q-i}(X, A)`.
2. `δ(β ⌣_j β) = δβ ⌣_j β + β ⌣_j δβ` for `j ≤ 2m`.
3. `δφ ⌣_0 δφ = δ(φ ⌣_0 δφ)` and `δφ ⌣_{j+1} δφ = δ(φ ⌣_{j+1} δφ) + δ(φ ⌣_j φ)`.
4. For cocycles `α₁, α₂` of degree `n` with `i + 1 ≤ 2n`,
   `(α₁ + α₂) ⌣ᵢ (α₁ + α₂) - α₁ ⌣ᵢ α₁ - α₂ ⌣ᵢ α₂ = δ(α₁ ⌣_{i+1} α₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.CupIRel

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Impl.SteenrodSquares.CupI
open HopfInvariantOne.Impl.SteenrodSquares.Coboundary

@[simp] lemma cochainCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) :
    cochainCast rfl φ = φ := rfl

lemma cochainCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (φ : SingCochain X a) :
    cochainCast h2 (cochainCast h1 φ) = cochainCast (h1.trans h2) φ := by
  subst h1; subst h2; rfl

lemma cochainPullback_cochainCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (φ : SingCochain Y a) :
    cochainPullback f b (cochainCast h φ) = cochainCast h (cochainPullback f a φ) := by
  subst h; rfl

lemma coboundary_cochainCast {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (φ : SingCochain X a) :
    coboundary X b (cochainCast h φ) =
      cochainCast (congrArg (· + 1) h) (coboundary X a φ) := by
  subst h; rfl

lemma cochainCast_mem_rel {X : Type} [TopologicalSpace X] {A : Set X} {a b : ℕ}
    (h : a = b) {φ : SingCochain X a} (hφ : φ ∈ RelSingCochain X A a) :
    cochainCast h φ ∈ RelSingCochain X A b := by
  subst h; exact hφ

lemma coboundary_coboundary_zero {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) :
    coboundary X (n + 1) (coboundary X n φ) = 0 := by
  change ((coboundary X (n + 1)).comp (coboundary X n)) φ = 0
  rw [coboundary_comp_coboundary]; rfl

lemma cupI_mem_rel_left {X : Type} [TopologicalSpace X] {A : Set X}
    (i p q : ℕ) (φ : SingCochain X p) (ψ : SingCochain X q)
    (hφ : φ ∈ RelSingCochain X A p) :
    cupI i p q φ ψ ∈ RelSingCochain X A (p + q - i) := by
  rw [mem_relSingCochain_iff_pullback_eq_zero'] at hφ ⊢
  rw [← cupIBasicBundle.natural, hφ, map_zero, LinearMap.zero_apply]

lemma cupI_mem_rel_right {X : Type} [TopologicalSpace X] {A : Set X}
    (i p q : ℕ) (φ : SingCochain X p) (ψ : SingCochain X q)
    (hψ : ψ ∈ RelSingCochain X A q) :
    cupI i p q φ ψ ∈ RelSingCochain X A (p + q - i) := by
  rw [mem_relSingCochain_iff_pullback_eq_zero'] at hψ ⊢
  rw [← cupIBasicBundle.natural, hψ, map_zero]

lemma zmod2_add_self_cancel {α : Type*} (f : α → ZMod 2) : f + f = 0 := by
  ext x; exact CharTwo.add_self_eq_zero (f x)

lemma zmod2_eq_add_iff {α : Type*} (a b c : α → ZMod 2) :
    a = b + c ↔ b = a + c := by
  constructor <;> intro h <;> subst h
  · rw [add_assoc, zmod2_add_self_cancel, add_zero]
  · rw [add_assoc, zmod2_add_self_cancel, add_zero]

/-- `δ(β ⌣_j β) = δβ ⌣_j β + β ⌣_j δβ` for `j ≤ 2m` over `ℤ₂`. -/
lemma coboundary_cupI_self {X : Type} [TopologicalSpace X]
    (j m : ℕ) (hj : j ≤ m + m) (β : SingCochain X m) :
    cochainCast (by omega : m + m - j + 1 = (m + 1) + m - j)
      (coboundary X (m + m - j) (cupI j m m β β)) =
    cupI j (m + 1) m (coboundary X m β) β +
      cochainCast (by omega : m + (m + 1) - j = (m + 1) + m - j)
        (cupI j m (m + 1) β (coboundary X m β)) := by
  cases j with
  | zero =>
    have h0 := cupICoboundaryBundle.coboundary_zero m m β β
    have h1 := congrArg (cochainCast (by omega : m + m + 1 = (m + 1) + m - 0)) h0
    simpa only [map_add, cochainCast_trans, cochainCast_rfl] using h1
  | succ j' =>
    have hs := cupICoboundaryBundle.coboundary_succ j' m m (by omega) β β
    have hcancel :
        cupI j' m m β β +
          cochainCast (by omega : m + m - j' = m + m - j') (cupI j' m m β β) = 0 := by
      simpa only [cochainCast_rfl] using zmod2_add_self_cancel (cupI j' m m β β)
    rw [add_assoc (cochainCast _ _ + cochainCast _ _), hcancel, add_zero] at hs
    have h1 := congrArg (cochainCast (by omega : m + m - j' = (m + 1) + m - (j' + 1))) hs
    simpa only [map_add, cochainCast_trans, cochainCast_rfl] using h1

/-- `δφ ⌣_0 δφ = δ(φ ⌣_0 δφ)` over `ℤ₂`. -/
lemma cupI_zero_coboundary_self {X : Type} [TopologicalSpace X]
    (m : ℕ) (φ : SingCochain X m) :
    cupI 0 (m + 1) (m + 1) (coboundary X m φ) (coboundary X m φ) =
      cochainCast (by omega : m + (m + 1) + 1 = (m + 1) + (m + 1) - 0)
        (coboundary X (m + (m + 1)) (cupI 0 m (m + 1) φ (coboundary X m φ))) := by
  have h0 := cupICoboundaryBundle.coboundary_zero m (m + 1) φ (coboundary X m φ)
  rw [coboundary_coboundary_zero, map_zero, map_zero, add_zero] at h0
  have h1 := congrArg (cochainCast (by omega : m + (m + 1) + 1 = (m + 1) + (m + 1) - 0)) h0
  simpa only [cochainCast_trans, cochainCast_rfl] using h1.symm

/-- `δφ ⌣_{j+1} δφ = δ(φ ⌣_{j+1} δφ) + δ(φ ⌣_j φ)` for `j ≤ m` over `ℤ₂`. -/
lemma cupI_succ_coboundary_self {X : Type} [TopologicalSpace X]
    (j m : ℕ) (hj : j ≤ m) (φ : SingCochain X m) :
    cochainCast (by omega : (m + 1) + (m + 1) - (j + 1) = m + (m + 1) - j)
      (cupI (j + 1) (m + 1) (m + 1) (coboundary X m φ) (coboundary X m φ)) =
    cochainCast (by omega : m + (m + 1) - (j + 1) + 1 = m + (m + 1) - j)
      (coboundary X (m + (m + 1) - (j + 1)) (cupI (j + 1) m (m + 1) φ (coboundary X m φ))) +
    cochainCast (by omega : m + m - j + 1 = m + (m + 1) - j)
      (coboundary X (m + m - j) (cupI j m m φ φ)) := by
  have hs := cupICoboundaryBundle.coboundary_succ j m (m + 1) (by omega) φ (coboundary X m φ)
  rw [coboundary_coboundary_zero, map_zero, map_zero, add_zero] at hs
  have hself := coboundary_cupI_self j m (by omega) φ
  have hself' := congrArg (cochainCast (by omega : (m + 1) + m - j = m + (m + 1) - j)) hself
  simp only [map_add, cochainCast_trans, cochainCast_rfl] at hself'
  rw [add_comm (cochainCast _ (cupI j (m + 1) m (coboundary X m φ) φ))] at hself'
  rw [add_assoc (cochainCast _ (cupI (j + 1) (m + 1) (m + 1) (coboundary X m φ) (coboundary X m φ))),
    ← hself'] at hs
  exact (zmod2_eq_add_iff _ _ _).mp hs

/-- For `n`-cocycles `α₁, α₂` with `i + 1 ≤ 2n`,
`(α₁ + α₂) ⌣ᵢ (α₁ + α₂) - α₁ ⌣ᵢ α₁ - α₂ ⌣ᵢ α₂ = δ(α₁ ⌣_{i+1} α₂)`. -/
lemma cupI_add_self_sub_cocycles {X : Type} [TopologicalSpace X]
    (i n : ℕ) (hi : i + 1 ≤ n + n)
    (α₁ α₂ : SingCochain X n) (hα₁ : coboundary X n α₁ = 0) (hα₂ : coboundary X n α₂ = 0) :
    cupI i n n (α₁ + α₂) (α₁ + α₂) - cupI i n n α₁ α₁ - cupI i n n α₂ α₂ =
      cochainCast (by omega : n + n - (i + 1) + 1 = n + n - i)
        (coboundary X (n + n - (i + 1)) (cupI (i + 1) n n α₁ α₂)) := by
  have hs := cupICoboundaryBundle.coboundary_succ i n n hi α₁ α₂
  rw [hα₁, hα₂, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
    add_zero, zero_add, cochainCast_rfl] at hs
  rw [hs]
  simp only [map_add, LinearMap.add_apply]
  ext σ
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.CupIRel
