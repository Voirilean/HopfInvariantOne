import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Data.Finset.Sort

/-!
# Steenrod cup-`i` products and shared bundles for milestone `M4`

This file contains the explicit Steenrod cup-`i` cochains on mod 2 singular
cochains (Steenrod 1947, *Products of cocycles and extensions of mappings*,
Ann. of Math. 48, p. 293; see also A. M. Medina-Mardones, *An axiomatic
characterization of Steenrod's cup-i products*, arXiv:1810.06505, §9.1), together
with the shared hypothesis bundles used to split the milestone `M4`
(*Steenrod squares on mod 2 singular cohomology and Adem's theorem for `n ≠ 2^r`*,
J. F. Adams, Ann. of Math. 72 (1960), §1.2, §3.5).

For an `(i+1)`-tuple of vertices `c₀ < c₁ < ... < cᵢ` of the standard
`n`-simplex (`n = p + q - i`), Steenrod's `i`-regular pair of faces is

* `A = [0, c₀] ∪ [c₁, c₂] ∪ [c₃, c₄] ∪ ...` (with the last interval `[cᵢ, n]`
  belonging to `A` iff `i` is odd),
* `B = [c₀, c₁] ∪ [c₂, c₃] ∪ ...` (with the last interval `[cᵢ, n]`
  belonging to `B` iff `i` is even).

The cup-`i` cochain `(φ ⌣ᵢ ψ)(σ)` is the sum over all increasing `(i+1)`-tuples
of `φ(σ|_A) · ψ(σ|_B)`, restricted to tuples with `|A| = p + 1` and `|B| = q + 1`.
-/

namespace HopfInvariantOne.Specs.SteenrodSquares

open HopfInvariantOne.Specs.SingularCohomology

/-- The vertex set `A` of the first factor of Steenrod's `i`-regular decomposition
of the standard simplex associated with an increasing vertex sequence
`s : Fin (i+1) → Fin (n+1)`. -/
noncomputable def cupIFirstSet (i n : ℕ) (s : Fin (i + 1) → Fin (n + 1)) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun x =>
    x ≤ s 0 ∨
      (∃ j : Fin i, Odd (j : ℕ) ∧ s j.castSucc ≤ x ∧ x ≤ s j.succ) ∨
      (Odd i ∧ s (Fin.last i) ≤ x)

/-- The vertex set `B` of the second factor of Steenrod's `i`-regular decomposition. -/
noncomputable def cupISecondSet (i n : ℕ) (s : Fin (i + 1) → Fin (n + 1)) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun x =>
    (∃ j : Fin i, Even (j : ℕ) ∧ s j.castSucc ≤ x ∧ x ≤ s j.succ) ∨
      (Even i ∧ s (Fin.last i) ≤ x)

/-- The face of the standard `n`-simplex spanned by a vertex subset `A` of
cardinality `p + 1`, as a continuous map `Δ^p → Δ^n`. -/
noncomputable def faceOfSubset {p n : ℕ} (A : Finset (Fin (n + 1)))
    (hA : A.card = p + 1) : C(StdSimplex p, StdSimplex n) :=
  SimplexCategory.toTop.map
    (SimplexCategory.mkHom (Finset.orderEmbOfFin A hA).toOrderHom)

/-- The underlying cochain-level formula of Steenrod's `i`-th cup product. -/
noncomputable def cupICochain {X : Type} [TopologicalSpace X] (i p q : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X (p + q - i)) :
    ZMod 2 := by
  classical
  exact ∑ s : Fin (i + 1) → Fin (p + q - i + 1),
    if hs : StrictMono s then
      if hA : (cupIFirstSet i (p + q - i) s).card = p + 1 then
        if hB : (cupISecondSet i (p + q - i) s).card = q + 1 then
          φ (σ.comp (faceOfSubset (cupIFirstSet i (p + q - i) s) hA)) *
            ψ (σ.comp (faceOfSubset (cupISecondSet i (p + q - i) s) hB))
        else 0
      else 0
    else 0

/-- Steenrod's cup-`i` product `⌣ᵢ : C^p(X; ℤ₂) × C^q(X; ℤ₂) → C^{p+q-i}(X; ℤ₂)`
on mod 2 singular cochains (Steenrod 1947, p. 293; Medina-Mardones, arXiv:1810.06505, §9.1). -/
noncomputable def cupI {X : Type} [TopologicalSpace X] (i : ℕ) (p q : ℕ) :
    SingCochain X p →ₗ[ZMod 2] SingCochain X q →ₗ[ZMod 2] SingCochain X (p + q - i) :=
  LinearMap.mk₂ (ZMod 2)
    (fun φ ψ σ => cupICochain i p q φ ψ σ)
    (by
      intro φ₁ φ₂ ψ
      funext σ
      simp only [Pi.add_apply]
      classical
      unfold cupICochain
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp [add_mul])
    (by
      intro r φ ψ
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      classical
      unfold cupICochain
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp [mul_assoc])
    (by
      intro φ ψ₁ ψ₂
      funext σ
      simp only [Pi.add_apply]
      classical
      unfold cupICochain
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp [mul_add])
    (by
      intro r φ ψ
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      classical
      unfold cupICochain
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      all_goals simp)

/-- Degree identity for the cup-`i` representative of `Sq^k` on an `n`-cocycle:
with `i = n - k`, the cochain `α ⌣ᵢ α` has degree `n + k`. -/
theorem cupISqDeg {n k : ℕ} (hk : k ≤ n) : n + n - (n - k) = n + k := by omega


/-- Basic cochain-level properties of Steenrod's cup-`i` products:
`⌣₀` is the Alexander–Whitney cup product, `⌣ᵢ` is natural with respect to
continuous maps, `φ ⌣_{deg φ} φ = φ` in degree `deg φ`, and `⌣ᵢ` vanishes
when `i > p + q`. -/
structure CupIBasicBundle : Prop where
  aw : ∀ (p q : ℕ) {X : Type} [TopologicalSpace X]
      (φ : SingCochain X p) (ψ : SingCochain X q),
      cupI 0 p q φ ψ = cupCochain p q φ ψ
  natural : ∀ (i p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (φ : SingCochain Y p) (ψ : SingCochain Y q),
      cupI i p q (cochainPullback f p φ) (cochainPullback f q ψ) =
        cochainPullback f (p + q - i) (cupI i p q φ ψ)
  sq_zero_cochain : ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (φ : SingCochain X n),
      cochainCast (by omega : n + n - n = n) (cupI n n n φ φ) = φ
  zero_of_gt : ∀ (i p q : ℕ), p + q < i → ∀ {X : Type} [TopologicalSpace X]
      (φ : SingCochain X p) (ψ : SingCochain X q), cupI i p q φ ψ = 0

/-- The Steenrod coboundary formula for the explicit cup-`i` products
(Steenrod 1947, p. 293; Medina-Mardones, arXiv:1810.06505, §2.1):
`δ(φ ⌣_{i+1} ψ) = δφ ⌣_{i+1} ψ + φ ⌣_{i+1} δψ + φ ⌣_i ψ + ψ ⌣_i φ`,
with the convention `⌣_{-1} = 0`, together with the resulting cocycle property
`δ(α ⌣_{n-k} α) = 0` for cocycles `α`. -/
structure CupICoboundaryBundle : Prop where
  coboundary_zero : ∀ (p q : ℕ) {X : Type} [TopologicalSpace X]
      (φ : SingCochain X p) (ψ : SingCochain X q),
      coboundary X (p + q) (cupI 0 p q φ ψ) =
        cochainCast (by omega : (p + 1) + q - 0 = p + q + 1)
          (cupI 0 (p + 1) q (coboundary X p φ) ψ) +
        cochainCast (by omega : p + (q + 1) - 0 = p + q + 1)
          (cupI 0 p (q + 1) φ (coboundary X q ψ))
  coboundary_succ : ∀ (i p q : ℕ) (hi : i + 1 ≤ p + q) {X : Type} [TopologicalSpace X]
      (φ : SingCochain X p) (ψ : SingCochain X q),
      cochainCast (by omega : p + q - (i + 1) + 1 = p + q - i)
        (coboundary X (p + q - (i + 1)) (cupI (i + 1) p q φ ψ)) =
        cochainCast (by omega : (p + 1) + q - (i + 1) = p + q - i)
          (cupI (i + 1) (p + 1) q (coboundary X p φ) ψ) +
        cochainCast (by omega : p + (q + 1) - (i + 1) = p + q - i)
          (cupI (i + 1) p (q + 1) φ (coboundary X q ψ)) +
        cupI i p q φ ψ +
        cochainCast (by omega : q + p - i = p + q - i)
          (cupI i q p ψ φ)
  self_cocycle : ∀ (n k : ℕ) (hk : k ≤ n) {X : Type} [TopologicalSpace X]
      (α : LinearMap.ker (coboundary X n)),
      coboundary X (n + k)
        (cochainCast (cupISqDeg hk) (cupI (n - k) n n α.1 α.1)) = 0

/-- The `(n + k)`-cocycle `α ⌣_{n-k} α` representing `Sq^k` of the class of an
`n`-cocycle `α`. -/
noncomputable def cupISqCocycle (hc : CupICoboundaryBundle) {X : Type} [TopologicalSpace X]
    (n k : ℕ) (hk : k ≤ n) (α : LinearMap.ker (coboundary X n)) :
    LinearMap.ker (coboundary X (n + k)) :=
  ⟨cochainCast (cupISqDeg hk) (cupI (n - k) n n α.1 α.1), hc.self_cocycle n k hk α⟩

/-- A family of Steenrod square operations `S` agrees with the cup-`i`
construction if it vanishes above the degree and, in degree `n`, is induced by
`α ↦ α ⌣_{n-k} α` for `0 ≤ k ≤ n` (Steenrod 1947). -/
def SqAgreesWithCupI (hc : CupICoboundaryBundle) (S : SteenrodSquareOperations) : Prop :=
  (∀ (k n : ℕ), n < k → ∀ {X : Type} [TopologicalSpace X] (x : SingCohomology X n),
      S.sq k n x = 0) ∧
  (∀ (k n : ℕ) (hk : k ≤ n) {X : Type} [TopologicalSpace X]
      (α : LinearMap.ker (coboundary X n)),
      S.sq k n (toCohomologyClass n α) =
        toCohomologyClass (n + k) (cupISqCocycle hc n k hk α))

/-- The basic Steenrod square axioms: naturality, `Sq⁰ = 1`, instability and
`Sq^{deg x} x = x ⌣ x`. -/
structure SteenrodBasicAxioms (S : SteenrodSquareOperations) : Prop where
  natural : ∀ (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SingCohomology Y n),
      S.sq k n (cohomologyMap f n x) = cohomologyMap f (n + k) (S.sq k n x)
  sq_zero : ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      S.sq 0 n x = cohomologyCast (Nat.add_zero n) x
  sq_instability : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] {n : ℕ}
      (x : SingCohomology X n), n < k → S.sq k n x = 0
  sq_degree_eq_cup : ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      S.sq n n x = cupProduct n n x x

/-- The Cartan formula for Steenrod squares. -/
def SteenrodCartanAxiom (S : SteenrodSquareOperations) : Prop :=
  ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (p q : ℕ)
      (x : SingCohomology X p) (y : SingCohomology X q),
      S.sq k (p + q) (cupProduct p q x y) =
        ∑ i ∈ Finset.range (k + 1),
          if hi : i ≤ k then
            cohomologyCast (by omega : (p + i) + (q + (k - i)) = (p + q) + k)
              (cupProduct (p + i) (q + (k - i)) (S.sq i p x) (S.sq (k - i) q y))
          else 0

/-- The Adem relations for Steenrod squares. -/
def SteenrodAdemAxiom (S : SteenrodSquareOperations) : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < 2 * b →
      ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
        S.sq a (n + b) (S.sq b n x) =
          ∑ c ∈ Finset.range (a / 2 + 1),
            if hc : c ≤ a / 2 then
              ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
                cohomologyCast (by omega : (n + c) + (a + b - c) = (n + b) + a)
                  (S.sq (a + b - c) (n + c) (S.sq c n x))
            else 0

/-- Assemble `SteenrodSquaresAxioms` from its three blocks. -/
theorem SteenrodSquaresAxioms.mk' {S : SteenrodSquareOperations}
    (hb : SteenrodBasicAxioms S) (hc : SteenrodCartanAxiom S)
    (ha : SteenrodAdemAxiom S) : SteenrodSquaresAxioms S :=
  { natural := hb.natural
    sq_zero := hb.sq_zero
    sq_instability := hb.sq_instability
    sq_degree_eq_cup := hb.sq_degree_eq_cup
    sq_cartan := hc
    sq_adem := ha }

end HopfInvariantOne.Specs.SteenrodSquares
