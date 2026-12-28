import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.SteenrodMilnorFacts

/-!
# Graded cobar complexes and Adams's Ext computation for the module `M(k)`

This file provides the concrete cochain-level definitions used to state
Adams 1960, §2.6, Lemma 2.6.1 and Theorem 2.6.2 (p. 51):
the internal-degree grading of the cobar complex `F(A*)`, the dual `M(k)*` of
Adams's module `M(k)` with basis `m₁, m₂, m₃` of degrees `0, 2^k, 2^{k+1}`,
and the coefficient cobar complex `M(k)* ⊗ F(A*)` computing
`Ext_A^{*,*}(M(k), ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.Chapter2Ext

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex

/-! ### Internal-degree gradings -/

/-- The internal degree `t` piece of the augmentation ideal `Ā* ⊆ A* = ℤ₂[ξ₁,ξ₂,...]`. -/
noncomputable def augDegreePiece (t : ℕ) : Submodule (ZMod 2) milnorAugIdeal where
  carrier := { x : milnorAugIdeal | x.1 ∈ milnorDegreePiece t }
  add_mem' := by
    intro a b ha hb
    exact Submodule.add_mem (milnorDegreePiece t) ha hb
  zero_mem' := Submodule.zero_mem (milnorDegreePiece t)
  smul_mem' := by
    intro r x hx
    exact Submodule.smul_mem (milnorDegreePiece t) r hx

/-- Internal-degree `t` piece of the `s`-th cobar term `F^s(A*) = (Ā*)^{⊗ s}`. -/
noncomputable def cobarDegreePiece : (s : ℕ) → ℕ → Submodule (ZMod 2) (CobarTerm s)
  | 0, t => if t = 0 then ⊤ else ⊥
  | s + 1, t =>
      Submodule.span (ZMod 2)
        { x : CobarTerm (s + 1) |
          ∃ (i j : ℕ), i + j = t ∧
            ∃ a ∈ cobarDegreePiece s i, ∃ b ∈ augDegreePiece j,
              x = (a ⊗ₜ[ZMod 2] (b : milnorAugIdeal)) }

/-! ### The dual `M(k)*` and its reduced coaction -/

/-- The `ℤ₂`-dual `M(k)*` of Adams's module `M(k)` (Adams 1960, §2.6, p. 51),
with coordinates `(f 0, f 1, f 2)` giving the coefficients of the dual basis
`m₁*, m₂*, m₃*` of degrees `0, 2^k, 2^{k+1}`. -/
abbrev MStar (k : ℕ) : Type := Fin 3 → ZMod 2

/-- The dual basis element `m₁* ∈ M(k)*` (degree `0`). -/
def mStarOne (k : ℕ) : MStar k := fun i => if i = 0 then 1 else 0

/-- The dual basis element `m₂* ∈ M(k)*` (degree `2^k`). -/
def mStarTwo (k : ℕ) : MStar k := fun i => if i = 1 then 1 else 0

/-- The dual basis element `m₃* ∈ M(k)*` (degree `2^{k+1}`). -/
def mStarThree (k : ℕ) : MStar k := fun i => if i = 2 then 1 else 0

/-- The internal degrees of the dual basis elements `m₁*, m₂*, m₃*`. -/
def mStarDeg (k : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then 0 else if i = 1 then 2 ^ k else 2 ^ (k + 1)

/-- The internal degree `t` piece of `M(k)*`. -/
noncomputable def mStarPiece (k t : ℕ) : Submodule (ZMod 2) (MStar k) :=
  Submodule.span (ZMod 2)
    { x : MStar k | ∃ i : Fin 3, mStarDeg k i = t ∧ x = fun j => if j = i then 1 else 0 }

/-- The reduced coaction `ψ̄ : M(k)* → M(k)* ⊗ Ā*` of Adams's module `M(k)`, dual to
`a m₁ = (ξ₁^{2^k} a) m₂` and `a m₁ = (ξ₁^{2^{k+1}} a) m₃`
(Adams 1960, §2.6, p. 51). -/
noncomputable def mStarCoaction (k : ℕ) :
    MStar k →ₗ[ZMod 2] TensorProduct (ZMod 2) (MStar k) milnorAugIdeal where
  toFun := fun f =>
    f 1 • (mStarOne k ⊗ₜ[ZMod 2] xiOnePowTwo k) +
      f 2 • (mStarOne k ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))
  map_add' := by
    intro f g
    simp only [Pi.add_apply, add_smul, add_add_add_comm]
  map_smul' := by
    intro r f
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, smul_add]

/-! ### The coefficient cobar complex `M(k)* ⊗ F(A*)` -/

/-- The degree-`s` term of the coefficient cobar complex `M(k)* ⊗ F^s(A*)`. -/
abbrev MCochain (k : ℕ) (s : ℕ) : Type :=
  TensorProduct (ZMod 2) (MStar k) (CobarTerm s)

/-- The linear map `w ↦ m₁* ⊗ (w ⊗ ξ₁^{2^i})` used in the coaction term of the
coefficient cobar differential. -/
noncomputable def coactionTermAux (k s i : ℕ) :
    CobarTerm s →ₗ[ZMod 2] MCochain k (s + 1) :=
  (TensorProduct.mk (ZMod 2) (MStar k) (CobarTerm s ⊗[ZMod 2] milnorAugIdeal) (mStarOne k)).comp
    ((LinearMap.flip (TensorProduct.mk (ZMod 2) (CobarTerm s) milnorAugIdeal)) (xiOnePowTwo i))

/-- The coaction term of the coefficient cobar differential. -/
noncomputable def mCoactionTerm (k s : ℕ) :
    MCochain k s →ₗ[ZMod 2] MCochain k (s + 1) :=
  TensorProduct.lift
    { toFun := fun f =>
        f 1 • coactionTermAux k s k + f 2 • coactionTermAux k s (k + 1)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, add_smul, add_add_add_comm]
      map_smul' := by
        intro r f
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, smul_add] }

/-- The differential `d : C^s(M(k)*) → C^{s+1}(M(k)*)` of the coefficient cobar complex:
the coaction term plus the cobar differential on the `F(A*)` factor
(Adams 1960, §2.2, p. 33 and §2.6, p. 51). -/
noncomputable def mCobarDiff (k s : ℕ) :
    MCochain k s →ₗ[ZMod 2] MCochain k (s + 1) :=
  mCoactionTerm k s + TensorProduct.map LinearMap.id (cobarDiff s)

/-- The internal degree `t` piece of `MCochain k s`. -/
noncomputable def mCochainPiece (k s t : ℕ) : Submodule (ZMod 2) (MCochain k s) :=
  Submodule.span (ZMod 2)
    { x : MCochain k s |
      ∃ (i j : ℕ) (f : MStar k) (w : CobarTerm s),
        i + j = t ∧ f ∈ mStarPiece k i ∧ w ∈ cobarDegreePiece s j ∧
          x = f ⊗ₜ[ZMod 2] w }

/-! ### Cocycles, coboundaries and the structure maps -/

/-- A `1`-cocycle of `MCochain k 1`. -/
def IsCocycle1 (k : ℕ) (z : MCochain k 1) : Prop := mCobarDiff k 1 z = 0

/-- A `2`-cocycle of `MCochain k 2`. -/
def IsCocycle2 (k : ℕ) (z : MCochain k 2) : Prop := mCobarDiff k 2 z = 0

/-- A `1`-coboundary of `MCochain k 1`. -/
def IsCoboundary1 (k : ℕ) (z : MCochain k 1) : Prop :=
  ∃ b : MCochain k 0, mCobarDiff k 0 b = z

/-- A `2`-coboundary of `MCochain k 2`. -/
def IsCoboundary2 (k : ℕ) (z : MCochain k 2) : Prop :=
  ∃ b : MCochain k 1, mCobarDiff k 1 b = z

/-- The cochain map `j^* : F(A*) → M(k)* ⊗ F(A*)` induced by the quotient `M(k) → M₁ ≅ ℤ₂`
(inserting `m₁*`). -/
noncomputable def jStarCochain (k s : ℕ) : CobarTerm s →ₗ[ZMod 2] MCochain k s :=
  TensorProduct.mk (ZMod 2) (MStar k) (CobarTerm s) (mStarOne k)

/-- The cochain map `i₂^* : M(k)* ⊗ F(A*) → M(k)* ⊗ F(A*)` induced by the injection
`M₂ ↪ M(k)` (projection onto the `m₂*` coordinate). -/
noncomputable def i2StarCochain (k s : ℕ) : MCochain k s →ₗ[ZMod 2] MCochain k s :=
  TensorProduct.map
    { toFun := fun f => f 1 • mStarTwo k
      map_add' := by intro f g; simp [add_smul]
      map_smul' := by intro r f; simp [mul_smul] }
    LinearMap.id

/-- The cochain map `i₃^* : M(k)* ⊗ F(A*) → M(k)* ⊗ F(A*)` induced by the injection
`M₃ ↪ M(k)` (projection onto the `m₃*` coordinate). -/
noncomputable def i3StarCochain (k s : ℕ) : MCochain k s →ₗ[ZMod 2] MCochain k s :=
  TensorProduct.map
    { toFun := fun f => f 2 • mStarThree k
      map_add' := by intro f g; simp [add_smul]
      map_smul' := by intro r f; simp [mul_smul] }
    LinearMap.id

/-- The cocycle `[ξ₁^{2^i}] ∈ F^1(A*)` representing `h_i` (as in `CobarComplex.hClass`). -/
noncomputable def hCocycle (i : ℕ) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i

/-- The cocycle `[ξ₁^{2^i} | ξ₁^{2^j}] ∈ F^2(A*)` representing `h_i h_j`. -/
noncomputable def hPairCocycle (i j : ℕ) : CobarTerm 2 :=
  cobarMul 1 1 (hCocycle i) (hCocycle j)

/-! ### Positive and negative witnesses -/

/-- Positive witness: `m₁* ∈ M(k)*` is nonzero. -/
theorem mStarOne_ne_zero (k : ℕ) : mStarOne k ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [mStarOne] at h0

/-- Negative witness: the zero vector is not a cocycle with nonzero class data:
`1 : ZMod 2` is not `0`. -/
theorem one_ne_zero_zmod2 : (1 : ZMod 2) ≠ 0 := one_ne_zero


/-! ### The cocycle families and the statement of Theorem 2.6.2 -/

/-- The cocycle `j^*(h_i) ∈ C^1(M(k)*)` obtained from `h_i = [ξ₁^{2^i}]`. -/
noncomputable def jHiCocycle (k i : ℕ) : MCochain k 1 :=
  jStarCochain k 1 (hCocycle i)

/-- The cocycle `j^*(h_i h_l) ∈ C^2(M(k)*)` obtained from `h_i h_l`. -/
noncomputable def jPairCocycle (k i l : ℕ) : MCochain k 2 :=
  jStarCochain k 2 (hPairCocycle i l)

/-- Index type for the Ext¹ basis of Theorem 2.6.2:
`j^*(h_i^{(1)})` for `0 ≤ i ≤ k-1`, plus a preimage `(i₂^*)^{-1} h_{k-1}^{(2)}`. -/
abbrev Ext1Idx (k : ℕ) : Type := Fin k ⊕ Unit

/-- Index type for the classes `j^*(h_i h_l^{(1)})` (`0 ≤ i ≤ l ≤ k-1`, `l ≠ i+1`). -/
abbrev Ext2PairIdx (k : ℕ) : Type :=
  { p : Fin k × Fin k // p.1 ≤ p.2 ∧ (p.2 : ℕ) ≠ (p.1 : ℕ) + 1 }

/-- Index type for the preimages `(i₂^*)^{-1}(h_i h_{k-1}^{(2)})`
(`0 ≤ i ≤ k-1`, `i ≠ k-2`). -/
abbrev Ext2PreIdx (k : ℕ) : Type :=
  { i : Fin k // (i : ℕ) ≠ k - 2 }

/-- Index type for the Ext² basis of Theorem 2.6.2. -/
abbrev Ext2Idx (k : ℕ) : Type := Ext2PairIdx k ⊕ Ext2PreIdx k ⊕ Unit

/-- Data of Adams 1960, Theorem 2.6.2: representatives for the preimage classes
`(i₂^*)^{-1} h_{k-1}^{(2)}`, `(i₂^*)^{-1}(h_i h_{k-1}^{(2)})` and
`(i₂^*)^{-1}(h_{k-2} h_k^{(2)})` in the coefficient cobar complex `C^*(M(k)*)`. -/
structure Theorem262Data (k : ℕ) where
  /-- Representative of `(i₂^*)^{-1} h_{k-1}^{(2)}` in `C^1(M(k)*)`. -/
  pre1 : MCochain k 1
  /-- Representatives of `(i₂^*)^{-1}(h_i h_{k-1}^{(2)})` in `C^2(M(k)*)`. -/
  pre2 : Ext2PreIdx k → MCochain k 2
  /-- Representative of `(i₂^*)^{-1}(h_{k-2} h_k^{(2)})` in `C^2(M(k)*)`. -/
  pre2' : MCochain k 2

/-- The Ext¹ cocycle family of Theorem 2.6.2 associated with `D`. -/
noncomputable def ext1Family (k : ℕ) (D : Theorem262Data k) : Ext1Idx k → MCochain k 1
  | Sum.inl i => jHiCocycle k (i : ℕ)
  | Sum.inr _ => D.pre1

/-- The Ext² cocycle family of Theorem 2.6.2 associated with `D`. -/
noncomputable def ext2Family (k : ℕ) (D : Theorem262Data k) : Ext2Idx k → MCochain k 2
  | Sum.inl p => jPairCocycle k (p.1.1 : ℕ) (p.1.2 : ℕ)
  | Sum.inr (Sum.inl i) => D.pre2 i
  | Sum.inr (Sum.inr _) => D.pre2'

/-- The statement of Adams 1960, Theorem 2.6.2 (p. 51): in dimensions `t < 3·2^k`,
`Ext_A^{1,t}(M(k), ℤ₂)` has as a basis the classes `j^*(h_i^{(1)})` (`0 ≤ i ≤ k-1`) and
`(i₂^*)^{-1} h_{k-1}^{(2)}`, while `Ext_A^{2,t}(M(k), ℤ₂)` has as a basis the classes
`j^*(h_i h_l^{(1)})` (`0 ≤ i ≤ l ≤ k-1`, `l ≠ i+1`),
`(i₂^*)^{-1}(h_i h_{k-1}^{(2)})` (`0 ≤ i ≤ k-1`, `i ≠ k-2`) and
`(i₂^*)^{-1}(h_{k-2} h_k^{(2)})`.
All assertions are stated in the coefficient cobar cochain model `C^*(M(k)*)`. -/
def Theorem262Statement (k : ℕ) (_hk : 2 ≤ k) : Prop :=
  ∃ D : Theorem262Data k,
    -- the `j^*`-classes are cocycles
    (∀ i : Fin k, IsCocycle1 k (jHiCocycle k (i : ℕ))) ∧
    (∀ p : Ext2PairIdx k, IsCocycle2 k (jPairCocycle k (p.1.1 : ℕ) (p.1.2 : ℕ))) ∧
    -- the preimage representatives are cocycles of the right internal degrees
    IsCocycle1 k D.pre1 ∧
    D.pre1 ∈ mCochainPiece k 1 (2 ^ (k - 1)) ∧
    (∀ i : Ext2PreIdx k, IsCocycle2 k (D.pre2 i)) ∧
    (∀ i : Ext2PreIdx k,
      D.pre2 i ∈ mCochainPiece k 2 (2 ^ (i : ℕ) + 2 ^ (k - 1))) ∧
    IsCocycle2 k D.pre2' ∧
    D.pre2' ∈ mCochainPiece k 2 (2 ^ (k - 2) + 2 ^ k) ∧
    -- the preimage conditions under `i₂^*` (modulo coboundaries in the image complex)
    (∃ b : MCochain k 0,
      i2StarCochain k 1 D.pre1 =
        (mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) +
          i2StarCochain k 1 (mCobarDiff k 0 b)) ∧
    (∀ i : Ext2PreIdx k, ∃ b : MCochain k 1,
      i2StarCochain k 2 (D.pre2 i) =
        (mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)) +
          i2StarCochain k 2 (mCobarDiff k 1 b)) ∧
    (∃ b : MCochain k 1,
      i2StarCochain k 2 D.pre2' =
        (mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k) +
          i2StarCochain k 2 (mCobarDiff k 1 b)) ∧
    -- spanning in dimensions `t < 3·2^k`
    (∀ t : ℕ, t < 3 * 2 ^ k →
      ∀ z : MCochain k 1, IsCocycle1 k z → z ∈ mCochainPiece k 1 t →
        ∃ (μ : Ext1Idx k → ZMod 2) (b : MCochain k 0),
          z = (∑ i, μ i • ext1Family k D i) + mCobarDiff k 0 b) ∧
    (∀ t : ℕ, t < 3 * 2 ^ k →
      ∀ z : MCochain k 2, IsCocycle2 k z → z ∈ mCochainPiece k 2 t →
        ∃ (μ : Ext2Idx k → ZMod 2) (b : MCochain k 1),
          z = (∑ i, μ i • ext2Family k D i) + mCobarDiff k 1 b) ∧
    -- linear independence modulo coboundaries
    (∀ μ : Ext1Idx k → ZMod 2,
      (∃ b : MCochain k 0, mCobarDiff k 0 b = ∑ i, μ i • ext1Family k D i) →
        ∀ i, μ i = 0) ∧
    (∀ μ : Ext2Idx k → ZMod 2,
      (∃ b : MCochain k 1, mCobarDiff k 1 b = ∑ i, μ i • ext2Family k D i) →
        ∀ i, μ i = 0)

/-! ### Partial minimal resolution of `ℤ₂` over `A` (Adams 1960, §2.2, §4.2) -/

/-- The differential `d₁ : C₁ → C₀ = A` of the partial minimal resolution of `ℤ₂` over
`A` with `C₁` free on generators `c_r` (`r : ℕ`) of degree `2^r` and
`d₁(c_r) = Sq^{2^r}` (Adams 1960, §4.2, p. 87). -/
noncomputable def d1Free : (ℕ →₀ SteenrodAlgebra) →ₗ[ZMod 2] SteenrodAlgebra :=
  Finsupp.lsum (ZMod 2) (fun r : ℕ =>
    { toFun := fun a => a * SteenrodAlgebra.sq (2 ^ r)
      map_add' := by intro a b; exact add_mul a b _
      map_smul' := by intro c a; simp [smul_eq_mul, mul_assoc] })

/-- Internal-degree homogeneity of `z = ∑ a_r c_r ∈ C₁` (`deg c_r = 2^r`):
`z` has internal degree `N` if `a_r ∈ A_{N - 2^r}` and `a_r = 0` when `2^r > N`. -/
def FreeHomogDeg (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) : Prop :=
  ∀ r : ℕ, (2 ^ r > N → z r = 0) ∧ z r ∈ steenrodDegreePiece (N - 2 ^ r)

/-- `z ∈ C₁` is a minimal cycle: `d₁ z = 0` and all coefficients lie in the
augmentation ideal `I(A) = ker ε` (Adams 1960, §2.2, p. 28). -/
def IsMinimalCycle (z : ℕ →₀ SteenrodAlgebra) : Prop :=
  d1Free z = 0 ∧ ∀ r : ℕ, steenrodAugmentation (z r) = 0

/-- Adams 1960, §4.2 (pp. 87–89): for all `i ≤ j` with `j ≠ i + 1` there is a minimal
cycle `z_{i,j} = Sq^{2^i} c_j + ∑_{r<j} b_r c_r ∈ C₁` of internal degree `2^i + 2^j`.
By Lemma 2.2.2 the coefficient `Sq^{2^i}` of `c_j` ensures `(h_i h_j)(θ z_{i,j}) = 1`. -/
def PartialMinimalResolutionStatement : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≠ i + 1 →
    ∃ z : ℕ →₀ SteenrodAlgebra,
      IsMinimalCycle z ∧ FreeHomogDeg z (2 ^ i + 2 ^ j) ∧
        z j = SteenrodAlgebra.sq (2 ^ i) ∧ (∀ r : ℕ, j < r → z r = 0)

end HopfInvariantOne.Specs.Chapter2Ext
