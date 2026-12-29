import HopfInvariantOne.Specs.Chapter2ExtCorrected

/-!
# Shared bundles for card M8 (Adams 1960, Theorem 2.6.2, corrected internal degrees)

Interface bundles used by the flat split of milestone `M8`:

* `Basic`: the elementary cochain calculus of the coefficient cobar complex `C^*(M(k)*)`
  (d² = 0, compatibility of `j*`, `i₂*`, `i₃*` with the differentials, the explicit
  differentials of `m₁* ⊗ w`, `m₂* ⊗ w`, `m₃* ⊗ w`, and the cocycle conditions for the
  `j*`-families);
* `Grading`: the internal-degree gradings of `F(A*)`, `M(k)*` and `C^*(M(k)*)`, together
  with the coordinate decomposition of a homogeneous cochain;
* `NullHomotopies`: explicit primitives of the two coboundaries needed to build the
  `i₂*`-preimage representatives, namely `h_{k-1} h_k` in `F²(A*)` and
  `h_{k-2} h_k²` in `F³(A*)` (Adams 1960, Theorem 2.5.1 relations);
* `Pre1Data`, `Pre2Data`, `Pre2PrimeData`, `RepData`: the preimage representatives
  with their cocycle, (corrected) degree and `i₂*`-image conditions;
* `Span1Statement`, `Span2Statement`, `Indep1Statement`, `Indep2Statement`: the spanning
  and linear-independence assertions of Theorem 2.6.2 in internal degrees `t < 3·2^k`.
-/

namespace HopfInvariantOne.Specs.Chapter2ExtBundles

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected

/-- Basic cochain calculus in the coefficient cobar complex `C^*(M(k)*)`. -/
structure Basic (k : ℕ) : Prop where
  /-- `d² = 0` in the coefficient cobar complex. -/
  diff_comp_diff : ∀ (s : ℕ) (z : MCochain k s),
    mCobarDiff k (s + 1) (mCobarDiff k s z) = 0
  /-- `mCobarDiff` preserves the internal-degree pieces. -/
  diff_mem_piece : ∀ (s t : ℕ) {z : MCochain k s}, z ∈ mCochainPiece k s t →
    mCobarDiff k s z ∈ mCochainPiece k (s + 1) t
  /-- The cobar differential preserves the internal-degree pieces of `F(A*)`. -/
  cobarDiff_mem_piece : ∀ (s t : ℕ) {w : CobarTerm s}, w ∈ cobarDegreePiece s t →
    cobarDiff s w ∈ cobarDegreePiece (s + 1) t
  /-- `j*` is a cochain map. -/
  jStar_diff : ∀ (s : ℕ) (w : CobarTerm s),
    mCobarDiff k s (jStarCochain k s w) =
      jStarCochain k (s + 1) (cobarDiff s w)
  /-- `i₂*` intertwines the coefficient differential with the pure cobar differential
  on the image complex. -/
  i2Star_diff : ∀ (s : ℕ) (z : MCochain k s),
    i2StarCochain k (s + 1) (mCobarDiff k s z) =
      TensorProduct.map LinearMap.id (cobarDiff s) (i2StarCochain k s z)
  /-- `i₃*` intertwines the coefficient differential with the pure cobar differential
  on the image complex. -/
  i3Star_diff : ∀ (s : ℕ) (z : MCochain k s),
    i3StarCochain k (s + 1) (mCobarDiff k s z) =
      TensorProduct.map LinearMap.id (cobarDiff s) (i3StarCochain k s z)
  /-- `i₂*` kills `j*`-cochains. -/
  i2Star_jStar : ∀ (s : ℕ) (w : CobarTerm s),
    i2StarCochain k s (jStarCochain k s w) = 0
  /-- `i₃*` kills `j*`-cochains. -/
  i3Star_jStar : ∀ (s : ℕ) (w : CobarTerm s),
    i3StarCochain k s (jStarCochain k s w) = 0
  /-- `i₂*` kills all `0`-coboundaries (the coaction term lands in `m₁* ⊗ F¹(A*)`). -/
  i2Star_diff_zero : ∀ b : MCochain k 0,
    i2StarCochain k 1 (mCobarDiff k 0 b) = 0
  /-- `i₃*` kills all `0`-coboundaries. -/
  i3Star_diff_zero : ∀ b : MCochain k 0,
    i3StarCochain k 1 (mCobarDiff k 0 b) = 0
  /-- The `j*`-classes `j^*(h_i)`, `0 ≤ i ≤ k-1`, are cocycles. -/
  jHi_cocycle : ∀ i : Fin k, IsCocycle1 k (jHiCocycle k (i : ℕ))
  /-- The `j*`-classes `j^*(h_i h_l)` are cocycles. -/
  jPair_cocycle : ∀ p : Ext2PairIdx k,
    IsCocycle2 k (jPairCocycle k (p.1.1 : ℕ) (p.1.2 : ℕ))
  /-- Differential of `m₁* ⊗ w`: only the cobar differential survives. -/
  diff_mStarOne : ∀ (s : ℕ) (w : CobarTerm s),
    mCobarDiff k s (mStarOne k ⊗ₜ[ZMod 2] w) =
      mStarOne k ⊗ₜ[ZMod 2] cobarDiff s w
  /-- Differential of `m₂* ⊗ w`: the coaction term appends `ξ₁^{2^k}`. -/
  diff_mStarTwo : ∀ (s : ℕ) (w : CobarTerm s),
    mCobarDiff k s (mStarTwo k ⊗ₜ[ZMod 2] w) =
      (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
        (mStarTwo k ⊗ₜ[ZMod 2] cobarDiff s w)
  /-- Differential of `m₃* ⊗ w`: the coaction term appends `ξ₁^{2^{k+1}}`. -/
  diff_mStarThree : ∀ (s : ℕ) (w : CobarTerm s),
    mCobarDiff k s (mStarThree k ⊗ₜ[ZMod 2] w) =
      (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) +
        (mStarThree k ⊗ₜ[ZMod 2] cobarDiff s w)
  /-- `i₂*` fixes the `m₂* ⊗ w` tensors. -/
  i2Star_mStarTwo : ∀ (s : ℕ) (w : CobarTerm s),
    i2StarCochain k s (mStarTwo k ⊗ₜ[ZMod 2] w) = mStarTwo k ⊗ₜ[ZMod 2] w
  /-- `i₃*` fixes the `m₃* ⊗ w` tensors. -/
  i3Star_mStarThree : ∀ (s : ℕ) (w : CobarTerm s),
    i3StarCochain k s (mStarThree k ⊗ₜ[ZMod 2] w) = mStarThree k ⊗ₜ[ZMod 2] w

/-- Internal-degree grading properties of `F(A*)`, `M(k)*` and `C^*(M(k)*)`. -/
structure Grading (k : ℕ) : Prop where
  /-- The internal-degree pieces `cobarDegreePiece s t` form an internal direct sum of
  `F^s(A*)`. -/
  cobarDecomp : ∀ s : ℕ,
    Nonempty (DirectSum.Decomposition (fun t => cobarDegreePiece (s := s) t))
  /-- The pieces `mCochainPiece k s t` form an internal direct sum of `C^s(M(k)*)`. -/
  mCochainDecomp : ∀ s : ℕ,
    Nonempty (DirectSum.Decomposition (fun t => mCochainPiece k s t))
  /-- The pieces `mStarPiece k t` form an internal direct sum of `M(k)*`. -/
  mStarDecomp : Nonempty (DirectSum.Decomposition (fun t => mStarPiece k t))
  /-- A homogeneous coboundary has a homogeneous primitive. -/
  homog_coboundary : ∀ (s t : ℕ) {w : CobarTerm (s + 1)},
    w ∈ cobarDegreePiece (s + 1) t → w ∈ LinearMap.range (cobarDiff s) →
      ∃ u : CobarTerm s, u ∈ cobarDegreePiece s t ∧ cobarDiff s u = w
  /-- Coordinate decomposition of a homogeneous cochain with respect to the basis
  `(m₁*, m₂*, m₃*)` of `M(k)*`, compatible with the internal-degree grading. -/
  coord_mem_piece : ∀ (s t : ℕ) (z : MCochain k s), z ∈ mCochainPiece k s t →
    ∃ w : Fin 3 → CobarTerm s,
      z = (mStarOne k ⊗ₜ[ZMod 2] w 0) + (mStarTwo k ⊗ₜ[ZMod 2] w 1) +
            (mStarThree k ⊗ₜ[ZMod 2] w 2) ∧
        w 0 ∈ cobarDegreePiece s t ∧
        w 1 ∈ cobarDegreePiece s (t - 2 ^ k) ∧
        w 2 ∈ cobarDegreePiece s (t - 2 ^ (k + 1)) ∧
        (t < 2 ^ k → w 1 = 0) ∧
        (t < 2 ^ (k + 1) → w 2 = 0)

/-- Primitive of the Adams cobar coboundary `h_{k-1} h_k = 0` in `H²(A)`:
a homogeneous element `wPair ∈ F¹(A*)` with
`δ wPair = [ξ₁^{2^{k-1}} | ξ₁^{2^k}]` (Adams 1960, Lemma 2.5.4 / Theorem 2.5.1(2)). -/
structure NullPairData (k : ℕ) : Type where
  wPair : CobarTerm 1
  wPair_diff : cobarDiff 1 wPair = hPairCocycle (k - 1) k
  wPair_degree : wPair ∈ cobarDegreePiece 1 (2 ^ (k - 1) + 2 ^ k)

/-- Primitive of the Adams cobar coboundary `h_{k-2} h_k² = 0` in `H³(A)`:
a homogeneous element `wTriple ∈ F²(A*)` with
`δ wTriple = [ξ₁^{2^{k-2}} | ξ₁^{2^k} | ξ₁^{2^k}]`
(Adams 1960, Theorem 2.5.1(3), relation `h_{i+2}² h_i = 0`). -/
structure NullTripleData (k : ℕ) : Type where
  wTriple : CobarTerm 2
  wTriple_diff : cobarDiff 2 wTriple =
    cobarMul 2 1 (hPairCocycle (k - 2) k) (hCocycle k)
  wTriple_degree : wTriple ∈ cobarDegreePiece 2 (2 ^ (k - 2) + 2 ^ (k + 1))

/-- Data of the `i₂*`-preimage representative `(i₂*)⁻¹ h_{k-1}^{(2)}`. -/
structure Pre1Data (k : ℕ) : Type where
  pre1 : MCochain k 1
  cocycle : IsCocycle1 k pre1
  degree : pre1 ∈ mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1))
  image : i2StarCochain k 1 pre1 = mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)

/-- Data of the `i₂*`-preimage representatives `(i₂*)⁻¹ (h_i h_{k-1})^{(2)}`. -/
structure Pre2Data (k : ℕ) : Type where
  pre2 : Ext2PreIdx k → MCochain k 2
  cocycle : ∀ i : Ext2PreIdx k, IsCocycle2 k (pre2 i)
  degree : ∀ i : Ext2PreIdx k, pre2 i ∈
    mCochainPiece k 2 (2 ^ (i : ℕ) + 2 ^ k + 2 ^ (k - 1))
  image : ∀ i : Ext2PreIdx k, i2StarCochain k 2 (pre2 i) =
    mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)

/-- Data of the `i₂*`-preimage representative `(i₂*)⁻¹ (h_{k-2} h_k)^{(2)}`. -/
structure Pre2PrimeData (k : ℕ) : Type where
  pre2' : MCochain k 2
  cocycle : IsCocycle2 k pre2'
  degree : pre2' ∈ mCochainPiece k 2 (2 ^ (k - 2) + 2 ^ (k + 1))
  image : i2StarCochain k 2 pre2' = mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k

/-- The combined datum of the three `i₂*`-preimage representative families. -/
structure RepData (k : ℕ) : Type where
  p1 : Pre1Data k
  p2 : Pre2Data k
  p3 : Pre2PrimeData k

/-- The `Theorem262Data` assembled from a `RepData`. -/
def packData (k : ℕ) (r : RepData k) : Theorem262Data k where
  pre1 := r.p1.pre1
  pre2 := r.p2.pre2
  pre2' := r.p3.pre2'

/-- Spanning of `Ext_A^{1,t}(M(k), ℤ₂)` in dimensions `t < 3·2^k` for the datum
assembled from `r`. -/
def Span1Statement (k : ℕ) (r : RepData k) : Prop :=
  ∀ t : ℕ, t < 3 * 2 ^ k →
    ∀ z : MCochain k 1, IsCocycle1 k z → z ∈ mCochainPiece k 1 t →
      ∃ (μ : Ext1Idx k → ZMod 2) (b : MCochain k 0),
        z = (∑ i, μ i • ext1Family k (packData k r) i) + mCobarDiff k 0 b

/-- Spanning of `Ext_A^{2,t}(M(k), ℤ₂)` in dimensions `t < 3·2^k` for the datum
assembled from `r`. -/
def Span2Statement (k : ℕ) (r : RepData k) : Prop :=
  ∀ t : ℕ, t < 3 * 2 ^ k →
    ∀ z : MCochain k 2, IsCocycle2 k z → z ∈ mCochainPiece k 2 t →
      ∃ (μ : Ext2Idx k → ZMod 2) (b : MCochain k 1),
        z = (∑ i, μ i • ext2Family k (packData k r) i) + mCobarDiff k 1 b

/-- Linear independence of the `Ext¹` family modulo coboundaries. -/
def Indep1Statement (k : ℕ) (r : RepData k) : Prop :=
  ∀ μ : Ext1Idx k → ZMod 2,
    (∃ b : MCochain k 0,
      mCobarDiff k 0 b = ∑ i, μ i • ext1Family k (packData k r) i) →
      ∀ i, μ i = 0

/-- Linear independence of the `Ext²` family modulo coboundaries. -/
def Indep2Statement (k : ℕ) (r : RepData k) : Prop :=
  ∀ μ : Ext2Idx k → ZMod 2,
    (∃ b : MCochain k 1,
      mCobarDiff k 1 b = ∑ i, μ i • ext2Family k (packData k r) i) →
      ∀ i, μ i = 0

/-- Combined linear-independence statement of Theorem 2.6.2. -/
def IndependenceStatement (k : ℕ) (r : RepData k) : Prop :=
  Indep1Statement k r ∧ Indep2Statement k r

end HopfInvariantOne.Specs.Chapter2ExtBundles
