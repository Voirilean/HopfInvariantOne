import HopfInvariantOne.Specs.Chapter2Ext

/-!
# Adams 1960, Theorem 2.6.2: corrected internal degrees

The declaration `HopfInvariantOne.Specs.Chapter2Ext.Theorem262Statement` (in
`Specs/Chapter2Ext.lean`) is **false**: it was machine-refuted (card `M5`, feedback
`MACHINE_REFUTED`).  It requires the representative `pre1` of the class
`(i₂*)⁻¹ h_{k-1}^{(2)}` to lie in internal degree `2 ^ (k - 1)`, forgetting that the dual basis
element `m₂* ∈ M(k)*` has degree `2 ^ k`.

Indeed a class `x^{(2)} ∈ Ext_A^{s,t}(M₂, ℤ₂)` (Adams's convention: `x^{(i)}` is the element of
`Ext_A^{*,*}(Mᵢ, ℤ₂)` corresponding to `x ∈ Ext_A^{*,*}(ℤ₂, ℤ₂)`) is represented in the
coefficient cobar complex `C^*(M(k)*) = M(k)* ⊗ F(A*)` by `m₂* ⊗` (a representative of `x`),
whose **total** internal degree is `deg x + 2 ^ k`; likewise classes coming from `M₃` carry the
shift `deg m₃* = 2 ^ (k + 1)`.  This file therefore restates Theorem 2.6.2 with the corrected
internal degrees:

* `(i₂*)⁻¹ h_{k-1}^{(2)}` has internal degree `2 ^ (k - 1) + 2 ^ k = 3 * 2 ^ (k - 1)`;
* `(i₂*)⁻¹ (h_i h_{k-1})^{(2)}` has internal degree `2 ^ i + 2 ^ (k - 1) + 2 ^ k`;
* `(i₂*)⁻¹ (h_{k-2} h_k)^{(2)}` has internal degree `2 ^ (k - 2) + 2 ^ k + 2 ^ k
  = 2 ^ (k - 2) + 2 ^ (k + 1)`.

All these are still `< 3 * 2 ^ k` (for `k ≥ 2`), so Adams's hypothesis "in dimensions
`t < 3·2^k`" (p. 51) is respected, and every other component of the statement (cocycle
conditions, the `i₂*` preimage equations, spanning and linear independence in the coefficient
cobar complex) is unchanged.  The file also provides the non-degeneracy witnesses required of a
`SPEC`: the corrected degree piece does contain the class `m₂* ⊗ [ξ₁^{2^{k-1}}]` (positive
witness) while the refuted degree `2 ^ (k - 1)` does not (negative witness), and the conditions
cannot be satisfied by the zero datum (`conditions_pre1_ne_zero`).
-/

namespace HopfInvariantOne.Specs.Chapter2ExtCorrected

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext

/-! ### The corrected conditions of Theorem 2.6.2 -/

/-- The conditions of Adams 1960, Theorem 2.6.2 (p. 51) on a datum `D : Theorem262Data k`,
with the internal degrees of the `i₂*`-preimage classes corrected by the shift `deg m₂* = 2 ^ k`
(see the module docstring).  All assertions live in the coefficient cobar cochain model
`C^*(M(k)*) = M(k)* ⊗ F(A*)` of `Specs/Chapter2Ext.lean`. -/
structure Theorem262Conditions (k : ℕ) (D : Theorem262Data k) : Prop where
  /-- The `j*`-classes `j^*(h_i)`, `0 ≤ i ≤ k-1`, are cocycles. -/
  jHi_cocycle : ∀ i : Fin k, IsCocycle1 k (jHiCocycle k (i : ℕ))
  /-- The `j*`-classes `j^*(h_i h_l)`, `0 ≤ i ≤ l ≤ k-1`, `l ≠ i+1`, are cocycles. -/
  jPair_cocycle : ∀ p : Ext2PairIdx k, IsCocycle2 k (jPairCocycle k (p.1.1 : ℕ) (p.1.2 : ℕ))
  /-- `pre1` represents `(i₂*)⁻¹ h_{k-1}^{(2)}`, hence is a cocycle. -/
  pre1_cocycle : IsCocycle1 k D.pre1
  /-- **Corrected degree**: `(i₂*)⁻¹ h_{k-1}^{(2)}` has total internal degree
  `2 ^ (k - 1) + 2 ^ k = 3 * 2 ^ (k - 1)`. -/
  pre1_degree : D.pre1 ∈ mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1))
  /-- `pre2 i` represents `(i₂*)⁻¹ (h_i h_{k-1})^{(2)}`, hence is a cocycle. -/
  pre2_cocycle : ∀ i : Ext2PreIdx k, IsCocycle2 k (D.pre2 i)
  /-- **Corrected degree**: `(i₂*)⁻¹ (h_i h_{k-1})^{(2)}` has total internal degree
  `2 ^ i + 2 ^ (k - 1) + 2 ^ k`. -/
  pre2_degree : ∀ i : Ext2PreIdx k,
    D.pre2 i ∈ mCochainPiece k 2 (2 ^ (i : ℕ) + 2 ^ k + 2 ^ (k - 1))
  /-- `pre2'` represents `(i₂*)⁻¹ (h_{k-2} h_k)^{(2)}`, hence is a cocycle. -/
  pre2'_cocycle : IsCocycle2 k D.pre2'
  /-- **Corrected degree**: `(i₂*)⁻¹ (h_{k-2} h_k)^{(2)}` has total internal degree
  `2 ^ (k - 2) + 2 ^ k + 2 ^ k = 2 ^ (k - 2) + 2 ^ (k + 1)`. -/
  pre2'_degree : D.pre2' ∈ mCochainPiece k 2 (2 ^ (k - 2) + 2 ^ (k + 1))
  /-- The image of `pre1` under `i₂*` is the class `h_{k-1}` of the image complex
  `C^*(M₂*) ≅ {m₂* ⊗ w}` modulo coboundaries. -/
  pre1_image : ∃ b : MCochain k 0,
    i2StarCochain k 1 D.pre1 =
      (mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) +
        i2StarCochain k 1 (mCobarDiff k 0 b)
  /-- The image of `pre2 i` under `i₂*` is the class `h_i h_{k-1}` modulo coboundaries. -/
  pre2_image : ∀ i : Ext2PreIdx k, ∃ b : MCochain k 1,
    i2StarCochain k 2 (D.pre2 i) =
      (mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)) +
        i2StarCochain k 2 (mCobarDiff k 1 b)
  /-- The image of `pre2'` under `i₂*` is the class `h_{k-2} h_k` modulo coboundaries. -/
  pre2'_image : ∃ b : MCochain k 1,
    i2StarCochain k 2 D.pre2' =
      (mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k) +
        i2StarCochain k 2 (mCobarDiff k 1 b)
  /-- Spanning of `Ext_A^{1,t}(M(k), ℤ₂)` in dimensions `t < 3 * 2 ^ k`. -/
  span1 : ∀ t : ℕ, t < 3 * 2 ^ k →
    ∀ z : MCochain k 1, IsCocycle1 k z → z ∈ mCochainPiece k 1 t →
      ∃ (μ : Ext1Idx k → ZMod 2) (b : MCochain k 0),
        z = (∑ i, μ i • ext1Family k D i) + mCobarDiff k 0 b
  /-- Spanning of `Ext_A^{2,t}(M(k), ℤ₂)` in dimensions `t < 3 * 2 ^ k`. -/
  span2 : ∀ t : ℕ, t < 3 * 2 ^ k →
    ∀ z : MCochain k 2, IsCocycle2 k z → z ∈ mCochainPiece k 2 t →
      ∃ (μ : Ext2Idx k → ZMod 2) (b : MCochain k 1),
        z = (∑ i, μ i • ext2Family k D i) + mCobarDiff k 1 b
  /-- Linear independence of the `Ext¹` family modulo coboundaries. -/
  indep1 : ∀ μ : Ext1Idx k → ZMod 2,
    (∃ b : MCochain k 0, mCobarDiff k 0 b = ∑ i, μ i • ext1Family k D i) →
      ∀ i, μ i = 0
  /-- Linear independence of the `Ext²` family modulo coboundaries. -/
  indep2 : ∀ μ : Ext2Idx k → ZMod 2,
    (∃ b : MCochain k 1, mCobarDiff k 1 b = ∑ i, μ i • ext2Family k D i) →
      ∀ i, μ i = 0

/-- The statement of Adams 1960, Theorem 2.6.2 (p. 51), with corrected internal degrees
(named `Theorem262StatementCorrected` to avoid ambiguity with the refuted declaration
`HopfInvariantOne.Specs.Chapter2Ext.Theorem262Statement` when both namespaces are opened):
in dimensions `t < 3 * 2 ^ k`, `Ext_A^{1,t}(M(k), ℤ₂)` has as a basis the classes
`j^*(h_i^{(1)})` (`0 ≤ i ≤ k-1`) and `(i₂*)⁻¹ h_{k-1}^{(2)}`, and `Ext_A^{2,t}(M(k), ℤ₂)`
has as a basis the classes `j^*(h_i h_l^{(1)})` (`0 ≤ i ≤ l ≤ k-1`, `l ≠ i+1`),
`(i₂*)⁻¹(h_i h_{k-1})^{(2)}` (`0 ≤ i ≤ k-1`, `i ≠ k-2`) and `(i₂*)⁻¹(h_{k-2} h_k)^{(2)}`. -/
def Theorem262StatementCorrected (k : ℕ) (_hk : 2 ≤ k) : Prop :=
  ∃ D : Theorem262Data k, Theorem262Conditions k D

/-! ### Degree bookkeeping in the coefficient cobar complex -/

/-- `ξ₁` is weighted-homogeneous of internal degree `1` (`deg ξ₁ = 2 ^ 1 - 1 = 1`). -/
private theorem xi_one_weightedHomogeneous :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
  have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨1, by omega⟩ : ℕ+)
  have hdeg : milnorVarDeg ⟨1, by omega⟩ = 1 := by simp [milnorVarDeg]
  rw [hdeg] at h
  rwa [← xi_pos (by omega)] at h

/-- `ξ₁^{2^i}` is weighted-homogeneous of internal degree `2 ^ i`
(`deg ξ₁ = 2 ^ 1 - 1 = 1` by `milnorVarDeg`). -/
private theorem xi_one_pow_weightedHomogeneous (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1 ^ (2 ^ i)) (2 ^ i) := by
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 :=
    xi_one_weightedHomogeneous
  have h2 := MvPolynomial.IsWeightedHomogeneous.pow h1 (2 ^ i)
  simpa using h2

/-- `ξ₁^{2^i}` lies in the internal degree `2 ^ i` piece of the augmentation ideal. -/
private theorem xiOnePowTwo_mem_augDegreePiece (i : ℕ) :
    xiOnePowTwo i ∈ augDegreePiece (2 ^ i) := by
  show (xiOnePowTwo i).1 ∈ milnorDegreePiece (2 ^ i)
  exact xi_one_pow_weightedHomogeneous i

/-- The cocycle `[ξ₁^{2^i}] ∈ F¹(A*)` lies in internal degree `2 ^ i`. -/
private theorem hCocycle_mem_cobarDegreePiece (i : ℕ) :
    hCocycle i ∈ cobarDegreePiece 1 (2 ^ i) := by
  refine Submodule.subset_span
    ⟨0, 2 ^ i, by omega, (1 : ZMod 2), ?_, xiOnePowTwo i,
      xiOnePowTwo_mem_augDegreePiece i, rfl⟩
  simp [cobarDegreePiece]

/-- `m₂*` lies in the internal degree `2 ^ k` piece of `M(k)*`. -/
private theorem mStarTwo_mem_mStarPiece (k : ℕ) : mStarTwo k ∈ mStarPiece k (2 ^ k) := by
  refine Submodule.subset_span ⟨1, ?_, rfl⟩
  simp [mStarDeg]

/-- Evaluation of the augmentation ideal at `ξ_j ↦ 1` (`j ≥ 1`). -/
private noncomputable def evalAugOne : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  (MvPolynomial.aeval (fun _ : ℕ+ => (1 : ZMod 2))).toLinearMap.comp milnorAugIdeal.subtype

/-- Evaluation of a `1`-cochain of `F(A*)` obtained by evaluating its `Ā*`-factor at 1. -/
private noncomputable def evalCobar1 : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
  evalAugOne.comp (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap

/-- The linear functional `ev` on `C¹(M(k)*)` reading the `m₂*`-coordinate and evaluating the
`F¹(A*)`-factor at `1`; it detects the class `m₂* ⊗ [ξ₁^{2^i}]`. -/
private noncomputable def evMCochain (k : ℕ) : MCochain k 1 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (f : MStar k) (w : CobarTerm 1) => f 1 * evalCobar1 w)
      (fun f₁ f₂ _ => by simp [Pi.add_apply, add_mul])
      (fun r f _ => by simp [Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun f _ _ => by simp [map_add, mul_add])
      (fun r f _ => by simp [map_smul, smul_eq_mul]; ring))

private theorem evalAugOne_xiOnePowTwo (i : ℕ) : evalAugOne (xiOnePowTwo i) = 1 := by
  change MvPolynomial.aeval (fun _ : ℕ+ => (1 : ZMod 2)) (xi 1 ^ (2 ^ i)) = 1
  rw [map_pow, xi_pos (by omega), MvPolynomial.aeval_X, one_pow]

private theorem evalCobar1_hCocycle (i : ℕ) : evalCobar1 (hCocycle i) = 1 := by
  change evalAugOne
      ((TensorProduct.lid (ZMod 2) milnorAugIdeal) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i)) = 1
  rw [TensorProduct.lid_tmul, one_smul]
  exact evalAugOne_xiOnePowTwo i

/-- `ev` detects the class `m₂* ⊗ [ξ₁^{2^i}]`. -/
theorem evMCochain_mStarTwo_hCocycle (k i : ℕ) :
    evMCochain k (mStarTwo k ⊗ₜ[ZMod 2] hCocycle i) = 1 := by
  change (mStarTwo k) 1 * evalCobar1 (hCocycle i) = 1
  rw [evalCobar1_hCocycle]
  simp [mStarTwo]

/-- Any element of `M(k)*` of internal degree `< 2 ^ k` has vanishing `m₂*`-coordinate
(only `m₁*` has degree `< 2 ^ k`). -/
private theorem mStarPiece_lt_eval (k t : ℕ) (hlt : t < 2 ^ k) {f : MStar k}
    (hf : f ∈ mStarPiece k t) : f 1 = 0 := by
  let p : Submodule (ZMod 2) (MStar k) :=
    { carrier := { g | g 1 = 0 }
      add_mem' := by
        intro a b ha hb
        change a 1 = 0 at ha
        change b 1 = 0 at hb
        change a 1 + b 1 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := by
        intro r a ha
        change a 1 = 0 at ha
        change r * a 1 = 0
        rw [ha, mul_zero] }
  have hle : mStarPiece k t ≤ p := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨idx, hdeg, rfl⟩
    change (if (1 : Fin 3) = idx then (1 : ZMod 2) else 0) = 0
    have hidx : idx ≠ (1 : Fin 3) := by
      intro h
      subst h
      have h2 : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
      simp [mStarDeg] at hdeg
      omega
    simp [Ne.symm hidx]
  exact hle hf

/-- **Positive witness.** The corrected internal degree `2 ^ (k-1) + 2 ^ k` of the class
`(i₂*)⁻¹ h_{k-1}^{(2)}` is attained: the representing cochain `m₂* ⊗ [ξ₁^{2^{k-1}}]` does lie in
`mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1))`. -/
theorem mStarTwo_hCocycle_mem_degree (k : ℕ) (_hk : 1 ≤ k) :
    (mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) ∈
      mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1)) := by
  refine Submodule.subset_span
    ⟨2 ^ k, 2 ^ (k - 1), mStarTwo k, hCocycle (k - 1), by omega,
      mStarTwo_mem_mStarPiece k, hCocycle_mem_cobarDegreePiece (k - 1), rfl⟩

/-- **Positive witness (degree/preimage compatibility).** The corrected degree condition on
`pre1` is compatible with the `i₂*`-preimage equation: the cochain `m₂* ⊗ [ξ₁^{2^{k-1}}]` lies in
`mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1))` and satisfies `i₂* (pre1) = m₂* ⊗ [ξ₁^{2^{k-1}}]`, i.e.
the preimage equation of `Theorem262Conditions` holds for it with `b = 0`.  (This particular
cochain is not yet a cocycle: its coboundary is the coaction term
`m₁* ⊗ [ξ₁^{2^{k-1}} | ξ₁^{2^k}] = j^*(h_{k-1} h_k)`, which has to be cancelled by a coboundary;
such a coboundary exists because `h_k h_{k-1} = 0` in `H²(A)`, see `M2`.) -/
theorem preimage_degree_compatible (k : ℕ) (hk : 1 ≤ k) :
    ∃ pre1 : MCochain k 1,
      pre1 ∈ mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1)) ∧
        i2StarCochain k 1 pre1 = mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1) := by
  refine ⟨mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1), mStarTwo_hCocycle_mem_degree k hk, ?_⟩
  rw [i2StarCochain, TensorProduct.map_tmul]
  simp [mStarTwo]

/-- **Negative witness** (documenting the machine-refuted degree of
`Specs.Chapter2Ext.Theorem262Statement`).  The representing cochain
`m₂* ⊗ [ξ₁^{2^{k-1}}]` does **not** lie in the internal degree `2 ^ (k - 1)` piece of
`C¹(M(k)*)`: that piece is spanned by cochains of the form `m₁* ⊗ w`, all of which are killed
by `ev`, while `ev (m₂* ⊗ [ξ₁^{2^{k-1}}]) = 1`. -/
theorem mStarTwo_hCocycle_not_mem_oldDegree (k : ℕ) (hk : 1 ≤ k) :
    (mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) ∉ mCochainPiece k 1 (2 ^ (k - 1)) := by
  have hk' : k - 1 + 1 = k := by omega
  have h2 : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
    calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [hk']
      _ = 2 * 2 ^ (k - 1) := by rw [pow_succ, mul_comm]
  intro hmem
  have hle : mCochainPiece k 1 (2 ^ (k - 1)) ≤ LinearMap.ker (evMCochain k) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨i, j, f, w, hij, hf, _hw, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    change f 1 * evalCobar1 w = 0
    have hpos : (0 : ℕ) < 2 ^ (k - 1) := by positivity
    have hilt : i < 2 ^ k := by omega
    rw [mStarPiece_lt_eval k i hilt hf, zero_mul]
  have hzero := LinearMap.mem_ker.1 (hle hmem)
  rw [evMCochain_mStarTwo_hCocycle] at hzero
  exact one_ne_zero hzero

/-- `i₂*` kills every coboundary of `C⁰(M(k)*)`: the coaction term lands in
`m₁* ⊗ F¹(A*)` and `cobarDiff 0 = 0`. -/
private theorem i2Star_mCobarDiff_zero (k : ℕ) (b : MCochain k 0) :
    i2StarCochain k 1 (mCobarDiff k 0 b) = 0 := by
  induction b using TensorProduct.induction_on with
  | zero =>
      rw [LinearMap.map_zero, LinearMap.map_zero]
  | add x y hx hy =>
      rw [LinearMap.map_add, LinearMap.map_add, hx, hy, add_zero]
  | tmul f w =>
      have hdiff : mCobarDiff k 0 (f ⊗ₜ[ZMod 2] w) =
          f 1 • (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
            f 2 • (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) := by
        change mCoactionTerm k 0 (f ⊗ₜ[ZMod 2] w) +
            (TensorProduct.map LinearMap.id (cobarDiff 0)) (f ⊗ₜ[ZMod 2] w) = _
        rw [TensorProduct.map_tmul]
        change mCoactionTerm k 0 (f ⊗ₜ[ZMod 2] w) + (f ⊗ₜ[ZMod 2] (0 : CobarTerm 1)) = _
        rw [TensorProduct.tmul_zero, add_zero]
        change (f 1 • coactionTermAux k 0 k + f 2 • coactionTermAux k 0 (k + 1)) w = _
        rfl
      rw [hdiff, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
      have hm1 : ∀ v : CobarTerm 1, i2StarCochain k 1 (mStarOne k ⊗ₜ[ZMod 2] v) = 0 := by
        intro v
        change ((mStarOne k) 1 • mStarTwo k) ⊗ₜ[ZMod 2] v = 0
        have h0 : (mStarOne k) 1 = 0 := by simp [mStarOne]
        rw [h0, zero_smul, TensorProduct.zero_tmul]
      rw [hm1, hm1, smul_zero, smul_zero, add_zero]

/-- **Non-degeneracy witness.** The conditions of Theorem 2.6.2 force the new class to be
nonzero: since `i₂*` kills all coboundaries of `C⁰(M(k)*)` and `ev` detects
`m₂* ⊗ [ξ₁^{2^{k-1}}]`, the preimage equation for `pre1` forces `D.pre1 ≠ 0`.  In particular
the conditions are *not* a trivially true shell: the zero datum does not satisfy them. -/
theorem conditions_pre1_ne_zero {k : ℕ} {D : Theorem262Data k}
    (h : Theorem262Conditions k D) : D.pre1 ≠ 0 := by
  intro h0
  obtain ⟨b, hb⟩ := h.pre1_image
  rw [h0] at hb
  rw [LinearMap.map_zero, i2Star_mCobarDiff_zero, add_zero] at hb
  have hzero : evMCochain k (mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) = 0 := by
    rw [← hb, LinearMap.map_zero]
  rw [evMCochain_mStarTwo_hCocycle] at hzero
  exact one_ne_zero hzero

end HopfInvariantOne.Specs.Chapter2ExtCorrected
