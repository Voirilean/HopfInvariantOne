import HopfInvariantOne.Specs.Chapter2ExtBundles

namespace HopfInvariantOne.Impl.Chapter2Ext.Representatives

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles

private theorem add_self_mod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • z = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private theorem mStarOne_mem_mStarPiece (k : ℕ) : mStarOne k ∈ mStarPiece k 0 := by
  refine Submodule.subset_span ⟨0, by simp [mStarDeg], rfl⟩

private theorem mStarTwo_mem_mStarPiece (k : ℕ) : mStarTwo k ∈ mStarPiece k (2 ^ k) := by
  refine Submodule.subset_span ⟨1, ?_, rfl⟩
  simp [mStarDeg]

private theorem xi_one_weightedHomogeneous :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
  have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨1, by omega⟩ : ℕ+)
  have hdeg : milnorVarDeg ⟨1, by omega⟩ = 1 := by simp [milnorVarDeg]
  rw [hdeg] at h
  rwa [← xi_pos (by omega)] at h

private theorem xi_one_pow_weightedHomogeneous (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1 ^ (2 ^ i)) (2 ^ i) := by
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 :=
    xi_one_weightedHomogeneous
  have h2 := MvPolynomial.IsWeightedHomogeneous.pow h1 (2 ^ i)
  simpa using h2

private theorem xiOnePowTwo_mem_augDegreePiece (i : ℕ) :
    xiOnePowTwo i ∈ augDegreePiece (2 ^ i) := by
  show (xiOnePowTwo i).1 ∈ milnorDegreePiece (2 ^ i)
  exact xi_one_pow_weightedHomogeneous i

private theorem hCocycle_mem_cobarDegreePiece (i : ℕ) :
    hCocycle i ∈ cobarDegreePiece 1 (2 ^ i) := by
  refine Submodule.subset_span
    ⟨0, 2 ^ i, by omega, (1 : ZMod 2), ?_, xiOnePowTwo i,
      xiOnePowTwo_mem_augDegreePiece i, rfl⟩
  simp [cobarDegreePiece]

private theorem hCocycle_diff (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  change (((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2)) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
  exact TensorProduct.zero_tmul _ _

private theorem hPairCocycle_eq_tmul (i j : ℕ) :
    hPairCocycle i j = hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j := rfl

private theorem hPairCocycle_mem_cobarDegreePiece (i j : ℕ) :
    hPairCocycle i j ∈ cobarDegreePiece 2 (2 ^ i + 2 ^ j) := by
  rw [hPairCocycle_eq_tmul i j]
  refine Submodule.subset_span
    ⟨2 ^ i, 2 ^ j, rfl, hCocycle i, hCocycle_mem_cobarDegreePiece i,
      xiOnePowTwo j, xiOnePowTwo_mem_augDegreePiece j, rfl⟩

private theorem cobarTermCast_zero {m n : ℕ} (h : m = n) :
    cobarTermCast h (0 : CobarTerm m) = 0 := by
  subst h
  rfl

private theorem hPairCocycle_diff (i j : ℕ) : cobarDiff 2 (hPairCocycle i j) = 0 := by
  have h := cobarDiff_cobarMul 1 1 (hCocycle i) (hCocycle j)
  rw [hCocycle_diff i, hCocycle_diff j] at h
  have h0 : cobarMul 2 1 (0 : CobarTerm 2) (hCocycle j) = 0 := by
    rw [LinearMap.map_zero, LinearMap.zero_apply]
  rw [h0, cobarTermCast_zero, zero_add] at h
  simpa [hPairCocycle] using h

private theorem cobarMul_one_one_tmul (u : CobarTerm 1) (z : milnorAugIdeal) :
    cobarMul 1 1 u ((1 : ZMod 2) ⊗ₜ[ZMod 2] z : CobarTerm 1) =
      u ⊗ₜ[ZMod 2] z := by
  change ((1 : ZMod 2) • u) ⊗ₜ[ZMod 2] z = u ⊗ₜ[ZMod 2] z
  rw [one_smul]

private theorem cobarDiff_cobarMul_one_one (i : ℕ) (y : CobarTerm 1) :
    cobarDiff 2 (cobarMul 1 1 (hCocycle i) y) =
      cobarMul 1 2 (hCocycle i) (cobarDiff 1 y) := by
  have h := cobarDiff_cobarMul 1 1 (hCocycle i) y
  rw [hCocycle_diff i] at h
  have h0 : cobarMul 2 1 (0 : CobarTerm 2) y = 0 := by
    rw [LinearMap.map_zero, LinearMap.zero_apply]
  rw [h0, cobarTermCast_zero, zero_add] at h
  simpa using h

private theorem cobarMul_one_two_hPair (i j l : ℕ) :
    cobarMul 1 2 (hCocycle i) (hPairCocycle j l) =
      hPairCocycle i j ⊗ₜ[ZMod 2] xiOnePowTwo l := by
  change (cobarMul 1 1 (hCocycle i) (hCocycle j)) ⊗ₜ[ZMod 2] xiOnePowTwo l =
    hPairCocycle i j ⊗ₜ[ZMod 2] xiOnePowTwo l
  rfl

private theorem cobarMul_two_one_hCocycle (x : CobarTerm 2) (l : ℕ) :
    cobarMul 2 1 x (hCocycle l) = x ⊗ₜ[ZMod 2] xiOnePowTwo l := by
  change ((1 : ZMod 2) • x) ⊗ₜ[ZMod 2] xiOnePowTwo l = x ⊗ₜ[ZMod 2] xiOnePowTwo l
  rw [one_smul]

private theorem cobarMul_one_one_mem_piece {a b : ℕ} {u : CobarTerm 1}
    (hu : u ∈ cobarDegreePiece 1 a) {v : CobarTerm 1}
    (hv : v ∈ cobarDegreePiece 1 b) :
    cobarMul 1 1 u v ∈ cobarDegreePiece 2 (a + b) := by
  refine Submodule.span_induction
    (p := fun v _ => cobarMul 1 1 u v ∈ cobarDegreePiece 2 (a + b)) ?_ ?_ ?_ ?_ hv
  · intro x hx
    rcases hx with ⟨i, j, hij, y, hy, z, hz, rfl⟩
    by_cases hi : i = 0
    · subst hi
      have hjb : j = b := by omega
      subst hjb
      have hy_eq : (y ⊗ₜ[ZMod 2] z : CobarTerm 1) =
          y • ((1 : ZMod 2) ⊗ₜ[ZMod 2] z : CobarTerm 1) := by
        fin_cases y <;> simp
      have hbase : cobarMul 1 1 u ((1 : ZMod 2) ⊗ₜ[ZMod 2] z : CobarTerm 1) ∈
          cobarDegreePiece 2 (a + j) := by
        rw [cobarMul_one_one_tmul]
        exact Submodule.subset_span ⟨a, j, rfl, u, hu, z, hz, rfl⟩
      rw [hy_eq, map_smul]
      exact Submodule.smul_mem _ y hbase
    · have hbot : cobarDegreePiece 0 i = ⊥ := by simp [cobarDegreePiece, hi]
      have hy0 : y = 0 := by
        have : y ∈ (⊥ : Submodule (ZMod 2) (CobarTerm 0)) := by simpa [hbot] using hy
        simpa using this
      subst hy0
      rw [TensorProduct.zero_tmul]
      simp
  · simp
  · intro x y _ _ ihx ihy
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro c x _ ihx
    rw [map_smul]
    exact Submodule.smul_mem _ c ihx

private theorem mCochain_tmul_mem_piece {k s i j : ℕ} {f : MStar k} {w : CobarTerm s}
    (hf : f ∈ mStarPiece k i) (hw : w ∈ cobarDegreePiece s j) :
    f ⊗ₜ[ZMod 2] w ∈ mCochainPiece k s (i + j) :=
  Submodule.subset_span ⟨i, j, f, w, rfl, hf, hw, rfl⟩

private theorem pre1_cocycle (k : ℕ) (hB : Basic k) (hNP : NullPairData k) :
    IsCocycle1 k ((mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) +
      (mStarOne k ⊗ₜ[ZMod 2] hNP.wPair)) := by
  unfold IsCocycle1
  rw [map_add, hB.diff_mStarTwo 1 (hCocycle (k - 1)), hB.diff_mStarOne 1 hNP.wPair]
  rw [hCocycle_diff, hNP.wPair_diff, hPairCocycle_eq_tmul]
  simp only [map_zero, TensorProduct.tmul_zero, add_zero]
  exact add_self_mod2 _

private theorem pre1_degree (k : ℕ) (hNP : NullPairData k) :
    ((mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) +
      (mStarOne k ⊗ₜ[ZMod 2] hNP.wPair)) ∈
      mCochainPiece k 1 (2 ^ k + 2 ^ (k - 1)) := by
  refine Submodule.add_mem _ ?_ ?_
  · exact mCochain_tmul_mem_piece (mStarTwo_mem_mStarPiece k)
      (hCocycle_mem_cobarDegreePiece (k - 1))
  · have h := mCochain_tmul_mem_piece (f := mStarOne k) (w := hNP.wPair)
      (mStarOne_mem_mStarPiece k) hNP.wPair_degree
    have hd : 0 + (2 ^ (k - 1) + 2 ^ k) = 2 ^ k + 2 ^ (k - 1) := by omega
    simpa [hd] using h

private theorem pre1_image (k : ℕ) (hB : Basic k) (hNP : NullPairData k) :
    i2StarCochain k 1 ((mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) +
      (mStarOne k ⊗ₜ[ZMod 2] hNP.wPair)) =
      mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1) := by
  rw [map_add, hB.i2Star_mStarTwo 1 (hCocycle (k - 1))]
  have hk0 : i2StarCochain k 1 (mStarOne k ⊗ₜ[ZMod 2] hNP.wPair) = 0 := by
    change i2StarCochain k 1 (jStarCochain k 1 hNP.wPair) = 0
    exact hB.i2Star_jStar 1 hNP.wPair
  rw [hk0, add_zero]

private theorem pre2_cocycle (k : ℕ) (hB : Basic k) (hNP : NullPairData k)
    (i : Ext2PreIdx k) :
    IsCocycle2 k ((mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)) +
      (mStarOne k ⊗ₜ[ZMod 2] cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair)) := by
  unfold IsCocycle2
  rw [map_add, hB.diff_mStarTwo 2 (hPairCocycle (i : ℕ) (k - 1)),
    hB.diff_mStarOne 2 (cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair)]
  rw [hPairCocycle_diff, cobarDiff_cobarMul_one_one, hNP.wPair_diff,
    cobarMul_one_two_hPair]
  simp only [map_zero, TensorProduct.tmul_zero, add_zero]
  exact add_self_mod2 _

private theorem pre2_degree (k : ℕ) (hNP : NullPairData k) (i : Ext2PreIdx k) :
    ((mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)) +
      (mStarOne k ⊗ₜ[ZMod 2] cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair)) ∈
    mCochainPiece k 2 (2 ^ (i : ℕ) + 2 ^ k + 2 ^ (k - 1)) := by
  refine Submodule.add_mem _ ?_ ?_
  · have h := mCochain_tmul_mem_piece (mStarTwo_mem_mStarPiece k)
        (hPairCocycle_mem_cobarDegreePiece (i : ℕ) (k - 1))
    have hd : 2 ^ k + (2 ^ (i : ℕ) + 2 ^ (k - 1)) =
        2 ^ (i : ℕ) + 2 ^ k + 2 ^ (k - 1) := by omega
    simpa [hd] using h
  · have hc := cobarMul_one_one_mem_piece (hCocycle_mem_cobarDegreePiece (i : ℕ))
        hNP.wPair_degree
    have h := mCochain_tmul_mem_piece
        (f := mStarOne k) (w := cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair)
        (mStarOne_mem_mStarPiece k) hc
    have hd : 0 + (2 ^ (i : ℕ) + (2 ^ (k - 1) + 2 ^ k)) =
        2 ^ (i : ℕ) + 2 ^ k + 2 ^ (k - 1) := by omega
    simpa [hd] using h

private theorem pre2_image (k : ℕ) (hB : Basic k) (hNP : NullPairData k)
    (i : Ext2PreIdx k) :
    i2StarCochain k 2 ((mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)) +
      (mStarOne k ⊗ₜ[ZMod 2] cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair)) =
      mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1) := by
  rw [map_add, hB.i2Star_mStarTwo 2 (hPairCocycle (i : ℕ) (k - 1))]
  have hk0 : i2StarCochain k 2 (mStarOne k ⊗ₜ[ZMod 2]
      cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair) = 0 := by
    change i2StarCochain k 2 (jStarCochain k 2 _) = 0
    exact hB.i2Star_jStar 2 _
  rw [hk0, add_zero]

private theorem pre2'_cocycle (k : ℕ) (hB : Basic k) (hNT : NullTripleData k) :
    IsCocycle2 k ((mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k) +
      (mStarOne k ⊗ₜ[ZMod 2] hNT.wTriple)) := by
  unfold IsCocycle2
  rw [map_add, hB.diff_mStarTwo 2 (hPairCocycle (k - 2) k),
    hB.diff_mStarOne 2 hNT.wTriple]
  rw [hPairCocycle_diff, hNT.wTriple_diff, cobarMul_two_one_hCocycle]
  simp only [map_zero, TensorProduct.tmul_zero, add_zero]
  exact add_self_mod2 _

private theorem pre2'_degree (k : ℕ) (hNT : NullTripleData k) :
    ((mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k) +
      (mStarOne k ⊗ₜ[ZMod 2] hNT.wTriple)) ∈
      mCochainPiece k 2 (2 ^ (k - 2) + 2 ^ (k + 1)) := by
  refine Submodule.add_mem _ ?_ ?_
  · have h := mCochain_tmul_mem_piece (mStarTwo_mem_mStarPiece k)
        (hPairCocycle_mem_cobarDegreePiece (k - 2) k)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ]
      omega
    have hd : 2 ^ k + (2 ^ (k - 2) + 2 ^ k) = 2 ^ (k - 2) + 2 ^ (k + 1) := by
      rw [hpow]
      omega
    simpa [hd] using h
  · have h := mCochain_tmul_mem_piece (f := mStarOne k) (w := hNT.wTriple)
      (mStarOne_mem_mStarPiece k) hNT.wTriple_degree
    have hd : 0 + (2 ^ (k - 2) + 2 ^ (k + 1)) =
        2 ^ (k - 2) + 2 ^ (k + 1) := by omega
    simpa [hd] using h

private theorem pre2'_image (k : ℕ) (hB : Basic k) (hNT : NullTripleData k) :
    i2StarCochain k 2 ((mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k) +
      (mStarOne k ⊗ₜ[ZMod 2] hNT.wTriple)) =
      mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k := by
  rw [map_add, hB.i2Star_mStarTwo 2 (hPairCocycle (k - 2) k)]
  have hk0 : i2StarCochain k 2 (mStarOne k ⊗ₜ[ZMod 2] hNT.wTriple) = 0 := by
    change i2StarCochain k 2 (jStarCochain k 2 hNT.wTriple) = 0
    exact hB.i2Star_jStar 2 hNT.wTriple
  rw [hk0, add_zero]

noncomputable def representatives (k : ℕ) (_hk : 2 ≤ k)
    (hB : Basic k) (_hG : Grading k) (hNP : NullPairData k) (hNT : NullTripleData k) :
    Nonempty (RepData k) := by
  refine ⟨{
    p1 := {
      pre1 := (mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1)) +
        (mStarOne k ⊗ₜ[ZMod 2] hNP.wPair)
      cocycle := pre1_cocycle k hB hNP
      degree := pre1_degree k hNP
      image := pre1_image k hB hNP }
    p2 := {
      pre2 := fun i => (mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (i : ℕ) (k - 1)) +
        (mStarOne k ⊗ₜ[ZMod 2] cobarMul 1 1 (hCocycle (i : ℕ)) hNP.wPair)
      cocycle := pre2_cocycle k hB hNP
      degree := pre2_degree k hNP
      image := pre2_image k hB hNP }
    p3 := {
      pre2' := (mStarTwo k ⊗ₜ[ZMod 2] hPairCocycle (k - 2) k) +
        (mStarOne k ⊗ₜ[ZMod 2] hNT.wTriple)
      cocycle := pre2'_cocycle k hB hNT
      degree := pre2'_degree k hNT
      image := pre2'_image k hB hNT } }⟩

end HopfInvariantOne.Impl.Chapter2Ext.Representatives
