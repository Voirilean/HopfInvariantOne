import HopfInvariantOne.Specs.SpanTwoBundle
import HopfInvariantOne.Impl.ExtCobar.Main

/-!
# Graded spanning of `H²(A)` by the cocycles `h_i h_l` at the cochain level (M8G1)

Proves `HopfInvariantOne.Specs.SpanTwoBundle.H2SpanStatement k` for all `k ≥ 2`
(Adams 1960, Theorem 2.5.1(2), graded cochain-level form): given `Basic k` and
`Grading k`, every homogeneous `2`-cocycle `w ∈ cobarDegreePiece 2 s` of the cobar
complex `F(A*)` is cohomologous, via a *homogeneous* `1`-cochain of internal degree `s`,
to a `ℤ₂`-linear combination of the cocycles `hPairCocycle i l = [ξ₁^{2^i} | ξ₁^{2^l}]`
with `i ≤ l`, `l ≠ i + 1` and `2^i + 2^l = s`.

## Proof outline

1. `cobarCup_hClass`: the cup product of the classes `h_i`, `h_l` is the class of the
   concatenation cocycle `hPairCocycle i l`.
2. `exists_pair_sum_and_primitive`: by `theorem_2_5_1_part2` (spanning of `H²(A)` by the
   products `h_i h_l`, `i ≤ l`, `l ≠ i + 1`), any `2`-cocycle `w` satisfies
   `cobarDiff 1 b₀ = w + ∑_p c_p • hPairCocycle p` for a finsupp `c` and some `b₀`.
3. `projOf`: from the `DirectSum.Decomposition` of `Grading.cobarDecomp` we build the
   degree projections; they commute with `cobarDiff` (`projOf_cobarDiff`, via
   `Basic.cobarDiff_mem_piece`), fix homogeneous elements and kill the other pieces.
4. Grading refinement: projecting the equation of step 2 onto degree `s` replaces the
   full sum by its degree-`s` part and `b₀` by its degree-`s` part.
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH2

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles
open HopfInvariantOne.Specs.SpanTwoBundle
open HopfInvariantOne.Impl.ExtCobar.Main

/-! ### Degree projections attached to a `DirectSum.Decomposition` -/

/-- The `ℤ₂`-linear projection onto the `t`-th component of a `ℕ`-graded
direct-sum decomposition `dec` of `M`. -/
private noncomputable def projOf {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : ℕ → Submodule (ZMod 2) M) (dec : DirectSum.Decomposition P) (t : ℕ) :
    M →ₗ[ZMod 2] M :=
  (DirectSum.coeLinearMap P).comp ((DirectSum.lof (ZMod 2) ℕ (fun i => P i) t).comp
    ((DirectSum.component (ZMod 2) ℕ (fun i => P i) t).comp
      (DirectSum.decomposeLinearEquiv P).toLinearMap))

private lemma projOf_apply {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : ℕ → Submodule (ZMod 2) M) (dec : DirectSum.Decomposition P) (t : ℕ) (x : M) :
    projOf P dec t x =
      DirectSum.coeLinearMap P
        (DirectSum.lof (ZMod 2) ℕ (fun i => P i) t
          (DirectSum.component (ZMod 2) ℕ (fun i => P i) t
            (DirectSum.decomposeLinearEquiv P x))) := rfl

private lemma projOf_component_apply {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : ℕ → Submodule (ZMod 2) M) (t : ℕ) (y : DirectSum ℕ fun i => P i) :
    DirectSum.component (ZMod 2) ℕ (fun i => P i) t y = y t := rfl

private lemma projOf_mem {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : ℕ → Submodule (ZMod 2) M) (dec : DirectSum.Decomposition P) (t : ℕ) (x : M) :
    projOf P dec t x ∈ P t := by
  rw [projOf_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  exact Submodule.coe_mem _

private lemma projOf_eq_of_mem {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : ℕ → Submodule (ZMod 2) M) (dec : DirectSum.Decomposition P) {t : ℕ} (t' : ℕ)
    {x : M} (hx : x ∈ P t) : projOf P dec t' x = if t' = t then x else 0 := by
  have h1 : DirectSum.decomposeLinearEquiv P x =
      DirectSum.lof (ZMod 2) ℕ (fun i => P i) t ⟨x, hx⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem P hx,
      DirectSum.lof_eq_of]
  rw [projOf_apply, h1]
  by_cases h : t = t'
  · subst h
    rw [DirectSum.component.lof_self, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    simp
  · rw [projOf_component_apply]
    simp only [DirectSum.lof_eq_of]
    rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero, map_zero, if_neg (Ne.symm h)]

/-- The degree projections commute with the cobar differential (`Basic.cobarDiff_mem_piece`). -/
private lemma projOf_cobarDiff {k : ℕ} (hB : Basic k)
    (dec1 : DirectSum.Decomposition (fun t => cobarDegreePiece 1 t))
    (dec2 : DirectSum.Decomposition (fun t => cobarDegreePiece 2 t))
    (t : ℕ) (x : CobarTerm 1) :
    projOf (fun t => cobarDegreePiece 2 t) dec2 t (cobarDiff 1 x) =
      cobarDiff 1 (projOf (fun t => cobarDegreePiece 1 t) dec1 t x) := by
  letI := dec1
  refine DirectSum.Decomposition.inductionOn (ℳ := fun t => cobarDegreePiece 1 t)
    (p := fun x => projOf (fun t => cobarDegreePiece 2 t) dec2 t (cobarDiff 1 x) =
      cobarDiff 1 (projOf (fun t => cobarDegreePiece 1 t) dec1 t x))
    ?_ ?_ ?_ x
  · simp
  · intro i (y : cobarDegreePiece 1 i)
    have hy : (y : CobarTerm 1) ∈ cobarDegreePiece 1 i := y.2
    rw [projOf_eq_of_mem (fun t => cobarDegreePiece 1 t) dec1 t hy,
      projOf_eq_of_mem (fun t => cobarDegreePiece 2 t) dec2 t
        (hB.cobarDiff_mem_piece 1 i hy)]
    split_ifs <;> simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-! ### The cocycles `hPairCocycle i l` -/

private lemma xiOnePowTwo_mem_augDegreePiece (i : ℕ) :
    xiOnePowTwo i ∈ augDegreePiece (2 ^ i) := by
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
    have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨1, by omega⟩ : ℕ+)
    have hdeg : milnorVarDeg ⟨1, by omega⟩ = 1 := by simp [milnorVarDeg]
    rw [hdeg] at h
    rwa [← xi_pos (by omega)] at h
  show (xiOnePowTwo i).1 ∈ milnorDegreePiece (2 ^ i)
  simpa [xiOnePowTwo] using h1.pow (2 ^ i)

private lemma hCocycle_mem_cobarDegreePiece (i : ℕ) :
    hCocycle i ∈ cobarDegreePiece 1 (2 ^ i) := by
  refine Submodule.subset_span
    ⟨0, 2 ^ i, by omega, (1 : ZMod 2), ?_, xiOnePowTwo i,
      xiOnePowTwo_mem_augDegreePiece i, rfl⟩
  simp [cobarDegreePiece]

private lemma hCocycle_isCocycle (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
    TensorProduct.zero_tmul, add_zero]

/-- `hPairCocycle i l = [ξ₁^{2^i} | ξ₁^{2^l}]` is the tensor product of the two `1`-cocycles. -/
private lemma hPairCocycle_eq (i j : ℕ) :
    hPairCocycle i j = hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j := by
  change ((1 : ZMod 2) • hCocycle i) ⊗ₜ[ZMod 2] xiOnePowTwo j = _
  rw [one_smul]

private lemma hPairCocycle_mem_cobarDegreePiece (i j : ℕ) :
    hPairCocycle i j ∈ cobarDegreePiece 2 (2 ^ i + 2 ^ j) := by
  rw [hPairCocycle_eq]
  exact Submodule.subset_span
    ⟨2 ^ i, 2 ^ j, rfl, hCocycle i, hCocycle_mem_cobarDegreePiece i, xiOnePowTwo j,
      xiOnePowTwo_mem_augDegreePiece j, rfl⟩

private lemma hPairCocycle_isCocycle (i j : ℕ) : cobarDiff 2 (hPairCocycle i j) = 0 := by
  rw [hPairCocycle_eq]
  change ((cobarDiff 1 (hCocycle i)) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 3) +
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      ((hCocycle i) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo j)) : CobarTerm 3) = 0
  rw [hCocycle_isCocycle, TensorProduct.zero_tmul, milnorBarComul_xiOnePowTwo,
    TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]

/-- The cup product `h_i · h_l` in `H²(A)` is the class of the concatenation cocycle. -/
private lemma cobarCup_hClass (i j : ℕ) :
    cobarCup 1 1 (hClass i) (hClass j) =
      toCobarClass 2 ⟨hPairCocycle i j, hPairCocycle_isCocycle i j⟩ := rfl

/-! ### From cohomology classes back to cochains -/

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : x + x = ((2 : ZMod 2)) • x := by
    rw [show (2 : ZMod 2) = 1 + 1 by rfl, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma exists_primitive_of_eq {u v : CobarTerm 2} (hu : cobarDiff 2 u = 0)
    (hv : cobarDiff 2 v = 0)
    (h : toCobarClass 2 ⟨u, hu⟩ = toCobarClass 2 ⟨v, hv⟩) :
    ∃ b : CobarTerm 1, cobarDiff 1 b = u + v := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at h
  rw [Submodule.Quotient.eq] at h
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have h1 : cobarDiff 1 a = u - v := by
    have h1' := congrArg Subtype.val ha
    simpa using h1'
  have h2 : cobarDiff 1 a + v = u := by rw [h1]; abel
  calc cobarDiff 1 a = cobarDiff 1 a + (v + v) := by rw [add_self_zmod2, add_zero]
    _ = (cobarDiff 1 a + v) + v := by abel
    _ = u + v := by rw [h2]

/-- Ungraded form of the statement: every `2`-cocycle is a `ℤ₂`-combination of the
cocycles `hPairCocycle p` (`p : AdmPair`) up to a coboundary (Adams 1960, Theorem 2.5.1(2)). -/
private lemma exists_pair_sum_and_primitive {w : CobarTerm 2} (hw : cobarDiff 2 w = 0) :
    ∃ (c : AdmPair →₀ ZMod 2) (b : CobarTerm 1),
      cobarDiff 1 b = w + c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) := by
  have hmem : toCobarClass 2 ⟨w, hw⟩ ∈
      Submodule.span (ZMod 2)
        (Set.range (fun p : AdmPair => cobarCup 1 1 (hClass p.1.2) (hClass p.1.1))) := by
    rw [theorem_2_5_1_part2.2.2]
    trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, hc⟩
  have hX : cobarDiff 2 (c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2)) = 0 := by
    rw [Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    rw [map_smul, hPairCocycle_isCocycle, smul_zero]
  have hker : (∑ p ∈ c.support,
      (c p) • ⟨hPairCocycle p.1.1 p.1.2,
        hPairCocycle_isCocycle p.1.1 p.1.2⟩ : LinearMap.ker (cobarDiff 2)) =
      ⟨c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2), hX⟩ := by
    apply Subtype.ext
    simp [Finsupp.sum]
  have hclass : toCobarClass 2 ⟨c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2), hX⟩ =
      toCobarClass 2 ⟨w, hw⟩ := by
    rw [← hker, map_sum, ← hc]
    simp only [Finsupp.sum, map_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [cobarCup_h_comm, cobarCup_hClass]
  obtain ⟨b, hb⟩ := exists_primitive_of_eq hX hw hclass
  exact ⟨c, b, by rw [hb]; abel⟩

/-! ### Main theorem -/

/-- Graded spanning of `H²(A)` by the cocycles `h_i h_l` at the cochain level
(Adams 1960, Theorem 2.5.1(2), graded form): `H2SpanStatement k` for all `k ≥ 2`. -/
theorem h2SpanStatement (k : ℕ) (_hk : 2 ≤ k) : H2SpanStatement k := by
  intro hB hG s w hw_deg hw_coc
  obtain ⟨c, b₀, hb₀⟩ := exists_pair_sum_and_primitive hw_coc
  rcases hG.cobarDecomp 1 with ⟨dec1⟩
  rcases hG.cobarDecomp 2 with ⟨dec2⟩
  -- The degree-`s` part of the coefficient family `c`.
  let c' : AdmPair →₀ ZMod 2 := Finsupp.filter (fun p => s = 2 ^ p.1.1 + 2 ^ p.1.2) c
  have hc'supp : c'.support = {p ∈ c.support | s = 2 ^ p.1.1 + 2 ^ p.1.2} :=
    Finsupp.support_filter _ _
  have hc'filter : ∀ p ∈ c'.support, p ∈ c.support ∧ s = 2 ^ p.1.1 + 2 ^ p.1.2 := by
    intro p hp
    rw [hc'supp] at hp
    exact Finset.mem_filter.mp hp
  have hc'val : ∀ p ∈ c'.support, c' p = c p := by
    intro p hp
    rw [Finsupp.filter_apply, if_pos (hc'filter p hp).2]
  have hc'deg : ∀ p ∈ c'.support, 2 ^ p.1.1 + 2 ^ p.1.2 = s :=
    fun p hp => (hc'filter p hp).2.symm
  -- The degree-`s` part of the combination is homogeneous of degree `s`.
  have hX'mem : c'.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) ∈ cobarDegreePiece 2 s := by
    rw [Finsupp.sum]
    apply Submodule.sum_mem
    intro p hp
    rw [hc'val p hp, ← hc'deg p hp]
    exact Submodule.smul_mem _ _ (hPairCocycle_mem_cobarDegreePiece p.1.1 p.1.2)
  -- Projecting the full combination onto degree `s` yields the degree-`s` part.
  have hprojX : projOf (fun t => cobarDegreePiece 2 t) dec2 s
      (c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2)) =
      c'.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) := by
    have h1 : ∀ p : AdmPair, projOf (fun t => cobarDegreePiece 2 t) dec2 s
        (hPairCocycle p.1.1 p.1.2) =
        if s = 2 ^ p.1.1 + 2 ^ p.1.2 then hPairCocycle p.1.1 p.1.2 else 0 :=
      fun p => projOf_eq_of_mem _ _ _ (hPairCocycle_mem_cobarDegreePiece p.1.1 p.1.2)
    have h2 : ∀ p : AdmPair, c p •
        (if s = 2 ^ p.1.1 + 2 ^ p.1.2 then hPairCocycle p.1.1 p.1.2 else 0) =
        (if s = 2 ^ p.1.1 + 2 ^ p.1.2 then c p • hPairCocycle p.1.1 p.1.2 else 0) := by
      intro p
      by_cases h : s = 2 ^ p.1.1 + 2 ^ p.1.2
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, smul_zero]
    have h3 : ∑ p ∈ c'.support, c p • hPairCocycle p.1.1 p.1.2 =
        ∑ p ∈ c.support,
          (if s = 2 ^ p.1.1 + 2 ^ p.1.2 then c p • hPairCocycle p.1.1 p.1.2 else 0) := by
      rw [hc'supp, Finset.sum_filter]
    simp only [Finsupp.sum, map_sum, map_smul, h1, h2]
    rw [← h3]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hc'val p hp]
  -- Project the ungraded equation onto degree `s`.
  have hproj_eq : cobarDiff 1 (projOf (fun t => cobarDegreePiece 1 t) dec1 s b₀) =
      w + c'.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) := by
    have h := congrArg (projOf (fun t => cobarDegreePiece 2 t) dec2 s) hb₀
    rw [projOf_cobarDiff hB dec1 dec2 s b₀, map_add,
      projOf_eq_of_mem (fun t => cobarDegreePiece 2 t) dec2 s hw_deg, if_pos rfl, hprojX] at h
    exact h
  have hw_eq : w = c'.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) +
      cobarDiff 1 (projOf (fun t => cobarDegreePiece 1 t) dec1 s b₀) := by
    have h1 : cobarDiff 1 (projOf (fun t => cobarDegreePiece 1 t) dec1 s b₀) +
        c'.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) = w := by
      rw [hproj_eq]
      rw [add_assoc, add_self_zmod2, add_zero]
    rw [← h1]
    abel
  exact ⟨c', _, hc'deg, projOf_mem (fun t => cobarDegreePiece 1 t) dec1 s _, hw_eq⟩

end HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH2
