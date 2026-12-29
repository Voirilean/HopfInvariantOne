import HopfInvariantOne.Specs.SecOpsAlgSpanPart2Dual
import HopfInvariantOne.Specs.SecOpsAlgSpanPart2
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import HopfInvariantOne.Impl.Chapter2Ext.Basic

/-!
# Milnor duality bridge (`M10L_SECOPS_ALG_SPAN_P2B`)

We prove `DualSpanningExactness → TopCoefficientSpanningPart2`
(Adams 1960, §4.2): the dual exactness of the contractions `∂_r` on the Milnor
dual `A* = ℤ₂[ξ₁, ξ₂, ...]` implies the top-coefficient spanning clause for the
Steenrod algebra `A`.

The bridge uses a Milnor pairing `P : A* →ₗ A →ₗ ℤ₂` satisfying
`MilnorPairingProps` (card `M1`), the duality identity
`P (dualPartial r p) a = P p (a * Sq^{2^r})`, and the fact that `dualPartial r p`
annihilates the span `expandSpan n (2^m)` whenever `∂_r p = 0` for all `2^r ≤ 2^m`.
The concluding linear-algebra step is the finite-dimensional (in fact general)
double-annihilator identity `(W^⊥)^⊥ = W` for the perfect degreewise pairing.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Bridge

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.SecOpsAlgSpan

/-- Local notation for the Steenrod square `Sq^k ∈ A`. -/
private abbrev Sq (k : ℕ) : SteenrodAlgebra := HopfInvariantOne.Specs.SteenrodAlgebra.sq k

/-! ### Pairing against `Sq^k` -/

/-- For a Milnor pairing `P`, `P p (Sq^k)` is the coefficient of the monomial
`ξ₁^k` in `p` (Adams 1960, Theorem 2.4.1(iii)). -/
private lemma pairing_sq_eq_coeff
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (p : MilnorDual) (k : ℕ) :
    P p (Sq k) = xiOneCoeff k p := by
  change P p (Sq k) = MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) p
  induction p using MvPolynomial.induction_on' with
  | h1 m c =>
      have hsmul : MvPolynomial.monomial m c =
          c • MvPolynomial.monomial m (1 : ZMod 2) := by
        ext n
        simp [MvPolynomial.coeff_monomial]
      rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, hP.monomial_sq]
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
  | h2 p q hp hq =>
      simp [map_add, hp, hq]

/-! ### The dual contraction and the pairing identity -/

/-- The right contraction `(id ⊗ [ξ₁^k]) ∘ φ*` combined with the tensor-scalar
identification `A* ⊗ ℤ₂ ≅ A*`. -/
private noncomputable def dualTensor (k : ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] MilnorDual :=
  (TensorProduct.rid (ZMod 2) MilnorDual).toLinearMap.comp
    (TensorProduct.map LinearMap.id (xiOneCoeff k))

private lemma evalTensorPairing_tmul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) (p q : MilnorDual) :
    evalTensorPairing P a b (p ⊗ₜ[ZMod 2] q) = P p a * P q b := rfl

private lemma dualTensor_tmul_eq_smul (k : ℕ) (p q : MilnorDual) :
    dualTensor k (p ⊗ₜ[ZMod 2] q) = xiOneCoeff k q • p := by
  simp [dualTensor, TensorProduct.map_tmul]

private lemma pairing_dualTensor
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) (b : SteenrodAlgebra)
    (x : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    P (dualTensor k x) b = evalTensorPairing P b (Sq k) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
      rw [dualTensor_tmul_eq_smul, evalTensorPairing_tmul, pairing_sq_eq_coeff P hP q k]
      simp [smul_eq_mul, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The key duality identity: `P (∂_r p) a = P p (a · Sq^{2^r})`. -/
private lemma dualPairing
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r : ℕ) (p : MilnorDual) (b : SteenrodAlgebra) :
    P (dualPartial r p) b = P p (b * Sq (2 ^ r)) := by
  rw [hP.coprod p b (Sq (2 ^ r))]
  exact pairing_dualTensor P hP (2 ^ r) b (milnorComul p)

/-! ### Homogeneity of the dual contraction -/

/-- A weighted-homogeneous element of degree `j ≠ k` has zero `ξ₁^k`-coefficient. -/
private lemma coeff_single_one_eq_zero_of_ne
    {j k : ℕ} {q : MilnorDual} (hq : q ∈ milnorDegreePiece j) (hjk : j ≠ k) :
    MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) q = 0 := by
  by_contra h
  have hw : (Finsupp.single (1 : ℕ+) k).weight milnorVarDeg = j := hq h
  have hk : (Finsupp.single (1 : ℕ+) k).weight milnorVarDeg = k := by
    rw [Finsupp.weight_single]
    simp [milnorVarDeg]
  omega

/-- `dualTensor k` maps the bidegree-`n` tensor piece into `A*_{n-k}` when `k ≤ n`. -/
private lemma dualTensor_mem_milnorDegreePiece {n k : ℕ} (hk : k ≤ n)
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ HopfInvariantOne.Impl.Chapter2Ext.Basic.milnorTensorPiece n) :
    dualTensor k u ∈ milnorDegreePiece (n - k) := by
  refine Submodule.span_induction
    (p := fun u _ => dualTensor k u ∈ milnorDegreePiece (n - k)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, j, hij, p, hp, q, hq, rfl⟩
    by_cases hjk : j = k
    · rw [hjk] at hij
      rw [dualTensor_tmul_eq_smul]
      have hi : i = n - k := by omega
      rw [hi] at hp
      exact Submodule.smul_mem _ _ hp
    · rw [dualTensor_tmul_eq_smul,
        show xiOneCoeff k q = 0 from coeff_single_one_eq_zero_of_ne hq hjk]
      simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- `dualTensor k` vanishes on the bidegree-`n` tensor piece when `n < k`. -/
private lemma dualTensor_eq_zero_of_lt {n k : ℕ} (hkn : n < k)
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ HopfInvariantOne.Impl.Chapter2Ext.Basic.milnorTensorPiece n) :
    dualTensor k u = 0 := by
  refine Submodule.span_induction
    (p := fun u _ => dualTensor k u = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, j, hij, p, hp, q, hq, rfl⟩
    have hjk : j ≠ k := by omega
    rw [dualTensor_tmul_eq_smul,
      show xiOneCoeff k q = 0 from coeff_single_one_eq_zero_of_ne hq hjk]
    simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

private lemma dualPartial_mem_degree {n r : ℕ} {p : MilnorDual}
    (hp : p ∈ milnorDegreePiece n) (hle : 2 ^ r ≤ n) :
    dualPartial r p ∈ milnorDegreePiece (n - 2 ^ r) := by
  have hcomul : milnorComul p ∈
      HopfInvariantOne.Impl.Chapter2Ext.Basic.milnorTensorPiece n :=
    HopfInvariantOne.Impl.Chapter2Ext.Basic.milnorComul_mem_milnorTensorPiece hp
  have h := dualTensor_mem_milnorDegreePiece hle hcomul
  simpa [dualPartial, dualContraction, dualTensor] using h

private lemma dualPartial_eq_zero_of_lt {n r : ℕ} {p : MilnorDual}
    (hp : p ∈ milnorDegreePiece n) (hlt : n < 2 ^ r) :
    dualPartial r p = 0 := by
  have hcomul : milnorComul p ∈
      HopfInvariantOne.Impl.Chapter2Ext.Basic.milnorTensorPiece n :=
    HopfInvariantOne.Impl.Chapter2Ext.Basic.milnorComul_mem_milnorTensorPiece hp
  have h := dualTensor_eq_zero_of_lt hlt hcomul
  simpa [dualPartial, dualContraction, dualTensor] using h

/-! ### Orthogonality of `expandSpan` and kernels of the contractions -/

/-- If `∂_r p = 0` for all `2^r ≤ B`, then `P p` vanishes on `expandSpan n B`. -/
private lemma pairing_expandSpan_eq_zero
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {n B : ℕ} {p : MilnorDual}
    (hann : ∀ r : ℕ, 2 ^ r ≤ B → dualPartial r p = 0)
    {x : SteenrodAlgebra} (hx : x ∈ expandSpan n B) : P p x = 0 := by
  refine Submodule.span_induction (p := fun x _ => P p x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, hrB, a, ha, rfl⟩
    rw [← dualPairing P hP r p a, hann r hrB]
    simp
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro c x _ hx
    simp [map_smul, hx]

/-- If a homogeneous `q ∈ A*_d` annihilates all products `a · Sq^{2^i}`
(`a ∈ A_{d - 2^i}`, `2^i ≤ d`), then `∂_i q = 0`. -/
private lemma dualPartial_eq_zero_of_ann
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {d i : ℕ} (hle : 2 ^ i ≤ d) {q : MilnorDual}
    (hq : q ∈ milnorDegreePiece d)
    (hann : ∀ a ∈ steenrodDegreePiece (d - 2 ^ i), P q (a * Sq (2 ^ i)) = 0) :
    dualPartial i q = 0 := by
  have hdeg : dualPartial i q ∈ milnorDegreePiece (d - 2 ^ i) :=
    dualPartial_mem_degree hq hle
  have hbij :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate.milnor_pairing_bijective
      P hP (d - 2 ^ i)
  have hfun :
      (fun (p : milnorDegreePiece (d - 2 ^ i)) =>
          (P p.1).comp (steenrodDegreePiece (d - 2 ^ i)).subtype)
        ⟨dualPartial i q, hdeg⟩ =
      (fun (p : milnorDegreePiece (d - 2 ^ i)) =>
          (P p.1).comp (steenrodDegreePiece (d - 2 ^ i)).subtype)
        ⟨0, Submodule.zero_mem _⟩ := by
    ext a
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_mk,
      LinearMap.zero_apply]
    rw [dualPairing P hP i q a.1]
    simp [hann a.1 a.2]
  have h := hbij.injective hfun
  simpa using congrArg Subtype.val h

/-! ### The spanning subspace and coefficient extraction -/

/-- The degree-`d` piece of the left ideal generated by `Sq^{2^i}` for
`i ≤ J`, `i ≠ J - 1` (`2^i ≤ d`), inside the homogeneous component `A_d`. -/
private noncomputable def spanSubmodule (J d : ℕ) :
    Submodule (ZMod 2) (steenrodDegreePiece d) :=
  Submodule.span (ZMod 2)
    { x : steenrodDegreePiece d |
      ∃ i ∈ (Finset.range (J + 1)).filter (fun i => i ≠ J - 1 ∧ 2 ^ i ≤ d),
        ∃ a ∈ steenrodDegreePiece (d - 2 ^ i), (x : SteenrodAlgebra) = a * Sq (2 ^ i) }

/-- Every element of the spanning subspace admits a coefficient function `a`
with the required homogeneity and spanning formula. -/
private lemma exists_coeffs_of_mem_spanSubmodule {J d : ℕ}
    {x : steenrodDegreePiece d} (hx : x ∈ spanSubmodule J d) :
    ∃ a : ℕ → SteenrodAlgebra,
      (∀ i : ℕ, i ≤ J → i ≠ J - 1 → 2 ^ i ≤ d →
        a i ∈ steenrodDegreePiece (d - 2 ^ i)) ∧
      (x : SteenrodAlgebra) =
        ∑ i ∈ (Finset.range (J + 1)).filter (fun i => i ≠ J - 1 ∧ 2 ^ i ≤ d),
          a i * Sq (2 ^ i) := by
  classical
  refine Submodule.span_induction
    (p := fun (x : steenrodDegreePiece d) _ => ∃ a : ℕ → SteenrodAlgebra,
      (∀ i : ℕ, i ≤ J → i ≠ J - 1 → 2 ^ i ≤ d →
        a i ∈ steenrodDegreePiece (d - 2 ^ i)) ∧
      (x : SteenrodAlgebra) =
        ∑ i ∈ (Finset.range (J + 1)).filter (fun i => i ≠ J - 1 ∧ 2 ^ i ≤ d),
          a i * Sq (2 ^ i)) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨i, hi, a, ha, hxe⟩
    refine ⟨fun j => if j = i then a else 0, ?_, ?_⟩
    · intro j _ hjne hjle
      by_cases hji : j = i
      · subst hji
        simpa using ha
      · simp [hji, Submodule.zero_mem]
    · rw [hxe, Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [hji]
      · intro hni
        exact absurd hi hni
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i _ _ _
      exact Submodule.zero_mem _
    · simp
  · rintro x y _ _ ⟨a₁, ha₁, hx₁⟩ ⟨a₂, ha₂, hx₂⟩
    refine ⟨fun i => a₁ i + a₂ i, ?_, ?_⟩
    · intro i hi1 hi2 hi3
      exact Submodule.add_mem _ (ha₁ i hi1 hi2 hi3) (ha₂ i hi1 hi2 hi3)
    · rw [Submodule.coe_add, hx₁, hx₂]
      simp [add_mul, Finset.sum_add_distrib]
  · rintro c x _ ⟨a, ha, hx⟩
    refine ⟨fun i => c • a i, ?_, ?_⟩
    · intro i hi1 hi2 hi3
      exact Submodule.smul_mem _ c (ha i hi1 hi2 hi3)
    · rw [Submodule.coe_smul, hx, Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [smul_mul_assoc]

/-- Double-annihilator form of the perfect Milnor pairing: an element of `A_d`
which pairs to zero against every `q ∈ A*_d` annihilating the spanning subspace
lies in the spanning subspace. -/
private lemma mem_spanSubmodule_of_forall_pairing
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (J d : ℕ) {x : steenrodDegreePiece d}
    (h : ∀ q : MilnorDual, q ∈ milnorDegreePiece d →
      (∀ w ∈ spanSubmodule J d, P q (w : SteenrodAlgebra) = 0) →
      P q (x : SteenrodAlgebra) = 0) :
    x ∈ spanSubmodule J d := by
  classical
  let Φ : milnorDegreePiece d →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (steenrodDegreePiece d) :=
    { toFun := fun p => (P p.1).comp (steenrodDegreePiece d).subtype
      map_add' := by
        intro p q
        ext a
        simp
      map_smul' := by
        intro c p
        ext a
        simp }
  have hbij : Function.Bijective Φ := by
    simpa [Φ] using
      HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate.milnor_pairing_bijective
        P hP d
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := spanSubmodule J d)]
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  obtain ⟨p, rfl⟩ := hbij.surjective φ
  have hpann : ∀ w ∈ spanSubmodule J d, P p.1 (w : SteenrodAlgebra) = 0 := by
    intro w hw
    have hzero := (Submodule.mem_dualAnnihilator (Φ p)).mp hφ w hw
    simpa [Φ] using hzero
  have hx := h p.1 p.2 hpann
  simpa [Φ] using hx

/-! ### The bridge theorem -/

/-- `DualSpanningExactness` implies the `J ≥ 1` top-coefficient spanning clause
`TopCoefficientSpanningPart2` for any Milnor pairing `P`. -/
theorem bridge_of_pairing
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (hdual : DualSpanningExactness) :
    TopCoefficientSpanningPart2 := by
  intro J d hJ b hb hspan
  have hkey : ∀ q : MilnorDual, q ∈ milnorDegreePiece d →
      (∀ w ∈ spanSubmodule J d, P q (w : SteenrodAlgebra) = 0) →
      P q b = 0 := by
    intro q hq hqann
    have hdual_zero : ∀ i : ℕ, i ≤ J → i ≠ J - 1 → dualPartial i q = 0 := by
      intro i hiJ hine
      by_cases hle : 2 ^ i ≤ d
      · refine dualPartial_eq_zero_of_ann P hP hle hq ?_
        intro a ha
        have hmul : a * Sq (2 ^ i) ∈ steenrodDegreePiece d := by
          have hm := HopfInvariantOne.Impl.SteenrodMilnor.Grading.steenrodDegreePiece_mul_mem
            (d - 2 ^ i) (2 ^ i) ha (sq_mem_degreePiece (2 ^ i))
          rwa [Nat.sub_add_cancel hle] at hm
        have hmem : (⟨a * Sq (2 ^ i), hmul⟩ : steenrodDegreePiece d) ∈
            spanSubmodule J d := by
          refine Submodule.subset_span ?_
          refine ⟨i, ?_, a, ha, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hine, hle⟩
        have h := hqann _ hmem
        simpa using h
      · exact dualPartial_eq_zero_of_lt hq (by omega)
    have hann1 : ∀ r : ℕ, r + 2 ≤ J → dualPartial r q = 0 := by
      intro r hr
      exact hdual_zero r (by omega) (by omega)
    have hann2 : dualPartial J q = 0 := by
      exact hdual_zero J le_rfl (by omega)
    obtain ⟨p, hpdeg, hpann, hpJ⟩ := hdual J d hJ q hq hann1 hann2
    rw [← hpJ, dualPairing P hP J p b]
    refine pairing_expandSpan_eq_zero P hP (n := d + 2 ^ J) (B := 2 ^ (J - 1))
      (p := p) ?_ hspan
    intro r hr
    refine hpann r ?_
    have hrle : r ≤ J - 1 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hr
    omega
  have hmem := mem_spanSubmodule_of_forall_pairing P hP J d
    (x := ⟨b, hb⟩) hkey
  obtain ⟨a, ha, hsum⟩ := exists_coeffs_of_mem_spanSubmodule hmem
  exact ⟨a, ha, by simpa using hsum⟩

/-- **Card `M10L_SECOPS_ALG_SPAN_P2B`**: the Milnor-duality bridge from dual
contraction exactness to Adams §4.2 top-coefficient spanning. -/
theorem bridge :
    HopfInvariantOne.Specs.SecOpsAlgSpan.DualSpanningExactness →
      HopfInvariantOne.Specs.SecOpsAlgSpan.TopCoefficientSpanningPart2 := by
  intro hdual
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  exact bridge_of_pairing P hP hdual

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Bridge
