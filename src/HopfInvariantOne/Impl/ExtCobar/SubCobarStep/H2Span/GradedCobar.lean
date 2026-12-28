import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn

/-!
# Associated Graded Cobar Complex for the `ξ_{n+1}`-Degree Filtration (`M2E5C4`)

Decomposes `A_{n+1}* = A_n* ⊗ ℤ₂[ξ_{n+1}]` by `ξ_{n+1}`-degree and by the
three-way augmentation split `V_A ⊕ V_B ⊕ V_{AB}`, defines the associated graded
coproduct `grComul n` (making `ξ_{n+1}` primitive) and differentials `grDiff1 n`,
`grDiff2 n`, and proves the top-degree filtration compatibility with `cobarDiff 1`
and `cobarDiff 2`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-- The `ℕ+` variable index for `ξ_{n+1}`. -/
def vIdx (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩

/-- `ξ_{n+1}`-degree of a monomial `d : ℕ+ →₀ ℕ`. -/
def monXiDeg (n : ℕ) (d : ℕ+ →₀ ℕ) : ℕ := d (vIdx n)

/-- Project a polynomial in `MilnorDual` onto its `ξ_{n+1}`-degree-`k` component. -/
noncomputable def polyDegProj (n k : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual where
  toFun p := Finsupp.filter (fun d : ℕ+ →₀ ℕ => d (vIdx n) = k) p
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

lemma coeff_polyDegProj (n k : ℕ) (p : MilnorDual) (d : ℕ+ →₀ ℕ) :
    MvPolynomial.coeff d (polyDegProj n k p) =
      if d (vIdx n) = k then MvPolynomial.coeff d p else 0 := by
  change (Finsupp.filter (fun d : ℕ+ →₀ ℕ => d (vIdx n) = k) p) d = _
  exact Finsupp.filter_apply (fun d : ℕ+ →₀ ℕ => d (vIdx n) = k) p d

lemma milnorCounit_eq_coeff_zero (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on' with
  | h1 d c =>
    change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) (MvPolynomial.monomial d c) =
      MvPolynomial.coeff 0 (MvPolynomial.monomial d c)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial, Algebra.id.map_eq_id,
      RingHom.id_apply]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg hd]
      have hex : ∃ i, d i ≠ 0 := by
        by_contra h; push_neg at h
        exact hd (Finsupp.ext h)
      rcases hex with ⟨i, hi⟩
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)]
      · simp
      · exact zero_pow hi
  | h2 p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]

lemma milnorCounit_polyDegProj (n k : ℕ) (p : MilnorDual) (hp : milnorCounit p = 0) :
    milnorCounit (polyDegProj n k p) = 0 := by
  rw [milnorCounit_eq_coeff_zero] at hp ⊢
  rw [coeff_polyDegProj, hp, ite_self]

/-- Project an element of `milnorAugIdeal` onto its `ξ_{n+1}`-degree-`k` component. -/
noncomputable def augDegProj (n k : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a := ⟨polyDegProj n k a.1, milnorCounit_polyDegProj n k a.1 a.2⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add (polyDegProj n k) _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul (polyDegProj n k) _ _

/-- `p ∈ milnorSubalg m` iff every monomial in `p.support` only uses variables `≤ m`. -/
lemma mem_milnorSubalg_iff (m : ℕ) (p : MilnorDual) :
    p ∈ milnorSubalg m ↔ ∀ d ∈ p.support, ∀ v : ℕ+, d v ≠ 0 → (v : ℕ) ≤ m := by
  constructor
  · intro hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro x ⟨k, hk1, hkm, rfl⟩ d hd v hv
      rw [xi_pos (by omega)] at hd
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
      subst hd
      have hveq : v = ⟨k, by omega⟩ := by
        by_contra hne
        exact hv (Finsupp.single_eq_of_ne (Ne.symm hne))
      rw [hveq]; exact hkm
    · intro r d hd v hv
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C] at hd
      split_ifs at hd with hd0
      · subst hd0; simp at hv
      · exact absurd rfl hd
    · intro x y _ _ hx hy d hd v hv
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
      · exact hx d h v hv
      · exact hy d h v hv
    · intro x y _ _ hx hy d hd v hv
      have hmul := MvPolynomial.support_mul x y hd
      rcases Finset.mem_add.mp hmul with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [Finsupp.add_apply] at hv
      by_cases h1 : d₁ v ≠ 0
      · exact hx d₁ hd₁ v h1
      · push_neg at h1
        exact hy d₂ hd₂ v (by omega)
  · intro hp
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    rw [MvPolynomial.monomial_eq]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    rw [Finsupp.prod]
    refine Subalgebra.prod_mem _ fun v hv => ?_
    refine Subalgebra.pow_mem _ ?_ _
    have hvm : (v : ℕ) ≤ m := hp d hd v (Finsupp.mem_support_iff.mp hv)
    have hxv : MvPolynomial.X v = xi (v : ℕ) := (xi_pos v.2).symm
    rw [hxv]
    exact Algebra.subset_adjoin ⟨(v : ℕ), v.2, hvm, rfl⟩

lemma polyDegProj_mem_milnorSubalg {m n k : ℕ} {p : MilnorDual} (hp : p ∈ milnorSubalg m) :
    polyDegProj n k p ∈ milnorSubalg m := by
  rw [mem_milnorSubalg_iff] at hp ⊢
  intro d hd v hv
  have hd' : d ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, coeff_polyDegProj] at hd
    split_ifs at hd with h
    · exact MvPolynomial.mem_support_iff.mpr hd
    · exact absurd rfl hd
  exact hp d hd' v hv

lemma polyDegProj_zero_mem_milnorSubalg {n : ℕ} {p : MilnorDual}
    (hp : p ∈ milnorSubalg (n + 1)) :
    polyDegProj n 0 p ∈ milnorSubalg n := by
  rw [mem_milnorSubalg_iff] at hp ⊢
  intro d hd v hv
  rw [MvPolynomial.mem_support_iff, coeff_polyDegProj] at hd
  split_ifs at hd with hdeg
  · have hle : (v : ℕ) ≤ n + 1 := hp d (MvPolynomial.mem_support_iff.mpr hd) v hv
    have hne : v ≠ vIdx n := by
      intro heq; rw [heq] at hv; exact hv hdeg
    have hne' : (v : ℕ) ≠ n + 1 := fun h => hne (Subtype.ext h)
    omega
  · exact absurd rfl hd

/-- Maximum `ξ_{n+1}`-degree occurring in `p : MilnorDual` (0 if `p = 0`). -/
noncomputable def polyMaxDeg (n : ℕ) (p : MilnorDual) : ℕ :=
  p.support.sup (fun d => d (vIdx n))

lemma polyDegProj_eq_zero_of_gt {n k : ℕ} {p : MilnorDual} (hk : polyMaxDeg n p < k) :
    polyDegProj n k p = 0 := by
  ext d
  rw [coeff_polyDegProj, MvPolynomial.coeff_zero]
  split_ifs with h
  · by_contra hne
    have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : d (vIdx n) ≤ polyMaxDeg n p := Finset.le_sup (f := fun d => d (vIdx n)) hmem
    omega
  · rfl

lemma sum_polyDegProj (n : ℕ) (p : MilnorDual) {M : ℕ} (hM : polyMaxDeg n p < M) :
    ∑ k ∈ Finset.range M, polyDegProj n k p = p := by
  ext d
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_polyDegProj]
  by_cases hd : d ∈ p.support
  · have hlt : d (vIdx n) < M :=
      lt_of_le_of_lt (Finset.le_sup (f := fun d => d (vIdx n)) hd) hM
    rw [Finset.sum_eq_single (d (vIdx n))]
    · simp
    · intro k _ hkne; simp [Ne.symm hkne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · have h0 : MvPolynomial.coeff d p = 0 := MvPolynomial.not_mem_support_iff.mp hd
    rw [h0]
    apply Finset.sum_eq_zero
    intro k _; simp [h0]

/-- Three-way augmentation projections on `milnorAugIdeal`: `V_A`, `V_B`, `V_{AB}`. -/
noncomputable def polyFilter (P : (ℕ+ →₀ ℕ) → Prop) [DecidablePred P] :
    MilnorDual →ₗ[ZMod 2] MilnorDual where
  toFun p := Finsupp.filter P p
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

noncomputable def augFilter (P : (ℕ+ →₀ ℕ) → Prop) [DecidablePred P] :
    milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a := ⟨polyFilter P a.1, by
    change milnorCounit (polyFilter P a.1) = 0
    rw [milnorCounit_eq_coeff_zero]
    change (Finsupp.filter P a.1) 0 = 0
    rw [Finsupp.filter_apply]
    have h0 : MvPolynomial.coeff 0 a.1 = 0 := by rw [← milnorCounit_eq_coeff_zero]; exact a.2
    change (if P 0 then MvPolynomial.coeff 0 a.1 else 0) = 0
    rw [h0, ite_self]⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add (polyFilter P) _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul (polyFilter P) _ _

/-- Projection onto `V_A = Ā_n*` (monomials with `ξ_{n+1}`-degree 0). -/
noncomputable def augProjA (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal :=
  augFilter (fun d => d (vIdx n) = 0)

/-- Projection onto `V_B = ℤ₂[ξ_{n+1}]⁺` (pure powers of `ξ_{n+1}`). -/
noncomputable def augProjB (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal :=
  augFilter (fun d => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0)

/-- Projection onto `V_{AB} = Ā_n* ⊗ ℤ₂[ξ_{n+1}]⁺` (mixed monomials). -/
noncomputable def augProjAB (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal :=
  augFilter (fun d => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0)

lemma augProj_split (n : ℕ) (a : milnorAugIdeal) :
    a = augProjA n a + augProjB n a + augProjAB n a := by
  apply Subtype.ext
  ext d
  simp only [Submodule.coe_add, MvPolynomial.coeff_add]
  change MvPolynomial.coeff d a.1 =
    (Finsupp.filter (fun d => d (vIdx n) = 0) a.1) d +
    (Finsupp.filter (fun d => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0) a.1) d +
    (Finsupp.filter (fun d => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0) a.1) d
  simp only [Finsupp.filter_apply]
  by_cases h1 : d (vIdx n) = 0
  · simp [h1]; rfl
  · by_cases h2 : d.erase (vIdx n) = 0
    · simp [h1, h2]; rfl
    · simp [h1, h2]; rfl

/-! ### Associated graded coproduct `grComul n` and cobar differentials -/

/-- Associated graded coproduct on `MilnorDual` making `ξ_{n+1}` primitive while
preserving `milnorComul` on all other generators `ξ_k` (`k ≠ n + 1`). -/
noncomputable def grComul (n : ℕ) :
    MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) MilnorDual MilnorDual :=
  MvPolynomial.aeval fun k : ℕ+ =>
    if k = vIdx n then
      (MvPolynomial.X k) ⊗ₜ[ZMod 2] (1 : MilnorDual) +
        (1 : MilnorDual) ⊗ₜ[ZMod 2] (MvPolynomial.X k)
    else
      milnorComul (MvPolynomial.X k)

/-- Associated graded reduced coproduct `Ā* → Ā* ⊗ Ā*`. -/
noncomputable def grBarComul (n : ℕ) :
    milnorAugIdeal →ₗ[ZMod 2] TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal :=
  (TensorProduct.map augProj augProj).comp
    ((grComul n).toLinearMap.comp milnorAugIdeal.subtype)

/-- Associated graded cobar differential `δ_gr¹ : F¹ → F²`. -/
noncomputable def grDiff1 (n : ℕ) : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 2 :=
  (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (grBarComul n))

/-- Associated graded cobar differential `δ_gr² : F² → F³`. -/
noncomputable def grDiff2 (n : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map (grDiff1 n) (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) +
  (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
    (TensorProduct.map (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1) (grBarComul n))

lemma grComul_eq_milnorComul_of_mem_subalg {n : ℕ} {p : MilnorDual}
    (hp : p ∈ milnorSubalg n) :
    grComul n p = milnorComul p := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, hk1, hkn, rfl⟩
    rw [xi_pos (by omega)]
    have hne : (⟨k, by omega⟩ : ℕ+) ≠ vIdx n := by
      intro h; have := congrArg Subtype.val h; dsimp [vIdx] at this; omega
    simp [grComul, hne]
  · intro r; simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro x y _ _ hx hy; simp [hx, hy]

lemma grComul_xi_succ (n : ℕ) :
    grComul n (xi (n + 1)) =
      xi (n + 1) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] xi (n + 1) := by
  rw [xi_pos (Nat.succ_pos n)]
  simp [grComul, vIdx]

/-! ### Degree projections on `CobarTerm 1`, `CobarTerm 2`, `CobarTerm 3` -/

/-- Degree-`D` projection on `CobarTerm 1`. -/
noncomputable def cobar1DegProj (n D : ℕ) : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augDegProj n D)

/-- Degree-`D` projection on `CobarTerm 2` (sum over `p + q = D`). -/
noncomputable def cobar2DegProj (n D : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2 :=
  ∑ p ∈ Finset.range (D + 1),
    TensorProduct.map (cobar1DegProj n p) (augDegProj n (D - p))

/-- Degree-`D` projection on `CobarTerm 3` (sum over `p + q = D`). -/
noncomputable def cobar3DegProj (n D : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  ∑ p ∈ Finset.range (D + 1),
    TensorProduct.map (cobar2DegProj n p) (augDegProj n (D - p))

/-- Degree-`D` projection on `MilnorDual ⊗ MilnorDual`. -/
noncomputable def tensor2DegProj (n D : ℕ) :
    (MilnorDual ⊗[ZMod 2] MilnorDual) →ₗ[ZMod 2] (MilnorDual ⊗[ZMod 2] MilnorDual) :=
  ∑ p ∈ Finset.range (D + 1),
    TensorProduct.map (polyDegProj n p) (polyDegProj n (D - p))

/-- Degree-`D` projection on `milnorAugIdeal ⊗ milnorAugIdeal`. -/
noncomputable def augTensor2DegProj (n D : ℕ) :
    (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) →ₗ[ZMod 2]
      (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) :=
  ∑ p ∈ Finset.range (D + 1),
    TensorProduct.map (augDegProj n p) (augDegProj n (D - p))

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span
