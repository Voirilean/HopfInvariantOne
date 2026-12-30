import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.Subdiv

/-!
# Mesh Shrinkage Under Iterated Barycentric Subdivision

Proves that every barycentric subdivision preserves the dimension bound `s.card ≤ d + 1`
and shrinks the diameter of every simplex in any normed real vector space by at least
`d / (d + 1)`.
-/

open scoped BigOperators

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

/-- A finite simplicial complex has dimension bound `d` if every simplex has at most `d + 1` vertices. -/
def SimplexDimBound (C : FinSimpComplex) (d : ℕ) : Prop :=
  ∀ s : Finset C.V, C.isSimplex s → s.card ≤ d + 1

lemma sdComplex_dimBound {C : FinSimpComplex} {d : ℕ} (hd : SimplexDimBound C d) :
    SimplexDimBound (sdComplex C) d := by
  intro σ hσ
  have hinj : Set.InjOn (fun a : (sdComplex C).V => a.1.card) (σ : Set (sdComplex C).V) := by
    intro a ha b hb hcard
    apply Subtype.ext
    rcases hσ a ha b hb with hab | hba
    · exact Finset.eq_of_subset_of_card_le hab hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hba hcard.le).symm
  have hsub : σ.image (fun a : (sdComplex C).V => a.1.card) ⊆ Finset.Icc 1 (d + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr a.2.1, hd a.1 a.2.2⟩
  calc σ.card
      = (σ.image (fun a : (sdComplex C).V => a.1.card)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (d + 1)).card := Finset.card_le_card hsub
    _ = d + 1 := by simp

lemma sdIter_dimBound : ∀ (r : ℕ) {C : FinSimpComplex} {d : ℕ},
    SimplexDimBound C d → SimplexDimBound (sdIter r C) d
  | 0, _, _, hd => hd
  | r + 1, _, _, hd => sdComplex_dimBound (sdIter_dimBound r hd)

/-- Affine evaluation of a point `b : Polyhedron C` at vertex positions `p : C.V → E`. -/
noncomputable def evalPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : FinSimpComplex) (p : C.V → E) (b : Polyhedron C) : E :=
  ∑ v : C.V, b.1 v • p v

/-- Barycenters of vertices of `sdComplex C` under `p : C.V → E`. -/
noncomputable def sdPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : FinSimpComplex) (p : C.V → E) (a : (sdComplex C).V) : E :=
  ((a.1.card : ℝ)⁻¹) • ∑ v ∈ a.1, p v

lemma evalPoly_sdPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : FinSimpComplex) (p : C.V → E) (b : Polyhedron (sdComplex C)) :
    evalPoly (sdComplex C) (sdPoints C p) b = evalPoly C p (sdEmb C b) := by
  unfold evalPoly sdPoints
  change ∑ a : (sdComplex C).V, b.1 a • (((a.1.card : ℝ)⁻¹) • ∑ v ∈ a.1, p v) =
    ∑ v : C.V, (∑ a : (sdComplex C).V, b.1 a * sdVertexBary C a v) • p v
  have h1 : ∀ a : (sdComplex C).V,
      b.1 a • (((a.1.card : ℝ)⁻¹) • ∑ v ∈ a.1, p v) =
      ∑ v : C.V, (b.1 a * sdVertexBary C a v) • p v := by
    intro a
    rw [Finset.smul_sum, Finset.smul_sum]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ a.1)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      unfold sdVertexBary
      rw [if_pos hv, one_div, smul_smul]
    · intro v _ hv
      unfold sdVertexBary
      rw [if_neg hv, mul_zero, zero_smul]
  calc ∑ a : (sdComplex C).V, b.1 a • (((a.1.card : ℝ)⁻¹) • ∑ v ∈ a.1, p v)
      = ∑ a : (sdComplex C).V, ∑ v : C.V, (b.1 a * sdVertexBary C a v) • p v :=
        Finset.sum_congr rfl fun a _ => h1 a
    _ = ∑ v : C.V, ∑ a : (sdComplex C).V, (b.1 a * sdVertexBary C a v) • p v :=
        Finset.sum_comm
    _ = ∑ v : C.V, (∑ a : (sdComplex C).V, b.1 a * sdVertexBary C a v) • p v := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_smul.symm

/-- Iterated vertex positions of `sdIter r C` in `E`. -/
noncomputable def sdIterPoints {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ (r : ℕ) (C : FinSimpComplex), (C.V → E) → (sdIter r C).V → E
  | 0, _, p => p
  | r + 1, C, p => sdPoints (sdIter r C) (sdIterPoints r C p)

lemma evalPoly_sdIterPoints {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ (r : ℕ) (C : FinSimpComplex) (p : C.V → E) (b : Polyhedron (sdIter r C)),
      evalPoly (sdIter r C) (sdIterPoints r C p) b = evalPoly C p (sdIterEmb r C b)
  | 0, _, _, _ => rfl
  | r + 1, C, p, b => by
    change evalPoly (sdComplex (sdIter r C)) (sdPoints (sdIter r C) (sdIterPoints r C p)) b =
      evalPoly C p (sdIterEmb r C (sdEmb (sdIter r C) b))
    rw [evalPoly_sdPoints, evalPoly_sdIterPoints r C p (sdEmb (sdIter r C) b)]

/-- Single-step barycentric subdivision diameter shrinkage in any normed real vector space. -/
lemma sdPoints_diam_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : FinSimpComplex} {d : ℕ} (hd : SimplexDimBound C d)
    {p : C.V → E} {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ s : Finset C.V, C.isSimplex s → ∀ u ∈ s, ∀ v ∈ s, ‖p u - p v‖ ≤ M)
    {σ : Finset (sdComplex C).V} (hσ : (sdComplex C).isSimplex σ)
    {a b : (sdComplex C).V} (ha : a ∈ σ) (hb : b ∈ σ) :
    ‖sdPoints C p a - sdPoints C p b‖ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * M := by
  have hsub_bound : ∀ a b : (sdComplex C).V, a.1 ⊆ b.1 →
      ‖sdPoints C p b - sdPoints C p a‖ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * M := by
    intro a b hab
    have hk_pos : (0 : ℝ) < (a.1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr a.2.1)
    have hm_pos : (0 : ℝ) < (b.1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr b.2.1)
    have hcard_le : a.1.card ≤ b.1.card := Finset.card_le_card hab
    have hm_le : b.1.card ≤ d + 1 := hd b.1 b.2.2
    have hdiff : sdPoints C p b - sdPoints C p a =
        ((b.1.card : ℝ)⁻¹) • ∑ v ∈ b.1 \ a.1, (p v - sdPoints C p a) := by
      unfold sdPoints
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub]
      have hsplit : ∑ v ∈ b.1 \ a.1, p v = (∑ v ∈ b.1, p v) - ∑ v ∈ a.1, p v :=
        eq_sub_of_add_eq (Finset.sum_sdiff hab)
      rw [hsplit, smul_sub, smul_smul, Finset.card_sdiff hab, Nat.cast_sub hcard_le]
      rw [smul_smul]
      set S_a : E := ∑ v ∈ a.1, p v
      set S_b : E := ∑ v ∈ b.1, p v
      have hcoef : ((b.1.card : ℝ)⁻¹ * ((b.1.card : ℝ) - (a.1.card : ℝ)) * (a.1.card : ℝ)⁻¹) =
          (a.1.card : ℝ)⁻¹ - (b.1.card : ℝ)⁻¹ := by
        field_simp [hk_pos.ne', hm_pos.ne']
        left; ring
      rw [hcoef, sub_smul]
      abel
    have hterm : ∀ v ∈ b.1 \ a.1, ‖p v - sdPoints C p a‖ ≤ M := by
      intro v hv
      have hvb : v ∈ b.1 := (Finset.mem_sdiff.mp hv).1
      have hrew : p v - sdPoints C p a = ((a.1.card : ℝ)⁻¹) • ∑ u ∈ a.1, (p v - p u) := by
        unfold sdPoints
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
        rw [inv_mul_cancel₀ hk_pos.ne', one_smul]
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      calc (a.1.card : ℝ)⁻¹ * ‖∑ u ∈ a.1, (p v - p u)‖
          ≤ (a.1.card : ℝ)⁻¹ * ∑ u ∈ a.1, ‖p v - p u‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
        _ ≤ (a.1.card : ℝ)⁻¹ * ∑ _u ∈ a.1, M := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk_pos.le)
            exact Finset.sum_le_sum fun u hu => hp b.1 b.2.2 v hvb u (hab hu)
        _ = M := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (b.1.card : ℝ)⁻¹ * ‖∑ v ∈ b.1 \ a.1, (p v - sdPoints C p a)‖
        ≤ (b.1.card : ℝ)⁻¹ * ∑ v ∈ b.1 \ a.1, ‖p v - sdPoints C p a‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (b.1.card : ℝ)⁻¹ * ∑ _v ∈ b.1 \ a.1, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hm_pos.le)
      _ = (((b.1.card : ℝ) - (a.1.card : ℝ)) / (b.1.card : ℝ)) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff hab, Nat.cast_sub hcard_le]
          ring
      _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          have hk1 : (1 : ℝ) ≤ (a.1.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr a.2.1
          have hmd : (b.1.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hm_le
          have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          rw [div_le_div_iff₀ hm_pos hd1]
          nlinarith
  rcases hσ a ha b hb with hab | hba
  · rw [norm_sub_rev]; exact hsub_bound a b hab
  · exact hsub_bound b a hba

/-- Iterated barycentric subdivision diameter bound. -/
lemma sdIterPoints_diam_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (r : ℕ) {C : FinSimpComplex} {d : ℕ}, SimplexDimBound C d →
    ∀ {p : C.V → E} {M : ℝ}, 0 ≤ M →
    (∀ s : Finset C.V, C.isSimplex s → ∀ u ∈ s, ∀ v ∈ s, ‖p u - p v‖ ≤ M) →
    ∀ {σ : Finset (sdIter r C).V}, (sdIter r C).isSimplex σ →
    ∀ {a b : (sdIter r C).V}, a ∈ σ → b ∈ σ →
    ‖sdIterPoints r C p a - sdIterPoints r C p b‖ ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ r * M
  | 0, _, _, _, _, _, _, hp, _, hσ, _, _, ha, hb => by
    simpa [sdIterPoints] using hp _ hσ _ ha _ hb
  | r + 1, C, d, hd, p, M, hM, hp, σ, hσ, a, b, ha, hb => by
    have hM' : 0 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ r * M := by positivity
    have hstep := sdPoints_diam_le (sdIter_dimBound r hd) hM'
      (fun s hs u hu v hv => sdIterPoints_diam_le r hd hM hp hs hu hv) hσ ha hb
    calc ‖sdIterPoints (r + 1) C p a - sdIterPoints (r + 1) C p b‖
        ≤ ((d : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) / ((d : ℝ) + 1)) ^ r * M) := hstep
      _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ (r + 1) * M := by ring

/-- Standard basis vertex positions in `C.V → ℝ`. -/
noncomputable def stdBasis (C : FinSimpComplex) (v : C.V) : C.V → ℝ :=
  Pi.single v (1 : ℝ)

lemma evalPoly_stdBasis (C : FinSimpComplex) (b : Polyhedron C) :
    evalPoly C (stdBasis C) b = b.1 := by
  ext v
  unfold evalPoly stdBasis
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro h; exact (h (Finset.mem_univ v)).elim

lemma stdBasis_diam_le_one (C : FinSimpComplex) (u v : C.V) :
    ‖stdBasis C u - stdBasis C v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1)]
  intro w
  simp only [Pi.sub_apply, stdBasis]
  by_cases h1 : w = u <;> by_cases h2 : w = v
  · subst h1; subst h2; simp
  · subst h1; simp [Pi.single_eq_of_ne h2]
  · subst h2; simp [Pi.single_eq_of_ne h1]
  · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

/-- A single vertex `{a}` is always a simplex of `sdComplex C`, giving a vertex point in `Polyhedron`. -/
noncomputable def sdPolyVertex (C : FinSimpComplex) (a : (sdComplex C).V) :
    Polyhedron (sdComplex C) :=
  ⟨stdBasis (sdComplex C) a,
    fun w => by
      unfold stdBasis
      by_cases h : w = a
      · subst h; simp
      · simp [Pi.single_eq_of_ne h],
    by simp [stdBasis],
    by
      have hsupp : Finset.univ.filter
          (fun w : (sdComplex C).V => (0 : ℝ) < stdBasis (sdComplex C) a w) = {a} := by
        ext w
        unfold stdBasis
        by_cases h : w = a
        · subst h; simp
        · simp [Pi.single_eq_of_ne h, h]
      rw [hsupp]
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact Or.inl Finset.Subset.rfl⟩

/-- Distance from `sdIterEmb (r + 1) C b` to the image of any vertex `w ∈ polySupp b` is at most
`(d / (d + 1)) ^ (r + 1)`. -/
lemma dist_sdIterEmb_vertex_le {C : FinSimpComplex} {d : ℕ} (hd : SimplexDimBound C d)
    (r : ℕ) (b : Polyhedron (sdIter (r + 1) C)) {w : (sdIter (r + 1) C).V} (hw : w ∈ polySupp b) :
    dist (sdIterEmb (r + 1) C b) (sdIterEmb (r + 1) C (sdPolyVertex (sdIter r C) w)) ≤
      ((d : ℝ) / ((d : ℝ) + 1)) ^ (r + 1) := by
  change ‖(sdIterEmb (r + 1) C b).1 - (sdIterEmb (r + 1) C (sdPolyVertex (sdIter r C) w)).1‖ ≤ _
  rw [← evalPoly_stdBasis C (sdIterEmb (r + 1) C b),
      ← evalPoly_stdBasis C (sdIterEmb (r + 1) C (sdPolyVertex (sdIter r C) w)),
      ← evalPoly_sdIterPoints (r + 1) C (stdBasis C) b,
      ← evalPoly_sdIterPoints (r + 1) C (stdBasis C) (sdPolyVertex (sdIter r C) w)]
  have hw_eval : evalPoly (sdIter (r + 1) C) (sdIterPoints (r + 1) C (stdBasis C))
      (sdPolyVertex (sdIter r C) w) = sdIterPoints (r + 1) C (stdBasis C) w := by
    unfold evalPoly sdPolyVertex stdBasis
    rw [Finset.sum_eq_single w]
    · simp
    · intro a _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ w)).elim
  rw [hw_eval]
  have hsub : evalPoly (sdIter (r + 1) C) (sdIterPoints (r + 1) C (stdBasis C)) b -
      sdIterPoints (r + 1) C (stdBasis C) w =
      ∑ a : (sdIter (r + 1) C).V,
        b.1 a • (sdIterPoints (r + 1) C (stdBasis C) a - sdIterPoints (r + 1) C (stdBasis C) w) := by
    unfold evalPoly
    have hsum1 : ∑ a : (sdIter (r + 1) C).V, b.1 a • sdIterPoints (r + 1) C (stdBasis C) w =
        sdIterPoints (r + 1) C (stdBasis C) w := by
      rw [← Finset.sum_smul, b.2.2.1, one_smul]
    conv_lhs => rw [← hsum1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm
  rw [hsub]
  calc ‖∑ a : (sdIter (r + 1) C).V,
          b.1 a • (sdIterPoints (r + 1) C (stdBasis C) a - sdIterPoints (r + 1) C (stdBasis C) w)‖
      ≤ ∑ a : (sdIter (r + 1) C).V,
          ‖b.1 a • (sdIterPoints (r + 1) C (stdBasis C) a - sdIterPoints (r + 1) C (stdBasis C) w)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : (sdIter (r + 1) C).V, b.1 a * ((d : ℝ) / ((d : ℝ) + 1)) ^ (r + 1) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (b.2.1 a)]
        by_cases ha : 0 < b.1 a
        · have ha_mem : a ∈ polySupp b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
          refine mul_le_mul_of_nonneg_left ?_ (b.2.1 a)
          have hdiam := sdIterPoints_diam_le (r + 1) hd (by positivity : (0 : ℝ) ≤ 1)
            (fun _ _ u _ v _ => stdBasis_diam_le_one C u v) (polySupp_isSimplex b) ha_mem hw
          simpa using hdiam
        · have h0 : b.1 a = 0 := le_antisymm (not_lt.mp ha) (b.2.1 a)
          rw [h0, zero_mul, zero_mul]
    _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ (r + 1) := by
        rw [← Finset.sum_mul, b.2.2.1, one_mul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox
