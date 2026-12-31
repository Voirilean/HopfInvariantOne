import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split

/-!
# Abstract Serre spectral sequence algebra for degree-6 lifting

Purely algebraic Serre spectral sequence calculation showing that for any fibration
`F --i--> E --p--> B` with a mod 2 multiplicative Serre spectral sequence `ss` satisfying
the `K(ℤ₂, 2)` low-degree cohomology pattern on `B` and `F` and the differentials
`d_2(f_3) = 0`, `d_3(f_2) = b_3`, `d_5(f_2^2) = b_5`, all intermediate `E_8^{p, q}`
(`p + q = 6`, `1 ≤ p ≤ 5`) vanish and hence `ker(i^*) ⊆ im(p^*)` in degree `6`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreAlg

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split

section Algebra

variable {B F E : Type} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E]
variable {p : C(E, B)} {i : C(F, E)}

private lemma add_self_eq_zero_of_alg {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x : R) :
    x + x = 0 := by
  have h2 : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) R) 2]
    exact (congrArg (algebraMap (ZMod 2) R) (show (2 : ZMod 2) = 0 by decide)).trans (map_zero _)
  calc
    x + x = (1 + 1) * x := by ring
    _ = (2 : R) * x := by norm_num
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma piece_next_bot (ss : FibrationSerreSS p i) {r m n : ℕ}
    (h : ss.piece r m n = ⊥) : ss.piece (r + 1) m n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rcases ss.piece_next_surj r m n y hy with ⟨x, hx, rfl⟩
  rw [h, Submodule.mem_bot] at hx
  have hx0 : x = 0 := Subtype.ext hx
  rw [hx0, map_zero]

private lemma piece_le_bot (ss : FibrationSerreSS p i) {r₁ r₂ m n : ℕ}
    (hle : r₁ ≤ r₂) (h : ss.piece r₁ m n = ⊥) : ss.piece r₂ m n = ⊥ := by
  induction r₂ with
  | zero =>
      have : r₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst this; exact h
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact h
      · exact piece_next_bot ss (ih (Nat.lt_succ_iff.mp hlt))

private lemma piece_e2_bot_of_base (ss : FibrationSerreSS p i) {m n : ℕ}
    (hB : Subsingleton (SingCohomology B m)) : ss.piece 2 m n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.span_induction (p := fun w _ => w = 0) ?_ rfl ?_ ?_ (ss.piece_e2_span m n hz)
  · rintro _ ⟨b, f, rfl⟩
    rw [Subsingleton.elim b 0, map_zero, zero_mul]
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro a x _ hx; rw [hx, smul_zero]

private lemma piece_e2_bot_of_fiber (ss : FibrationSerreSS p i) {m n : ℕ}
    (hF : Subsingleton (SingCohomology F n)) : ss.piece 2 m n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.span_induction (p := fun w _ => w = 0) ?_ rfl ?_ ?_ (ss.piece_e2_span m n hz)
  · rintro _ ⟨b, f, rfl⟩
    rw [Subsingleton.elim f 0, map_zero, mul_zero]
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro a x _ hx; rw [hx, smul_zero]

private lemma piece_e2_span_one (ss : FibrationSerreSS p i) {m n : ℕ}
    (b : SingCohomology B m) (f : SingCohomology F n)
    (hb : ∀ x, ∃ a : ZMod 2, x = a • b)
    (hf : ∀ y, ∃ a : ZMod 2, y = a • f)
    (z : ss.page 2) (hz : z ∈ ss.piece 2 m n) :
    ∃ a : ZMod 2, z = a • (ss.edgeBase m b * ss.edgeFiber n f) := by
  refine Submodule.span_induction
    (p := fun w _ => ∃ a : ZMod 2, w = a • (ss.edgeBase m b * ss.edgeFiber n f))
    ?_ ⟨0, by simp⟩ ?_ ?_ (ss.piece_e2_span m n hz)
  · rintro _ ⟨b', f', rfl⟩
    rcases hb b' with ⟨a₁, rfl⟩
    rcases hf f' with ⟨a₂, rfl⟩
    refine ⟨a₁ * a₂, ?_⟩
    rw [map_smul, map_smul, smul_mul_smul_comm]
  · rintro x y _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
    exact ⟨a₁ + a₂, by rw [add_smul]⟩
  · rintro c x _ ⟨a, rfl⟩
    exact ⟨c * a, by rw [mul_smul]⟩

private lemma piece_next_span_one (ss : FibrationSerreSS p i) {r m n : ℕ}
    (g : LinearMap.ker (ss.d r))
    (hgen : ∀ z ∈ ss.piece r m n, ∃ a : ZMod 2, z = a • g.1)
    (y : ss.page (r + 1)) (hy : y ∈ ss.piece (r + 1) m n) :
    ∃ a : ZMod 2, y = a • ss.next r g := by
  rcases ss.piece_next_surj r m n y hy with ⟨x, hx, rfl⟩
  rcases hgen x.1 hx with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hxeq : x = a • g := Subtype.ext ha
  rw [hxeq, map_smul]

private lemma ker_mul_mem (ss : FibrationSerreSS p i) {r : ℕ}
    (x y : LinearMap.ker (ss.d r)) : x.1 * y.1 ∈ LinearMap.ker (ss.d r) := by
  change ss.d r (x.1 * y.1) = 0
  have hx : ss.d r x.1 = 0 := x.2
  have hy : ss.d r y.1 = 0 := y.2
  rw [ss.d_leibniz, hx, hy, zero_mul, mul_zero, add_zero]

private lemma next_mul_eq (ss : FibrationSerreSS p i) {r : ℕ}
    (x y : LinearMap.ker (ss.d r)) :
    ss.next r ⟨x.1 * y.1, ker_mul_mem ss x y⟩ = ss.next r x * ss.next r y :=
  ss.next_mul r x y ⟨x.1 * y.1, ker_mul_mem ss x y⟩ rfl

private lemma base_ker (ss : FibrationSerreSS p i) {r m : ℕ} (hr : 2 ≤ r)
    (x : ss.page r) (hx : x ∈ ss.piece r m 0) : x ∈ LinearMap.ker (ss.d r) :=
  ss.d_piece_zero r m 0 x hx (by omega)

/-- Abstract degree-6 lifting theorem from the Serre spectral sequence. -/
theorem serre_ker6_lift (ss : FibrationSerreSS p i)
    (b₂ : SingCohomology B 2) (b₃ : SingCohomology B 3) (b₅ : SingCohomology B 5)
    (f₂ : SingCohomology F 2) (f₃ : SingCohomology F 3)
    (hB1 : Subsingleton (SingCohomology B 1))
    (hB2 : ∀ x : SingCohomology B 2, ∃ a : ZMod 2, x = a • b₂)
    (hB3 : ∀ x : SingCohomology B 3, ∃ a : ZMod 2, x = a • b₃)
    (hB4 : ∀ x : SingCohomology B 4, ∃ a : ZMod 2, x = a • cupProduct 2 2 b₂ b₂)
    (hB7 : ∀ a c : ZMod 2,
      a • cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃ + c • cupProduct 2 5 b₂ b₅ = 0 →
      a = 0 ∧ c = 0)
    (hF1 : Subsingleton (SingCohomology F 1))
    (hF2 : ∀ x : SingCohomology F 2, ∃ a : ZMod 2, x = a • f₂)
    (hF3 : ∀ x : SingCohomology F 3, ∃ a : ZMod 2, x = a • f₃)
    (hF4 : ∀ x : SingCohomology F 4, ∃ a : ZMod 2, x = a • cupProduct 2 2 f₂ f₂)
    (hd2_f3 : ss.d 2 (ss.edgeFiber 3 f₃) = 0)
    (hd3_f2 : ∀ (hf₂ : ss.edgeFiber 2 f₂ ∈ LinearMap.ker (ss.d 2))
                (hb₃ : ss.edgeBase 3 b₃ ∈ LinearMap.ker (ss.d 2)),
      ss.d 3 (ss.next 2 ⟨ss.edgeFiber 2 f₂, hf₂⟩) = ss.next 2 ⟨ss.edgeBase 3 b₃, hb₃⟩)
    (hd5_f2sq : ∀ (x₂ : LinearMap.ker (ss.d 2)) (x₃ : LinearMap.ker (ss.d 3))
                  (x₄ : LinearMap.ker (ss.d 4))
                  (y₂ : LinearMap.ker (ss.d 2)) (y₃ : LinearMap.ker (ss.d 3))
                  (y₄ : LinearMap.ker (ss.d 4)),
      x₂.1 = ss.edgeFiber 4 (cupProduct 2 2 f₂ f₂) →
      x₃.1 = ss.next 2 x₂ → x₄.1 = ss.next 3 x₃ →
      y₂.1 = ss.edgeBase 5 b₅ →
      y₃.1 = ss.next 2 y₂ → y₄.1 = ss.next 3 y₃ →
      ss.d 5 (ss.next 4 x₄) = ss.next 4 y₄)
    (c : SingCohomology E 6) (hc : cohomologyMap i 6 c = 0) :
    ∃ w : SingCohomology B 6, c = cohomologyMap p 6 w := by
  -- Vanishing of q = 1 row and p = 1 column
  have hq1_e2 : ∀ m, ss.piece 2 m 1 = ⊥ := fun m => piece_e2_bot_of_fiber ss hF1
  have hq1_ge : ∀ r m, 2 ≤ r → ss.piece r m 1 = ⊥ := fun r m hr => piece_le_bot ss hr (hq1_e2 m)
  have h15_e8 : ss.piece 8 1 5 = ⊥ := piece_le_bot ss (by omega) (piece_e2_bot_of_base ss hB1)
  have h51_e8 : ss.piece 8 5 1 = ⊥ := hq1_ge 8 5 (by omega)
  -- Basic E_2 kernel elements
  have hdb₂ : ss.edgeBase 2 b₂ ∈ LinearMap.ker (ss.d 2) :=
    base_ker ss (by omega) _ (ss.edgeBase_mem 2 b₂)
  have hdb₃ : ss.edgeBase 3 b₃ ∈ LinearMap.ker (ss.d 2) :=
    base_ker ss (by omega) _ (ss.edgeBase_mem 3 b₃)
  have hdb₄ : ss.edgeBase 4 (cupProduct 2 2 b₂ b₂) ∈ LinearMap.ker (ss.d 2) :=
    base_ker ss (by omega) _ (ss.edgeBase_mem 4 _)
  have hdb₅ : ss.edgeBase 5 b₅ ∈ LinearMap.ker (ss.d 2) :=
    base_ker ss (by omega) _ (ss.edgeBase_mem 5 b₅)
  have hdf₂ : ss.edgeFiber 2 f₂ ∈ LinearMap.ker (ss.d 2) := by
    change ss.d 2 (ss.edgeFiber 2 f₂) = 0
    have hmem := ss.d_piece 2 0 2 _ (ss.edgeFiber_mem 2 f₂) (by omega)
    rw [hq1_e2 2, Submodule.mem_bot] at hmem
    exact hmem
  have hdf₃ : ss.edgeFiber 3 f₃ ∈ LinearMap.ker (ss.d 2) := hd2_f3
  -- Helper: next 2 is injective on edgeBase 7
  have hnext2_base7_inj : ∀ (u : SingCohomology B 7)
      (hu : ss.edgeBase 7 u ∈ LinearMap.ker (ss.d 2)),
      ss.next 2 ⟨ss.edgeBase 7 u, hu⟩ = 0 → u = 0 := by
    intro u hu h0
    rw [ss.next_ker] at h0
    rcases ss.d_range_piece 2 7 0 _ (ss.edgeBase_mem 7 u) h0 with hzero | ⟨_, z, hz, hdz⟩
    · exact ss.edgeBase_inj 7 (by rw [hzero, map_zero])
    · rw [hq1_e2 5, Submodule.mem_bot] at hz
      subst hz
      rw [map_zero] at hdz
      exact ss.edgeBase_inj 7 (by rw [← hdz, map_zero])
  -- Step 1: E_4^{3,3} = 0 (hence E_8^{3,3} = 0)
  have h33_e4 : ss.piece 4 3 3 = ⊥ := by
    let g33_2 : LinearMap.ker (ss.d 2) :=
      ⟨ss.edgeBase 3 b₃ * ss.edgeFiber 3 f₃,
        ker_mul_mem ss ⟨_, hdb₃⟩ ⟨_, hdf₃⟩⟩
    have h33_e3_span : ∀ y ∈ ss.piece 3 3 3, ∃ a : ZMod 2, y = a • ss.next 2 g33_2 :=
      piece_next_span_one ss g33_2 (piece_e2_span_one ss b₃ f₃ hB3 hF3)
    have hd3_f3 : ss.d 3 (ss.next 2 ⟨ss.edgeFiber 3 f₃, hdf₃⟩) = 0 := by
      have hmem := ss.d_piece 3 0 3 _
        (ss.next_piece 2 0 3 ⟨ss.edgeFiber 3 f₃, hdf₃⟩ (ss.edgeFiber_mem 3 f₃)) (by omega)
      rw [hq1_ge 3 3 (by omega), Submodule.mem_bot] at hmem
      exact hmem
    have hg33_im : ss.next 2 g33_2 ∈ LinearMap.range (ss.d 3) := by
      refine ⟨ss.next 2 ⟨ss.edgeFiber 2 f₂, hdf₂⟩ * ss.next 2 ⟨ss.edgeFiber 3 f₃, hdf₃⟩, ?_⟩
      rw [ss.d_leibniz, hd3_f2 hdf₂ hdb₃, hd3_f3, mul_zero, add_zero]
      exact (next_mul_eq ss ⟨_, hdb₃⟩ ⟨_, hdf₃⟩).symm
    rw [Submodule.eq_bot_iff]
    intro w hw
    rcases ss.piece_next_surj 3 3 3 w hw with ⟨z, hz, rfl⟩
    rcases h33_e3_span z.1 hz with ⟨a, ha⟩
    rw [ss.next_ker, ha]
    exact Submodule.smul_mem _ a hg33_im
  have h33_e8 : ss.piece 8 3 3 = ⊥ := piece_le_bot ss (by omega) h33_e4
  -- Step 2: E_4^{4,2} = 0 (hence E_8^{4,2} = 0)
  let g42_2 : LinearMap.ker (ss.d 2) :=
    ⟨ss.edgeBase 4 (cupProduct 2 2 b₂ b₂) * ss.edgeFiber 2 f₂,
      ker_mul_mem ss ⟨_, hdb₄⟩ ⟨_, hdf₂⟩⟩
  have h42_e3_span : ∀ y ∈ ss.piece 3 4 2, ∃ a : ZMod 2, y = a • ss.next 2 g42_2 :=
    piece_next_span_one ss g42_2 (piece_e2_span_one ss (cupProduct 2 2 b₂ b₂) f₂ hB4 hF2)
  have hd3_b4 : ss.d 3 (ss.next 2 ⟨ss.edgeBase 4 (cupProduct 2 2 b₂ b₂), hdb₄⟩) = 0 :=
    base_ker ss (by omega) _ (ss.next_piece 2 4 0 ⟨_, hdb₄⟩ (ss.edgeBase_mem 4 _))
  have hb43_ker : ss.edgeBase 7 (cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃) ∈ LinearMap.ker (ss.d 2) :=
    base_ker ss (by omega) _ (ss.edgeBase_mem 7 _)
  have hd3_g42 : ss.d 3 (ss.next 2 g42_2) =
      ss.next 2 ⟨ss.edgeBase 7 (cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃), hb43_ker⟩ := by
    have hmul : ss.next 2 g42_2 =
        ss.next 2 ⟨ss.edgeBase 4 (cupProduct 2 2 b₂ b₂), hdb₄⟩ *
        ss.next 2 ⟨ss.edgeFiber 2 f₂, hdf₂⟩ :=
      next_mul_eq ss ⟨_, hdb₄⟩ ⟨_, hdf₂⟩
    rw [hmul, ss.d_leibniz, hd3_b4, zero_mul, zero_add, hd3_f2 hdf₂ hdb₃]
    rw [← next_mul_eq ss ⟨_, hdb₄⟩ ⟨_, hdb₃⟩]
    congr 1; apply Subtype.ext; exact (ss.edgeBase_mul 4 3 _ _).symm
  have h42_e4 : ss.piece 4 4 2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rcases ss.piece_next_surj 3 4 2 w hw with ⟨z, hz, rfl⟩
    rcases h42_e3_span z.1 hz with ⟨a, ha⟩
    have hdz : ss.d 3 z.1 = 0 := z.2
    rw [ha, map_smul, hd3_g42] at hdz
    rcases zmod2_cases a with rfl | rfl
    · have hz0 : z = 0 := Subtype.ext (by simpa using ha)
      rw [hz0, map_zero]
    · simp only [one_smul] at hdz
      have h0 := hnext2_base7_inj _ hb43_ker hdz
      have hcontra := (hB7 1 0 (by simpa using h0)).1
      exact absurd hcontra (by decide)
  have h42_e8 : ss.piece 8 4 2 = ⊥ := piece_le_bot ss (by omega) h42_e4
  -- Step 3: E_6^{2,4} = 0 (hence E_8^{2,4} = 0)
  have hf2sq_e2 : ss.edgeFiber 4 (cupProduct 2 2 f₂ f₂) ∈ LinearMap.ker (ss.d 2) := by
    rw [ss.edgeFiber_mul 2 2 f₂ f₂]
    exact ker_mul_mem ss ⟨_, hdf₂⟩ ⟨_, hdf₂⟩
  let x₂ : LinearMap.ker (ss.d 2) := ⟨ss.edgeFiber 4 (cupProduct 2 2 f₂ f₂), hf2sq_e2⟩
  have hx₂_d3 : ss.next 2 x₂ ∈ LinearMap.ker (ss.d 3) := by
    change ss.d 3 (ss.next 2 x₂) = 0
    have hmul : ss.next 2 x₂ =
        ss.next 2 ⟨ss.edgeFiber 2 f₂, hdf₂⟩ * ss.next 2 ⟨ss.edgeFiber 2 f₂, hdf₂⟩ :=
      ss.next_mul 2 ⟨_, hdf₂⟩ ⟨_, hdf₂⟩ x₂ (ss.edgeFiber_mul 2 2 f₂ f₂)
    rw [hmul, ss.d_leibniz, mul_comm (ss.next 2 ⟨ss.edgeFiber 2 f₂, hdf₂⟩)]
    exact add_self_eq_zero_of_alg _
  let x₃ : LinearMap.ker (ss.d 3) := ⟨ss.next 2 x₂, hx₂_d3⟩
  have hx₃_d4 : ss.next 3 x₃ ∈ LinearMap.ker (ss.d 4) := by
    change ss.d 4 (ss.next 3 x₃) = 0
    have hmem := ss.d_piece 4 0 4 _
      (ss.next_piece 3 0 4 x₃ (ss.next_piece 2 0 4 x₂ (ss.edgeFiber_mem 4 _))) (by omega)
    rw [hq1_ge 4 4 (by omega), Submodule.mem_bot] at hmem
    exact hmem
  let x₄ : LinearMap.ker (ss.d 4) := ⟨ss.next 3 x₃, hx₃_d4⟩
  let b₂_2 : LinearMap.ker (ss.d 2) := ⟨ss.edgeBase 2 b₂, hdb₂⟩
  let b₂_3 : LinearMap.ker (ss.d 3) :=
    ⟨ss.next 2 b₂_2, base_ker ss (by omega) _ (ss.next_piece 2 2 0 b₂_2 (ss.edgeBase_mem 2 b₂))⟩
  let b₂_4 : LinearMap.ker (ss.d 4) :=
    ⟨ss.next 3 b₂_3, base_ker ss (by omega) _
      (ss.next_piece 3 2 0 b₂_3 (ss.next_piece 2 2 0 b₂_2 (ss.edgeBase_mem 2 b₂)))⟩
  let y₂ : LinearMap.ker (ss.d 2) := ⟨ss.edgeBase 5 b₅, hdb₅⟩
  let y₃ : LinearMap.ker (ss.d 3) :=
    ⟨ss.next 2 y₂, base_ker ss (by omega) _ (ss.next_piece 2 5 0 y₂ (ss.edgeBase_mem 5 b₅))⟩
  let y₄ : LinearMap.ker (ss.d 4) :=
    ⟨ss.next 3 y₃, base_ker ss (by omega) _
      (ss.next_piece 3 5 0 y₃ (ss.next_piece 2 5 0 y₂ (ss.edgeBase_mem 5 b₅)))⟩
  let g24_2 : LinearMap.ker (ss.d 2) :=
    ⟨ss.edgeBase 2 b₂ * ss.edgeFiber 4 (cupProduct 2 2 f₂ f₂), ker_mul_mem ss b₂_2 x₂⟩
  let g24_3 : LinearMap.ker (ss.d 3) :=
    ⟨ss.next 2 g24_2, by
      have hm := next_mul_eq ss b₂_2 x₂
      show ss.d 3 (ss.next 2 g24_2) = 0
      rw [hm]; exact ker_mul_mem ss b₂_3 x₃⟩
  let g24_4 : LinearMap.ker (ss.d 4) :=
    ⟨ss.next 3 g24_3, by
      have hm : ss.next 3 g24_3 = ss.next 3 b₂_3 * ss.next 3 x₃ :=
        ss.next_mul 3 b₂_3 x₃ g24_3 (next_mul_eq ss b₂_2 x₂)
      show ss.d 4 (ss.next 3 g24_3) = 0
      rw [hm]; exact ker_mul_mem ss b₂_4 x₄⟩
  have h24_e5_span : ∀ y ∈ ss.piece 5 2 4, ∃ a : ZMod 2, y = a • ss.next 4 g24_4 :=
    piece_next_span_one ss g24_4
      (piece_next_span_one ss g24_3
        (piece_next_span_one ss g24_2
          (piece_e2_span_one ss b₂ (cupProduct 2 2 f₂ f₂) hB2 hF4)))
  let hb25_2 : LinearMap.ker (ss.d 2) :=
    ⟨ss.edgeBase 7 (cupProduct 2 5 b₂ b₅), base_ker ss (by omega) _ (ss.edgeBase_mem 7 _)⟩
  let hb25_3 : LinearMap.ker (ss.d 3) :=
    ⟨ss.next 2 hb25_2, base_ker ss (by omega) _ (ss.next_piece 2 7 0 hb25_2 (ss.edgeBase_mem 7 _))⟩
  let hb25_4 : LinearMap.ker (ss.d 4) :=
    ⟨ss.next 3 hb25_3, base_ker ss (by omega) _
      (ss.next_piece 3 7 0 hb25_3 (ss.next_piece 2 7 0 hb25_2 (ss.edgeBase_mem 7 _)))⟩
  have hd5_g24 : ss.d 5 (ss.next 4 g24_4) = ss.next 4 hb25_4 := by
    have hg4 : ss.next 4 g24_4 = ss.next 4 b₂_4 * ss.next 4 x₄ :=
      ss.next_mul 4 b₂_4 x₄ g24_4 (ss.next_mul 3 b₂_3 x₃ g24_3 (next_mul_eq ss b₂_2 x₂))
    have hdb2_5 : ss.d 5 (ss.next 4 b₂_4) = 0 :=
      base_ker ss (by omega) _
        (ss.next_piece 4 2 0 b₂_4
          (ss.next_piece 3 2 0 b₂_3 (ss.next_piece 2 2 0 b₂_2 (ss.edgeBase_mem 2 b₂))))
    rw [hg4, ss.d_leibniz, hdb2_5, zero_mul, zero_add,
        hd5_f2sq x₂ x₃ x₄ y₂ y₃ y₄ rfl rfl rfl rfl rfl rfl]
    have hprod2 : hb25_2.1 = b₂_2.1 * y₂.1 := ss.edgeBase_mul 2 5 b₂ b₅
    have hprod3 : hb25_3.1 = b₂_3.1 * y₃.1 := ss.next_mul 2 b₂_2 y₂ hb25_2 hprod2
    have hprod4 : hb25_4.1 = b₂_4.1 * y₄.1 := ss.next_mul 3 b₂_3 y₃ hb25_3 hprod3
    exact (ss.next_mul 4 b₂_4 y₄ hb25_4 hprod4).symm
  have hb25_e5_ne : ss.next 4 hb25_4 ≠ 0 := by
    intro h0
    rw [ss.next_ker] at h0
    have hb25_4_zero : hb25_4.1 = 0 := by
      have hmem4 : hb25_4.1 ∈ ss.piece 4 7 0 :=
        ss.next_piece 3 7 0 hb25_3 (ss.next_piece 2 7 0 hb25_2 (ss.edgeBase_mem 7 _))
      rcases ss.d_range_piece 4 7 0 _ hmem4 h0 with hz | ⟨_, z, hz, hdz⟩
      · exact hz
      · rw [h33_e4, Submodule.mem_bot] at hz
        rw [hz, map_zero] at hdz; exact hdz.symm
    change ss.next 3 hb25_3 = 0 at hb25_4_zero
    rw [ss.next_ker] at hb25_4_zero
    have hmem3 : hb25_3.1 ∈ ss.piece 3 7 0 :=
      ss.next_piece 2 7 0 hb25_2 (ss.edgeBase_mem 7 _)
    have hex : ∃ a : ZMod 2,
        ss.next 2 hb25_2 =
          a • ss.next 2 ⟨ss.edgeBase 7 (cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃), hb43_ker⟩ := by
      rcases ss.d_range_piece 3 7 0 _ hmem3 hb25_4_zero with hz | ⟨_, z, hz, hdz⟩
      · exact ⟨0, by rw [zero_smul]; exact hz⟩
      · rcases h42_e3_span z hz with ⟨a, rfl⟩
        exact ⟨a, by change hb25_3.1 = _; rw [← hdz, map_smul, hd3_g42]⟩
    rcases hex with ⟨a, ha⟩
    have hdiff_ker :
        ss.edgeBase 7 (a • cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃ +
          (1 : ZMod 2) • cupProduct 2 5 b₂ b₅) ∈ LinearMap.ker (ss.d 2) :=
      base_ker ss (by omega) _ (ss.edgeBase_mem 7 _)
    have hdiff_zero :
        ss.next 2 ⟨ss.edgeBase 7 (a • cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃ +
          (1 : ZMod 2) • cupProduct 2 5 b₂ b₅), hdiff_ker⟩ = 0 := by
      have heq :
          (⟨ss.edgeBase 7 (a • cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃ +
            (1 : ZMod 2) • cupProduct 2 5 b₂ b₅), hdiff_ker⟩ : LinearMap.ker (ss.d 2)) =
          a • ⟨ss.edgeBase 7 (cupProduct 4 3 (cupProduct 2 2 b₂ b₂) b₃), hb43_ker⟩ + hb25_2 := by
        apply Subtype.ext
        simp [map_add, map_smul, hb25_2]
      rw [heq, map_add, map_smul, ← ha]
      exact add_self_eq_zero_of_alg _
    have hlin := hnext2_base7_inj _ hdiff_ker hdiff_zero
    exact absurd (hB7 a 1 hlin).2 (by decide)
  have h24_e6 : ss.piece 6 2 4 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rcases ss.piece_next_surj 5 2 4 w hw with ⟨z, hz, rfl⟩
    rcases h24_e5_span z.1 hz with ⟨a, ha⟩
    have hdz : ss.d 5 z.1 = 0 := z.2
    rw [ha, map_smul, hd5_g24] at hdz
    rcases zmod2_cases a with rfl | rfl
    · have hz0 : z = 0 := Subtype.ext (by simpa using ha)
      rw [hz0, map_zero]
    · simp only [one_smul] at hdz
      exact absurd hdz hb25_e5_ne
  have h24_e8 : ss.piece 8 2 4 = ⊥ := piece_le_bot ss (by omega) h24_e6
  -- Final step: apply Serre SS convergence in degree 6
  refine ss.ker_incl_subset_im_proj 6 c hc ?_
  intro m n hmn hm1 hm6
  have hcases : (m = 1 ∧ n = 5) ∨ (m = 2 ∧ n = 4) ∨ (m = 3 ∧ n = 3) ∨
      (m = 4 ∧ n = 2) ∨ (m = 5 ∧ n = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h15_e8
  · exact h24_e8
  · exact h33_e8
  · exact h42_e8
  · exact h51_e8

end Algebra

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreAlg
