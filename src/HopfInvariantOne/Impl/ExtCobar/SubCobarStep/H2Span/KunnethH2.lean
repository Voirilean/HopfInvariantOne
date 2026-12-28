import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.Filtration
import HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1

/-!
# Degree-2 Künneth Normal Form for the Associated Graded Cobar Complex (`M2E5C4`)

Proves `kunneth_h2_normal_form`: for `n ≥ 1`, `AdamsQnInvariant n`, `D ≥ 1`,
and any `ξ_{n+1}`-homogeneous 2-cochain `r ∈ cobar2Le n D` with `grDiff2 n r = 0`,
modulo `grDiff1 n (cobar1Le n D)` the cochain `r` is a sum of:
- mixed terms `[ξ_{n+1}^{2^j} | ξ₁^{2^i}]` with `2^j = D`, and
- pure `ξ_{n+1}` terms `[ξ_{n+1}^{2^k} | ξ_{n+1}^{2^j}]` with `j ≤ k` and `2^j + 2^k = D`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn
open HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1

/-! ### Section 1: Characteristic-2 helpers & three-way projection algebra -/

lemma add_self_z2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have h2 : (2 : ZMod 2) • x = 0 := by
    rw [(by decide : (2 : ZMod 2) = 0), zero_smul]
  rwa [two_smul] at h2

lemma eq_add_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x y : M} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_z2, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

lemma zmod2_eq_one_or_zero (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

/-- `ξ_{n+1}^D ∈ milnorAugIdeal` for `D ≥ 1`. -/
noncomputable def xiSuccPow (n D : ℕ) (hD : 1 ≤ D) : milnorAugIdeal :=
  ⟨xi (n + 1) ^ D, by
    change milnorCounit (xi (n + 1) ^ D) = 0
    rw [map_pow, xi_pos (Nat.succ_pos n), milnorCounit_xi_pos]
    exact zero_pow (by omega)⟩

/-- Three-way projection kind for `milnorAugIdeal = V_A ⊕ V_B ⊕ V_{AB}`. -/
inductive AugKind : Type
  | A | B | AB
  deriving DecidableEq

/-- Projection onto one of the three summands `V_A`, `V_B`, `V_{AB}`. -/
noncomputable def augProjK (n : ℕ) : AugKind → milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal
  | .A => augProjA n
  | .B => augProjB n
  | .AB => augProjAB n

lemma coeff_augProjA (n : ℕ) (a : milnorAugIdeal) (d : ℕ+ →₀ ℕ) :
    MvPolynomial.coeff d (augProjA n a).1 =
      if d (vIdx n) = 0 then MvPolynomial.coeff d a.1 else 0 := by
  change (Finsupp.filter (fun d => d (vIdx n) = 0) a.1) d = _
  exact Finsupp.filter_apply _ a.1 d

lemma coeff_augProjB (n : ℕ) (a : milnorAugIdeal) (d : ℕ+ →₀ ℕ) :
    MvPolynomial.coeff d (augProjB n a).1 =
      if d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 then MvPolynomial.coeff d a.1 else 0 := by
  change (Finsupp.filter (fun d => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0) a.1) d = _
  exact Finsupp.filter_apply _ a.1 d

lemma coeff_augProjAB (n : ℕ) (a : milnorAugIdeal) (d : ℕ+ →₀ ℕ) :
    MvPolynomial.coeff d (augProjAB n a).1 =
      if d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0 then MvPolynomial.coeff d a.1 else 0 := by
  change (Finsupp.filter (fun d => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0) a.1) d = _
  exact Finsupp.filter_apply _ a.1 d

lemma augProjK_comp (n : ℕ) (X Y : AugKind) (a : milnorAugIdeal) :
    augProjK n X (augProjK n Y a) = if X = Y then augProjK n Y a else 0 := by
  apply Subtype.ext; ext d
  cases X <;> cases Y <;>
    simp only [augProjK, coeff_augProjA, coeff_augProjB, coeff_augProjAB,
      ↓reduceIte, reduceCtorEq, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] <;>
    by_cases h1 : d (vIdx n) = 0 <;> by_cases h2 : d.erase (vIdx n) = 0 <;>
    simp [h1, h2]

lemma augProjK_comm_deg (n k : ℕ) (X : AugKind) (a : milnorAugIdeal) :
    augProjK n X (augDegProj n k a) = augDegProj n k (augProjK n X a) := by
  apply Subtype.ext; ext d
  cases X <;>
    simp only [augProjK, coeff_augProjA, coeff_augProjB, coeff_augProjAB] <;>
    change _ = MvPolynomial.coeff d (polyDegProj n k _) <;>
    rw [coeff_polyDegProj] <;>
    simp only [coeff_augProjA, coeff_augProjB, coeff_augProjAB] <;>
    change (if _ then MvPolynomial.coeff d (polyDegProj n k a.1) else 0) = _ <;>
    rw [coeff_polyDegProj] <;>
    split_ifs <;> rfl

lemma augProjK_mem_augDegLe {n D : ℕ} (X : AugKind) {a : milnorAugIdeal} (ha : a ∈ augDegLe n D) :
    augProjK n X a ∈ augDegLe n D := by
  rw [mem_augDegLe] at ha ⊢
  have hsub_supp : ∀ d ∈ (augProjK n X a).1.support, d ∈ a.1.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    cases X <;> simp only [augProjK, coeff_augProjA, coeff_augProjB, coeff_augProjAB] at hd <;>
    · split_ifs at hd with h
      · exact hd
      · exact absurd rfl hd
  refine ⟨?_, ?_⟩
  · rw [mem_milnorSubalg_iff]
    intro d hd v hv
    exact (mem_milnorSubalg_iff (n + 1) a.1).mp ha.1 d (hsub_supp d hd) v hv
  · intro d hd
    exact ha.2 d (hsub_supp d hd)

lemma augProjA_eq_zero_of_deg_pos {n D : ℕ} (hD : 1 ≤ D) (a : milnorAugIdeal) :
    augProjA n (augDegProj n D a) = 0 := by
  apply Subtype.ext; ext d
  rw [coeff_augProjA]
  change (if d (vIdx n) = 0 then MvPolynomial.coeff d (polyDegProj n D a.1) else 0) = 0
  rw [coeff_polyDegProj]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

lemma augProjB_eq_zero_of_deg_zero (n : ℕ) (a : milnorAugIdeal) :
    augProjB n (augDegProj n 0 a) = 0 := by
  apply Subtype.ext; ext d
  rw [coeff_augProjB]
  change (if d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 then MvPolynomial.coeff d (polyDegProj n 0 a.1) else 0) = 0
  rw [coeff_polyDegProj]
  split_ifs with h1 h2
  · exact absurd h2 h1.1
  · rfl
  · rfl

lemma augProjAB_eq_zero_of_deg_zero (n : ℕ) (a : milnorAugIdeal) :
    augProjAB n (augDegProj n 0 a) = 0 := by
  apply Subtype.ext; ext d
  rw [coeff_augProjAB]
  change (if d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0 then MvPolynomial.coeff d (polyDegProj n 0 a.1) else 0) = 0
  rw [coeff_polyDegProj]
  split_ifs with h1 h2
  · exact absurd h2 h1.1
  · rfl
  · rfl

/-- Projection on `CobarTerm 2` onto `(V_X ⊗ V_Y)`. -/
noncomputable def proj2 (n : ℕ) (X Y : AugKind) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map
    (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n X))
    (augProjK n Y)

/-- Projection on `CobarTerm 3` onto `(V_X ⊗ V_Y ⊗ V_Z)`. -/
noncomputable def proj3 (n : ℕ) (X Y Z : AugKind) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map (proj2 n X Y) (augProjK n Z)

lemma proj2_tmul (n : ℕ) (X Y : AugKind) (a b : milnorAugIdeal) :
    proj2 n X Y (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n X a) ⊗ₜ[ZMod 2] augProjK n Y b : CobarTerm 2) := by
  rw [proj2, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]

lemma proj3_tmul (n : ℕ) (X Y Z : AugKind) (a b c : milnorAugIdeal) :
    proj3 n X Y Z ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n X a) ⊗ₜ[ZMod 2] augProjK n Y b) ⊗ₜ[ZMod 2]
        augProjK n Z c : CobarTerm 3) := by
  rw [proj3, TensorProduct.map_tmul, proj2_tmul]

lemma proj2_split (n : ℕ) (w : CobarTerm 2) :
    w = proj2 n .A .A w + proj2 n .A .B w + proj2 n .A .AB w +
        proj2 n .B .A w + proj2 n .B .B w + proj2 n .B .AB w +
        proj2 n .AB .A w + proj2 n .AB .B w + proj2 n .AB .AB w := by
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [LinearMap.map_zero, add_zero]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero =>
      simp only [TensorProduct.zero_tmul, LinearMap.map_zero, add_zero]
    | tmul r a =>
      have hproj : ∀ X Y : AugKind,
          proj2 n X Y ((r ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) =
            (r ⊗ₜ[ZMod 2] augProjK n X a) ⊗ₜ[ZMod 2] augProjK n Y b := fun X Y => by
        rw [proj2, TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl
      simp only [hproj]
      have ha : a = augProjK n .A a + augProjK n .B a + augProjK n .AB a := augProj_split n a
      have hb : b = augProjK n .A b + augProjK n .B b + augProjK n .AB b := augProj_split n b
      conv_lhs => rw [ha, hb]
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, LinearMap.map_add]
      conv_lhs => rw [hu₁, hu₂]
      abel
  | add x y hx hy =>
    simp only [LinearMap.map_add]
    conv_lhs => rw [hx, hy]
    abel

lemma proj2_comm_deg (n D : ℕ) (X Y : AugKind) (w : CobarTerm 2) :
    proj2 n X Y (cobar2DegProj n D w) = cobar2DegProj n D (proj2 n X Y w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul r a =>
      fin_cases r
      · simp
      · change proj2 n X Y (cobar2DegProj n D (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)) =
          cobar2DegProj n D (proj2 n X Y (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))
        rw [proj2_tmul, cobar2DegProj_tmul, cobar2DegProj_tmul, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [proj2_tmul, augProjK_comm_deg, augProjK_comm_deg]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

lemma proj2_AA_eq_zero_of_deg_pos {n D : ℕ} (hD : 1 ≤ D) {w : CobarTerm 2}
    (hw : cobar2DegProj n D w = w) : proj2 n .A .A w = 0 := by
  rw [← hw, proj2_comm_deg]
  have h0 : ∀ x : CobarTerm 2, cobar2DegProj n D (proj2 n .A .A x) = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u b =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r a =>
        fin_cases r
        · simp
        · change cobar2DegProj n D (proj2 n .A .A (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)) = 0
          rw [proj2_tmul, cobar2DegProj_tmul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_range] at hp
          by_cases hp0 : p = 0
          · subst hp0
            have hDp : 1 ≤ D - 0 := by omega
            rw [← augProjK_comm_deg (a := b), show augProjK n .A (augDegProj n (D - 0) b) = 0 from
              augProjA_eq_zero_of_deg_pos hDp b, TensorProduct.tmul_zero]
          · have hp1 : 1 ≤ p := by omega
            rw [← augProjK_comm_deg, show augProjK n .A (augDegProj n p a) = 0 from
              augProjA_eq_zero_of_deg_pos hp1 a, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂, add_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  exact h0 w

/-! ### Action of `grBarComul n` on `V_A`, `V_B`, `V_{AB}` -/

private lemma milnorComul_counit_left (p : MilnorDual) :
    (TensorProduct.lid (ZMod 2) MilnorDual)
      (TensorProduct.map milnorCounit.toLinearMap LinearMap.id (milnorComul p)) = p := by
  have h : ((Algebra.TensorProduct.lid (ZMod 2) MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDual)).comp milnorComul)) =
      AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum]
    rw [Finset.sum_eq_single (k : ℕ)]
    · rw [Nat.sub_self, xi_zero, one_pow, Algebra.TensorProduct.map_tmul, map_one,
        AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
        Algebra.TensorProduct.lid_tmul, one_smul, xi_pos k.pos]
      rfl
    · intro i hi hik
      rw [Finset.mem_range] at hi
      have hpos : 0 < (k : ℕ) - i := by omega
      rw [Algebra.TensorProduct.map_tmul, map_pow, xi_pos hpos, milnorCounit_xi_pos,
        zero_pow (by positivity), AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
        Algebra.TensorProduct.lid_tmul, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (k : ℕ))) hnot
  have hbridge : ∀ t : MilnorDual ⊗[ZMod 2] MilnorDual,
      (TensorProduct.lid (ZMod 2) MilnorDual)
        (TensorProduct.map milnorCounit.toLinearMap LinearMap.id t) =
      (Algebra.TensorProduct.lid (ZMod 2) MilnorDual)
        ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDual)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hbridge]
  have hp := AlgHom.congr_fun h p
  simpa only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe] using hp

private lemma milnorComul_counit_right (p : MilnorDual) :
    (TensorProduct.rid (ZMod 2) MilnorDual)
      (TensorProduct.map LinearMap.id milnorCounit.toLinearMap (milnorComul p)) = p := by
  have h : ((Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorCounit).comp milnorComul)) =
      AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, pow_zero, pow_one, xi_zero, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, map_one, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
        Algebra.TensorProduct.rid_tmul, one_smul, xi_pos k.pos]
      rfl
    · intro i hi hi0
      have hpos : 0 < i := Nat.pos_of_ne_zero hi0
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, xi_pos hpos, milnorCounit_xi_pos,
        AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, Algebra.TensorProduct.rid_tmul, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos (k : ℕ))) hnot
  have hbridge : ∀ t : MilnorDual ⊗[ZMod 2] MilnorDual,
      (TensorProduct.rid (ZMod 2) MilnorDual)
        (TensorProduct.map LinearMap.id milnorCounit.toLinearMap t) =
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual)
        ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorCounit) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hbridge]
  have hp := AlgHom.congr_fun h p
  simpa only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe] using hp

private lemma augProj_mem_V_of_support {n : ℕ} {p : MilnorDual} {X : AugKind}
    (hsupp : ∀ d ∈ p.support, d ≠ 0 →
      match X with
      | .A => d (vIdx n) = 0
      | .B => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0
      | .AB => d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0) :
    augProjK n X (augProj p) = augProj p := by
  apply Subtype.ext; ext d
  have hc0 : MvPolynomial.coeff 0 (augProj p).1 = 0 := by
    rw [← milnorCounit_eq_coeff_zero]; exact (augProj p).2
  have hsub : ∀ e, e ≠ 0 → MvPolynomial.coeff e (augProj p).1 = MvPolynomial.coeff e p := by
    intro e he
    change MvPolynomial.coeff e (p - MvPolynomial.C (milnorCounit p)) = _
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm he), sub_zero]
  by_cases hd0 : d = 0
  · subst hd0
    cases X <;> simp only [augProjK, coeff_augProjA, coeff_augProjB, coeff_augProjAB, hc0, ite_self]
  · by_cases hmem : d ∈ p.support
    · have hcond := hsupp d hmem hd0
      cases X <;> simp only [augProjK, coeff_augProjA, coeff_augProjB, coeff_augProjAB] <;>
        exact if_pos hcond
    · have h0 : MvPolynomial.coeff d (augProj p).1 = 0 := by
        rw [hsub d hd0]; exact MvPolynomial.not_mem_support_iff.mp hmem
      cases X <;> simp only [augProjK, coeff_augProjA, coeff_augProjB, coeff_augProjAB, h0, ite_self]

lemma grBarComul_projA {n : ℕ} {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg (n + 1)) :
    TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n (augProjA n a)) =
      grBarComul n (augProjA n a) := by
  have hmemA : (augProjA n a).1 ∈ milnorSubalg n := by
    rw [← polyDegLe_zero_iff]
    refine ⟨(mem_milnorSubalg_iff (n + 1) _).mpr ?_, ?_⟩
    · intro d hd v hv
      have hd' : d ∈ a.1.support := by
        rw [MvPolynomial.mem_support_iff] at hd ⊢
        rw [coeff_augProjA] at hd
        split_ifs at hd with h
        · exact hd
        · exact absurd rfl hd
      exact (mem_milnorSubalg_iff (n + 1) a.1).mp ha d hd' v hv
    · intro d hd
      rw [MvPolynomial.mem_support_iff, coeff_augProjA] at hd
      split_ifs at hd with h
      · omega
      · exact absurd rfl hd
  have hcom := (milnorComul_mem_tensor2Le_and_top ((polyDegLe_zero_iff n _).mpr hmemA)).1
  rw [show grBarComul n (augProjA n a) =
      TensorProduct.map augProj augProj (milnorComul (augProjA n a).1) by
    change TensorProduct.map augProj augProj (grComul n (augProjA n a).1) = _
    rw [grComul_eq_milnorComul_of_mem_subalg hmemA]]
  refine Submodule.span_induction
    (p := fun t _ => TensorProduct.map (augProjK n .A) (augProjK n .A)
      (TensorProduct.map augProj augProj t) = TensorProduct.map augProj augProj t)
    ?_ ?_ ?_ ?_ hcom
  · rintro _ ⟨p, q, x, y, hpq, hx, hy, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    congr 1
    · exact augProj_mem_V_of_support (X := .A) fun d hd _ => Nat.le_zero.mp (hx.2 d hd)
    · exact augProj_mem_V_of_support (X := .A) fun d hd _ => Nat.le_zero.mp (hy.2 d hd)
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro r x _ hx; rw [map_smul, map_smul, hx]

lemma grBarComul_projB (n : ℕ) (b : milnorAugIdeal) :
    TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n (augProjB n b)) =
      grBarComul n (augProjB n b) := by
  have hsum : (augProjB n b).1 =
      ∑ d ∈ (augProjB n b).1.support,
        MvPolynomial.coeff d (augProjB n b).1 • xi (n + 1) ^ (d (vIdx n)) := by
    conv_lhs => rw [(augProjB n b).1.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_cond : d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 := by
      rw [MvPolynomial.mem_support_iff, coeff_augProjB] at hd
      split_ifs at hd with h
      · exact h
      · exact absurd rfl hd
    have hd_eq : d = Finsupp.single (vIdx n) (d (vIdx n)) := by
      ext v
      by_cases hv : v = vIdx n
      · subst hv; simp
      · have h0 : d v = 0 := by
          have := congrArg (fun f : ℕ+ →₀ ℕ => f v) hd_cond.2
          dsimp only at this
          rwa [Finsupp.erase_ne hv, Finsupp.zero_apply] at this
        rw [h0, Finsupp.single_eq_of_ne (Ne.symm hv)]
    rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one, ← hd_eq]
  have hpow : ∀ k : ℕ,
      TensorProduct.map (augProjK n .B) (augProjK n .B)
        (TensorProduct.map augProj augProj (grComul n (xi (n + 1) ^ k))) =
      TensorProduct.map augProj augProj (grComul n (xi (n + 1) ^ k)) := by
    intro k
    have hgr : grComul n (xi (n + 1) ^ k) =
        (xi (n + 1) ⊗ₜ[ZMod 2] (1 : MilnorDual) + (1 : MilnorDual) ⊗ₜ[ZMod 2] xi (n + 1)) ^ k := by
      rw [map_pow, grComul_xi_succ]
    rw [hgr, add_pow]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
      (Nat.commute_cast _ (k.choose m)).eq, ← nsmul_eq_mul, map_nsmul, map_nsmul]
    congr 1
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : augProj (1 : MilnorDual) = 0 := by
        apply Subtype.ext; change (1 : MilnorDual) - MvPolynomial.C (milnorCounit 1) = 0
        simp
      rw [pow_zero, h0, LinearMap.map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    · by_cases hmk : k - m = 0
      · rw [hmk, pow_zero]
        have h0 : augProj (1 : MilnorDual) = 0 := by
          apply Subtype.ext; change (1 : MilnorDual) - MvPolynomial.C (milnorCounit 1) = 0
          simp
        rw [h0, LinearMap.map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
      · congr 1
        · refine augProj_mem_V_of_support (X := .B) fun d hd _ => ?_
          rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
            MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hd
          subst hd
          refine ⟨by rw [Finsupp.single_eq_same]; exact hm0, ?_⟩
          ext v
          by_cases hv : v = vIdx n
          · subst hv; exact Finsupp.erase_same
          · rw [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne (Ne.symm hv), Finsupp.zero_apply]
        · refine augProj_mem_V_of_support (X := .B) fun d hd _ => ?_
          rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
            MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hd
          subst hd
          refine ⟨by rw [Finsupp.single_eq_same]; exact hmk, ?_⟩
          ext v
          by_cases hv : v = vIdx n
          · subst hv; exact Finsupp.erase_same
          · rw [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne (Ne.symm hv), Finsupp.zero_apply]
  change TensorProduct.map (augProjK n .B) (augProjK n .B)
      (TensorProduct.map augProj augProj (grComul n (augProjB n b).1)) =
    TensorProduct.map augProj augProj (grComul n (augProjB n b).1)
  rw [hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul, map_smul, hpow (d (vIdx n))]

private lemma augProj_mul_xiSucc_pow {n : ℕ} {x : MilnorDual} (m : ℕ) (hx : x ∈ polyDegLe n 0) :
    (augProjK n .A (augProj (x * xi (n + 1) ^ m)) =
      if m = 0 then augProj x else 0) ∧
    (augProjK n .B (augProj (x * xi (n + 1) ^ m)) =
      if m = 0 then 0 else milnorCounit x • augProj (xi (n + 1) ^ m)) := by
  constructor
  · split_ifs with hm0
    · subst hm0; rw [pow_zero, mul_one]
      exact augProj_mem_V_of_support (X := .A) fun d hd _ => Nat.le_zero.mp (hx.2 d hd)
    · apply Subtype.ext; ext d
      rw [augProjK, coeff_augProjA]
      split_ifs with hd0
      · by_cases hdz : d = 0
        · subst hdz; rw [← milnorCounit_eq_coeff_zero]; exact (augProj _).2
        · change MvPolynomial.coeff d (x * xi (n + 1) ^ m - MvPolynomial.C _) = 0
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm hdz), sub_zero]
          by_contra hne
          have hmem : d ∈ (x * xi (n + 1) ^ m).support := MvPolynomial.mem_support_iff.mpr hne
          rcases Finset.mem_add.mp (MvPolynomial.support_mul x (xi (n + 1) ^ m) hmem) with
            ⟨d₁, _, d₂, hd₂, rfl⟩
          rw [xi_pos (Nat.succ_pos n), MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hd₂
          subst hd₂
          rw [Finsupp.add_apply] at hd0
          simp [vIdx] at hd0
          exact hm0 hd0.2
      · rfl
  · split_ifs with hm0
    · subst hm0; rw [pow_zero, mul_one]
      apply Subtype.ext; ext d
      rw [augProjK, coeff_augProjB]
      split_ifs with hd_cond
      · by_cases hdz : d = 0
        · subst hdz; rw [← milnorCounit_eq_coeff_zero]; exact (augProj x).2
        · change MvPolynomial.coeff d (x - MvPolynomial.C _) = 0
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm hdz), sub_zero]
          by_contra hne
          have h0 := Nat.le_zero.mp (hx.2 d (MvPolynomial.mem_support_iff.mpr hne))
          exact hd_cond.1 h0
      · rfl
    · apply Subtype.ext; ext d
      rw [augProjK, coeff_augProjB]
      change (if _ then _ else 0) =
        MvPolynomial.coeff d (milnorCounit x • (augProj (xi (n + 1) ^ m)).1)
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hdz : d = 0
      · subst hdz; simp [← milnorCounit_eq_coeff_zero, (augProj _).2]
      · have hsub : ∀ p : MilnorDual, MvPolynomial.coeff d (augProj p).1 = MvPolynomial.coeff d p := by
          intro p; change MvPolynomial.coeff d (p - MvPolynomial.C _) = _
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm hdz), sub_zero]
        rw [hsub, hsub]
        have hcoeff_xi : MvPolynomial.coeff d (xi (n + 1) ^ m) =
            if Finsupp.single (vIdx n) m = d then 1 else 0 := by
          rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hcoeff_mul : MvPolynomial.coeff d (x * xi (n + 1) ^ m) =
            if m ≤ d (vIdx n) then
              MvPolynomial.coeff (d - Finsupp.single (vIdx n) m) x
            else 0 := by
          rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
          by_cases hle : m ≤ d (vIdx n)
          · rw [if_pos hle]
            rw [Finset.sum_eq_single (d - Finsupp.single (vIdx n) m, Finsupp.single (vIdx n) m)]
            · rw [MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
            · rintro ⟨d₁, d₂⟩ hmem hne
              rw [Finset.mem_antidiagonal] at hmem
              by_cases hd2 : d₂ = Finsupp.single (vIdx n) m
              · subst hd2
                exfalso; apply hne; ext v
                · have hv := congrArg (fun f : ℕ+ →₀ ℕ => f v) hmem
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hv ⊢
                  omega
                · rfl
              · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hd2), mul_zero]
            · intro hnot; exfalso; apply hnot
              rw [Finset.mem_antidiagonal]
              ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
              by_cases hv : v = vIdx n
              · subst hv; rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne (Ne.symm hv)]; omega
          · rw [if_neg hle]
            refine Finset.sum_eq_zero fun ⟨d₁, d₂⟩ hmem => ?_
            rw [Finset.mem_antidiagonal] at hmem
            by_cases hd2 : d₂ = Finsupp.single (vIdx n) m
            · subst hd2
              exfalso; apply hle
              have hv := congrArg (fun f : ℕ+ →₀ ℕ => f (vIdx n)) hmem
              simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hv
              omega
            · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hd2), mul_zero]
        rw [hcoeff_xi, hcoeff_mul]
        by_cases hcond : d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0
        · rw [if_pos hcond]
          by_cases hsing : Finsupp.single (vIdx n) m = d
          · rw [if_pos hsing, mul_one]
            subst hsing
            rw [Finsupp.single_eq_same, if_pos le_rfl, tsub_self, milnorCounit_eq_coeff_zero]
          · rw [if_neg hsing, mul_zero]
            split_ifs with hle
            · by_contra hne
              have h0 := Nat.le_zero.mp (hx.2 _ (MvPolynomial.mem_support_iff.mpr hne))
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
              have hdm : d (vIdx n) = m := by omega
              apply hsing; ext v
              by_cases hv : v = vIdx n
              · subst hv; simp [hdm]
              · have := congrArg (fun f : ℕ+ →₀ ℕ => f v) hcond.2
                dsimp only at this
                rw [Finsupp.erase_ne hv, Finsupp.zero_apply] at this
                rw [this, Finsupp.single_eq_of_ne (Ne.symm hv)]
            · rfl
        · rw [if_neg hcond]
          by_cases hsing : Finsupp.single (vIdx n) m = d
          · subst hsing
            exfalso; apply hcond
            exact ⟨by simp [hm0], by ext v; by_cases hv : v = vIdx n <;> simp [hv, Finsupp.single_eq_of_ne]⟩
          · rw [if_neg hsing, mul_zero]

set_option maxHeartbeats 400000 in
private lemma tensor2Le_zero_mul_xiSucc_proj {n k m : ℕ} (hk : 1 ≤ k) (hm : m < k + 1)
    {w : MilnorDual ⊗[ZMod 2] MilnorDual} (hw : w ∈ tensor2Le n 0) :
    let tw := TensorProduct.map augProj augProj
      (w * ((xi (n + 1) ^ m) ⊗ₜ[ZMod 2] (xi (n + 1) ^ (k - m))))
    TensorProduct.map (augProjK n .A) (augProjK n .B) tw =
      (if m = 0 then
        augProj ((TensorProduct.rid (ZMod 2) MilnorDual)
          (TensorProduct.map LinearMap.id milnorCounit.toLinearMap w)) ⊗ₜ[ZMod 2]
          augProj (xi (n + 1) ^ k)
      else 0) ∧
    TensorProduct.map (augProjK n .A) (augProjK n .A) tw = 0 ∧
    TensorProduct.map (augProjK n .B) (augProjK n .B) tw =
      (if m ≠ 0 ∧ k - m ≠ 0 then
        ((TensorProduct.lid (ZMod 2) (ZMod 2))
          (TensorProduct.map milnorCounit.toLinearMap milnorCounit.toLinearMap w)) •
          (augProj (xi (n + 1) ^ m) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ (k - m)))
      else 0) := by
  refine Submodule.span_induction
    (p := fun w _ =>
      let tw := TensorProduct.map augProj augProj
        (w * ((xi (n + 1) ^ m) ⊗ₜ[ZMod 2] (xi (n + 1) ^ (k - m))))
      TensorProduct.map (augProjK n .A) (augProjK n .B) tw =
        (if m = 0 then
          augProj ((TensorProduct.rid (ZMod 2) MilnorDual)
            (TensorProduct.map LinearMap.id milnorCounit.toLinearMap w)) ⊗ₜ[ZMod 2]
            augProj (xi (n + 1) ^ k)
        else 0) ∧
      TensorProduct.map (augProjK n .A) (augProjK n .A) tw = 0 ∧
      TensorProduct.map (augProjK n .B) (augProjK n .B) tw =
        (if m ≠ 0 ∧ k - m ≠ 0 then
          ((TensorProduct.lid (ZMod 2) (ZMod 2))
            (TensorProduct.map milnorCounit.toLinearMap milnorCounit.toLinearMap w)) •
            (augProj (xi (n + 1) ^ m) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ (k - m)))
        else 0)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, x, y, hpq, hx, hy, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    dsimp only
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]
    have h1 := augProj_mul_xiSucc_pow m hx
    have h2 := augProj_mul_xiSucc_pow (k - m) hy
    refine ⟨?_, ?_, ?_⟩
    · rw [TensorProduct.map_tmul, h1.1, h2.2]
      split_ifs with hm0 hkm0
      · omega
      · subst hm0; simp only [Nat.sub_zero, TensorProduct.map_tmul, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, LinearMap.map_smul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      · exact TensorProduct.zero_tmul _ _
      · exact TensorProduct.zero_tmul _ _
    · rw [TensorProduct.map_tmul, h1.1, h2.1]
      split_ifs with hm0 hkm0
      · omega
      · exact TensorProduct.tmul_zero _ _
      · exact TensorProduct.zero_tmul _ _
      · exact TensorProduct.zero_tmul _ _
    · rw [TensorProduct.map_tmul, h1.2, h2.2]
      by_cases hm0 : m = 0
      · simp [hm0]
      · by_cases hkm0 : k - m = 0
        · simp [hm0, hkm0]
        · rw [if_neg hm0, if_neg hkm0, if_pos ⟨hm0, hkm0⟩]
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul,
            TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, smul_eq_mul,
            mul_comm (milnorCounit y) (milnorCounit x)]
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [zero_mul, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero,
        map_zero (TensorProduct.rid (ZMod 2) MilnorDual), LinearMap.map_zero,
        TensorProduct.zero_tmul, ite_self]
    · rw [zero_mul, LinearMap.map_zero, LinearMap.map_zero]
    · rw [zero_mul, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero,
        map_zero (TensorProduct.lid (ZMod 2) (ZMod 2)), zero_smul, ite_self]
  · intro w₁ w₂ _ _ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩
    dsimp only at h1a h1b h1c h2a h2b h2c ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [add_mul, LinearMap.map_add, LinearMap.map_add, h1a, h2a]
      split_ifs
      · rw [LinearMap.map_add, map_add (TensorProduct.rid (ZMod 2) MilnorDual),
          LinearMap.map_add, TensorProduct.add_tmul]
      · rw [add_zero]
    · rw [add_mul, LinearMap.map_add, LinearMap.map_add, h1b, h2b, add_zero]
    · rw [add_mul, LinearMap.map_add, LinearMap.map_add, h1c, h2c]
      split_ifs
      · rw [LinearMap.map_add, map_add (TensorProduct.lid (ZMod 2) (ZMod 2)), add_smul]
      · rw [add_zero]
  · intro r w _ ⟨ha', hb', hc'⟩
    dsimp only at ha' hb' hc' ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [smul_mul_assoc, LinearMap.map_smul, LinearMap.map_smul, ha']
      split_ifs
      · rw [LinearMap.map_smul, map_smul (TensorProduct.rid (ZMod 2) MilnorDual),
          LinearMap.map_smul, TensorProduct.smul_tmul']
      · rw [smul_zero]
    · rw [smul_mul_assoc, LinearMap.map_smul, LinearMap.map_smul, hb', smul_zero]
    · rw [smul_mul_assoc, LinearMap.map_smul, LinearMap.map_smul, hc']
      split_ifs
      · rw [LinearMap.map_smul, map_smul (TensorProduct.lid (ZMod 2) (ZMod 2)), smul_smul,
          smul_eq_mul]
      · rw [smul_zero]

set_option maxHeartbeats 400000 in
/-- For `a ∈ V_A` and `b ∈ V_B`, `grBarComul n (a * b)` has `V_A ⊗ V_B` component `a ⊗ b`,
and zero `V_A ⊗ V_A` and `V_B ⊗ V_B` components. -/
lemma grBarComul_mul_AB {n : ℕ} {a b : milnorAugIdeal}
    (ha : a.1 ∈ milnorSubalg n) (hb : augProjB n b = b) :
    TensorProduct.map (augProjK n .A) (augProjK n .B) (grBarComul n (augMul a b)) = a ⊗ₜ[ZMod 2] b ∧
    TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n (augMul a b)) = 0 ∧
    TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n (augMul a b)) = 0 := by
  have hcomA : milnorComul a.1 ∈ tensor2Le n 0 :=
    (milnorComul_mem_tensor2Le_and_top ((polyDegLe_zero_iff n a.1).mpr ha)).1
  have hgrA : grComul n a.1 = milnorComul a.1 := grComul_eq_milnorComul_of_mem_subalg ha
  have hb_sum : b.1 =
      ∑ d ∈ b.1.support, MvPolynomial.coeff d b.1 • xi (n + 1) ^ (d (vIdx n)) := by
    conv_lhs => rw [b.1.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_cond : d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 := by
      have hc := congrArg (fun x : milnorAugIdeal => MvPolynomial.coeff d x.1) hb
      dsimp only at hc
      rw [coeff_augProjB] at hc
      split_ifs at hc with h
      · exact h
      · exact absurd hc.symm (MvPolynomial.mem_support_iff.mp hd)
    have hd_eq : d = Finsupp.single (vIdx n) (d (vIdx n)) := by
      ext v
      by_cases hv : v = vIdx n
      · subst hv; simp
      · have h0 : d v = 0 := by
          have := congrArg (fun f : ℕ+ →₀ ℕ => f v) hd_cond.2
          dsimp only at this
          rwa [Finsupp.erase_ne hv, Finsupp.zero_apply] at this
        rw [h0, Finsupp.single_eq_of_ne (Ne.symm hv)]
    rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one, ← hd_eq]
  have hcounit_l := milnorComul_counit_left a.1
  have hcounit_r := milnorComul_counit_right a.1
  have hpow_step : ∀ k : ℕ, 1 ≤ k →
      let t := TensorProduct.map augProj augProj (grComul n (a.1 * xi (n + 1) ^ k))
      TensorProduct.map (augProjK n .A) (augProjK n .B) t = a ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ k) ∧
      TensorProduct.map (augProjK n .A) (augProjK n .A) t = 0 ∧
      TensorProduct.map (augProjK n .B) (augProjK n .B) t = 0 := by
    intro k hk
    dsimp only
    rw [map_mul (grComul n), hgrA, map_pow (grComul n), grComul_xi_succ, add_pow, Finset.mul_sum,
      map_sum]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        let tm := TensorProduct.map augProj augProj
          (milnorComul a.1 * ((xi (n + 1) ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ m *
            ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi (n + 1)) ^ (k - m) * ↑(Nat.choose k m)))
        TensorProduct.map (augProjK n .A) (augProjK n .B) tm =
          (if m = 0 then a ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ k) else 0) ∧
        TensorProduct.map (augProjK n .A) (augProjK n .A) tm = 0 ∧
        TensorProduct.map (augProjK n .B) (augProjK n .B) tm = 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      dsimp only
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
        ← mul_assoc, (Nat.commute_cast _ (Nat.choose k m)).eq, ← nsmul_eq_mul,
        map_nsmul, map_nsmul, map_nsmul, map_nsmul]
      have hg := tensor2Le_zero_mul_xiSucc_proj hk hm hcomA
      have hcc : (TensorProduct.lid (ZMod 2) (ZMod 2))
          (TensorProduct.map milnorCounit.toLinearMap milnorCounit.toLinearMap (milnorComul a.1)) = 0 := by
        have h1 : ∀ t : MilnorDual ⊗[ZMod 2] MilnorDual,
            TensorProduct.map milnorCounit.toLinearMap milnorCounit.toLinearMap t =
            TensorProduct.map LinearMap.id milnorCounit.toLinearMap
              (TensorProduct.map milnorCounit.toLinearMap LinearMap.id t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul p q => simp
          | add x y hx hy => simp [map_add, hx, hy]
        rw [h1]
        have h2 : ∀ t : ZMod 2 ⊗[ZMod 2] MilnorDual,
            (TensorProduct.lid (ZMod 2) (ZMod 2))
              (TensorProduct.map LinearMap.id milnorCounit.toLinearMap t) =
            milnorCounit ((TensorProduct.lid (ZMod 2) MilnorDual) t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul r p => simp [smul_eq_mul]
          | add x y hx hy => simp [map_add, hx, hy]
        rw [h2, hcounit_l]
        exact a.2
      have haug_a : augProj a.1 = a := by
        apply Subtype.ext; change a.1 - MvPolynomial.C (milnorCounit a.1) = a.1
        have ha0 : milnorCounit a.1 = 0 := a.2
        rw [ha0, map_zero, sub_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hg.1, hcounit_r, haug_a]
        split_ifs with hm0
        · subst hm0; simp
        · simp
      · rw [hg.2.1, smul_zero]
      · rw [hg.2.2, hcc, zero_smul, ite_self, smul_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_sum]
      rw [Finset.sum_eq_single 0]
      · rw [(hterm 0 (Finset.mem_range.mpr (by omega))).1, if_pos rfl]
      · intro m hm hm0
        rw [(hterm m hm).1, if_neg hm0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [map_sum]
      exact Finset.sum_eq_zero fun m hm => (hterm m hm).2.1
    · rw [map_sum]
      exact Finset.sum_eq_zero fun m hm => (hterm m hm).2.2
  have hmul_sum : (augMul a b).1 =
      ∑ d ∈ b.1.support, MvPolynomial.coeff d b.1 • (a.1 * xi (n + 1) ^ (d (vIdx n))) := by
    change a.1 * b.1 = _
    conv_lhs => rw [hb_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by rw [mul_smul_comm]
  have hb_aug_sum : b = ∑ d ∈ b.1.support,
      MvPolynomial.coeff d b.1 • augProj (xi (n + 1) ^ (d (vIdx n))) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [hb_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d (vIdx n) := by
      have hc := congrArg (fun x : milnorAugIdeal => MvPolynomial.coeff d x.1) hb
      dsimp only at hc
      rw [coeff_augProjB] at hc
      split_ifs at hc with h
      · exact Nat.pos_of_ne_zero h.1
      · exact absurd hc.symm (MvPolynomial.mem_support_iff.mp hd)
    change MvPolynomial.coeff d b.1 • xi (n + 1) ^ d (vIdx n) =
      MvPolynomial.coeff d b.1 • (xi (n + 1) ^ d (vIdx n) -
        MvPolynomial.C (milnorCounit (xi (n + 1) ^ d (vIdx n))))
    rw [map_pow, xi_pos (Nat.succ_pos n), milnorCounit_xi_pos, zero_pow (by omega),
      map_zero, sub_zero]
  have hgr_sum : grBarComul n (augMul a b) =
      ∑ d ∈ b.1.support, MvPolynomial.coeff d b.1 •
        TensorProduct.map augProj augProj (grComul n (a.1 * xi (n + 1) ^ (d (vIdx n)))) := by
    change TensorProduct.map augProj augProj (grComul n (augMul a b).1) = _
    rw [hmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => by rw [map_smul, map_smul]
  rw [hgr_sum, map_sum, map_sum, map_sum]
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [hb_aug_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d (vIdx n) := by
      have hc := congrArg (fun x : milnorAugIdeal => MvPolynomial.coeff d x.1) hb
      dsimp only at hc
      rw [coeff_augProjB] at hc
      split_ifs at hc with h
      · exact Nat.pos_of_ne_zero h.1
      · exact absurd hc.symm (MvPolynomial.mem_support_iff.mp hd)
    rw [LinearMap.map_smul, (hpow_step (d (vIdx n)) hd_pos).1, TensorProduct.tmul_smul]
  · refine Finset.sum_eq_zero fun d hd => ?_
    have hd_pos : 1 ≤ d (vIdx n) := by
      have hc := congrArg (fun x : milnorAugIdeal => MvPolynomial.coeff d x.1) hb
      dsimp only at hc
      rw [coeff_augProjB] at hc
      split_ifs at hc with h
      · exact Nat.pos_of_ne_zero h.1
      · exact absurd hc.symm (MvPolynomial.mem_support_iff.mp hd)
    rw [LinearMap.map_smul, (hpow_step (d (vIdx n)) hd_pos).2.1, smul_zero]
  · refine Finset.sum_eq_zero fun d hd => ?_
    have hd_pos : 1 ≤ d (vIdx n) := by
      have hc := congrArg (fun x : milnorAugIdeal => MvPolynomial.coeff d x.1) hb
      dsimp only at hc
      rw [coeff_augProjB] at hc
      split_ifs at hc with h
      · exact Nat.pos_of_ne_zero h.1
      · exact absurd hc.symm (MvPolynomial.mem_support_iff.mp hd)
    rw [LinearMap.map_smul, (hpow_step (d (vIdx n)) hd_pos).2.2, smul_zero]

/-! ### Section 2: `mulAB`, `muMap`, `grDiff2 ∘ grDiff1 = 0`, and the 5-step domino -/

/-- Multiplication `V_A ⊗ V_B → V_{AB}` extended by zero on other summands. -/
noncomputable def mulAB (n : ℕ) :
    (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) →ₗ[ZMod 2] milnorAugIdeal :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => augMul (augProjA n a) (augProjB n b)
          map_add' := fun b₁ b₂ => by
            apply Subtype.ext
            change (augProjA n a).1 * (augProjB n (b₁ + b₂)).1 =
              (augProjA n a).1 * (augProjB n b₁).1 + (augProjA n a).1 * (augProjB n b₂).1
            rw [map_add, Submodule.coe_add, mul_add]
          map_smul' := fun r b => by
            apply Subtype.ext
            change (augProjA n a).1 * (augProjB n (r • b)).1 =
              r • ((augProjA n a).1 * (augProjB n b).1)
            rw [map_smul, SetLike.val_smul, mul_smul_comm] }
      map_add' := fun a₁ a₂ => by
        refine LinearMap.ext fun b => Subtype.ext ?_
        change (augProjA n (a₁ + a₂)).1 * (augProjB n b).1 =
          (augProjA n a₁).1 * (augProjB n b).1 + (augProjA n a₂).1 * (augProjB n b).1
        rw [LinearMap.map_add, Submodule.coe_add, add_mul]
      map_smul' := fun r a => by
        refine LinearMap.ext fun b => Subtype.ext ?_
        change (augProjA n (r • a)).1 * (augProjB n b).1 =
          r • ((augProjA n a).1 * (augProjB n b).1)
        rw [LinearMap.map_smul, SetLike.val_smul, smul_mul_assoc] }

lemma mulAB_tmul (n : ℕ) (a b : milnorAugIdeal) :
    mulAB n (a ⊗ₜ[ZMod 2] b) = augMul (augProjA n a) (augProjB n b) := rfl

lemma grBarComul_projAB {n : ℕ} {z : milnorAugIdeal} (hz : z.1 ∈ milnorSubalg (n + 1)) :
    mulAB n (TensorProduct.map (augProjK n .A) (augProjK n .B) (grBarComul n (augProjAB n z))) =
      augProjAB n z ∧
    TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n (augProjAB n z)) = 0 ∧
    TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n (augProjAB n z)) = 0 := by
  have hterm : ∀ d ∈ (augProjAB n z).1.support,
      ∃ a b : milnorAugIdeal, a.1 ∈ milnorSubalg n ∧ augProjB n b = b ∧
        augProjA n a = a ∧
        (augMul a b).1 = MvPolynomial.monomial d (1 : ZMod 2) := by
    intro d hd
    have hd_cond : d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) ≠ 0 := by
      rw [MvPolynomial.mem_support_iff, coeff_augProjAB] at hd
      split_ifs at hd with h
      · exact h
      · exact absurd rfl hd
    have hd_sub : ∀ v : ℕ+, d v ≠ 0 → (v : ℕ) ≤ n + 1 := by
      have hd' : d ∈ z.1.support := by
        rw [MvPolynomial.mem_support_iff] at hd ⊢
        rw [coeff_augProjAB] at hd
        split_ifs at hd
        exact hd
      exact (mem_milnorSubalg_iff (n + 1) z.1).mp hz d hd'
    let a : milnorAugIdeal := ⟨MvPolynomial.monomial (d.erase (vIdx n)) (1 : ZMod 2), by
      change milnorCounit _ = 0
      rw [milnorCounit_eq_coeff_zero, MvPolynomial.coeff_monomial, if_neg hd_cond.2]⟩
    let b : milnorAugIdeal := xiSuccPow n (d (vIdx n)) (Nat.pos_of_ne_zero hd_cond.1)
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩
    · rw [mem_milnorSubalg_iff]
      intro e he v hv
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
      subst he
      by_cases hvn : v = vIdx n
      · subst hvn; exact absurd Finsupp.erase_same hv
      · rw [Finsupp.erase_ne hvn] at hv
        have hle := hd_sub v hv
        have hne : (v : ℕ) ≠ n + 1 := fun h => hvn (Subtype.ext h)
        omega
    · apply Subtype.ext; ext e
      rw [coeff_augProjB]
      change (if e (vIdx n) ≠ 0 ∧ e.erase (vIdx n) = 0 then MvPolynomial.coeff e (xi (n + 1) ^ d (vIdx n)) else 0) =
        MvPolynomial.coeff e (xi (n + 1) ^ d (vIdx n))
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · rfl
      · subst h2
        exfalso; apply h1
        refine ⟨by rw [Finsupp.single_eq_same]; exact hd_cond.1, ?_⟩
        ext v; by_cases hv : v = vIdx n
        · subst hv; exact Finsupp.erase_same
        · rw [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne (Ne.symm hv), Finsupp.zero_apply]
      · rfl
    · apply Subtype.ext; ext e
      rw [coeff_augProjA]
      change (if e (vIdx n) = 0 then MvPolynomial.coeff e (MvPolynomial.monomial (d.erase (vIdx n)) 1) else 0) =
        MvPolynomial.coeff e (MvPolynomial.monomial (d.erase (vIdx n)) 1)
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · rfl
      · subst h2; exact absurd Finsupp.erase_same h1
      · rfl
    · change MvPolynomial.monomial (d.erase (vIdx n)) (1 : ZMod 2) * xi (n + 1) ^ d (vIdx n) =
        MvPolynomial.monomial d 1
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      apply congrArg (fun e => MvPolynomial.monomial e (1 : ZMod 2))
      ext v
      rw [Finsupp.add_apply]
      by_cases hv : v = vIdx n
      · subst hv; rw [Finsupp.erase_same, Finsupp.single_eq_same, zero_add]
      · rw [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne (Ne.symm hv), add_zero]
  have hsum' : augProjAB n z = ∑ d ∈ (augProjAB n z).1.support.attach,
      MvPolynomial.coeff d.1 (augProjAB n z).1 •
        (⟨MvPolynomial.monomial d.1 (1 : ZMod 2), by
          have hd0 : d.1 ≠ 0 := by
            intro h0
            have hmem := d.2
            rw [h0, MvPolynomial.mem_support_iff, ← milnorCounit_eq_coeff_zero] at hmem
            exact hmem (augProjAB n z).2
          change milnorCounit _ = 0
          rw [milnorCounit_eq_coeff_zero, MvPolynomial.coeff_monomial, if_neg hd0]⟩ : milnorAugIdeal) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [(augProjAB n z).1.as_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun d _ => ?_
    change MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 (augProjAB n z).1) =
      MvPolynomial.coeff d.1 (augProjAB n z).1 • MvPolynomial.monomial d.1 1
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hstep : ∀ d : {x // x ∈ (augProjAB n z).1.support},
      let m : milnorAugIdeal := ⟨MvPolynomial.monomial d.1 (1 : ZMod 2), by
        have hd0 : d.1 ≠ 0 := by
          intro h0
          have hmem := d.2
          rw [h0, MvPolynomial.mem_support_iff, ← milnorCounit_eq_coeff_zero] at hmem
          exact hmem (augProjAB n z).2
        change milnorCounit _ = 0
        rw [milnorCounit_eq_coeff_zero, MvPolynomial.coeff_monomial, if_neg hd0]⟩
      mulAB n (TensorProduct.map (augProjK n .A) (augProjK n .B) (grBarComul n m)) = m ∧
      TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n m) = 0 ∧
      TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n m) = 0 := by
    intro d
    dsimp only
    rcases hterm d.1 d.2 with ⟨a, b, ha, hb, haA, hab⟩
    have hm : (⟨MvPolynomial.monomial d.1 (1 : ZMod 2), by
        have hd0 : d.1 ≠ 0 := by
          intro h0
          have hmem := d.2
          rw [h0, MvPolynomial.mem_support_iff, ← milnorCounit_eq_coeff_zero] at hmem
          exact hmem (augProjAB n z).2
        change milnorCounit _ = 0
        rw [milnorCounit_eq_coeff_zero, MvPolynomial.coeff_monomial, if_neg hd0]⟩ : milnorAugIdeal) =
      augMul a b := Subtype.ext hab.symm
    rw [hm]
    have hAB := grBarComul_mul_AB ha hb
    refine ⟨?_, hAB.2.1, hAB.2.2⟩
    rw [hAB.1, mulAB_tmul, haA, hb]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hsum']
    rw [map_sum, map_sum, map_sum]
    conv_rhs => rw [hsum']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, (hstep d).1]
  · conv_lhs => rw [hsum']
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, (hstep d).2.1, smul_zero]
  · conv_lhs => rw [hsum']
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, (hstep d).2.2, smul_zero]

/-- `grDiff2 n (grDiff1 n u) = 0` for any `ξ_{n+1}`-homogeneous `u ∈ cobar1Le n D`. -/
lemma grDiff2_grDiff1_eq_zero {n D : ℕ} {u : CobarTerm 1}
    (hu : u ∈ cobar1Le n D) (hhom : cobar1DegProj n D u = u) :
    grDiff2 n (grDiff1 n u) = 0 := by
  have h1 := cobarDiff1_mem_and_top hu
  have h2 := cobarDiff2_mem_and_top h1.1
  have h0 : cobarDiff 2 (cobarDiff 1 u) = 0 := by
    have := LinearMap.congr_fun (cobarDiff_comp_cobarDiff 1) u
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  rw [← hhom, ← h1.2, ← h2.2, h0, LinearMap.map_zero]

/-- `muMap n : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 1` sending `[a | b] ↦ [P_A(a) * P_B(b)]`. -/
noncomputable def muMap (n : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 1 :=
  (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (mulAB n)).comp
    (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).toLinearMap

lemma muMap_tmul (n : ℕ) (a b : milnorAugIdeal) :
    muMap n (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul (augProjA n a) (augProjB n b) : CobarTerm 1) := by
  change (TensorProduct.map LinearMap.id (mulAB n))
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal)
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)) = _
  rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, mulAB_tmul]

lemma augMul_mem_augDegLe {n p q : ℕ} {a b : milnorAugIdeal}
    (ha : a ∈ augDegLe n p) (hb : b ∈ augDegLe n q) :
    augMul a b ∈ augDegLe n (p + q) := by
  rw [mem_augDegLe] at ha hb ⊢
  refine ⟨Subalgebra.mul_mem _ ha.1 hb.1, fun d hd => ?_⟩
  rcases Finset.mem_add.mp (MvPolynomial.support_mul a.1 b.1 hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [Finsupp.add_apply]
  exact Nat.add_le_add (ha.2 d₁ hd₁) (hb.2 d₂ hd₂)

lemma augDegLe_mono {n p q : ℕ} (hpq : p ≤ q) {a : milnorAugIdeal} (ha : a ∈ augDegLe n p) :
    a ∈ augDegLe n q := by
  rw [mem_augDegLe] at ha ⊢
  exact ⟨ha.1, fun d hd => Nat.le_trans (ha.2 d hd) hpq⟩

lemma muMap_mem_cobar1Le {n D : ℕ} {w : CobarTerm 2} (hw : w ∈ cobar2Le n D) :
    muMap n w ∈ cobar1Le n D := by
  refine Submodule.span_induction (p := fun w _ => muMap n w ∈ cobar1Le n D) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    rw [muMap_tmul]
    have haA : augProjA n a ∈ augDegLe n 0 := by
      have ha' := augProjK_mem_augDegLe .A ha
      rw [mem_augDegLe] at ha' ⊢
      refine ⟨ha'.1, fun d hd => ?_⟩
      rw [MvPolynomial.mem_support_iff, coeff_augProjA] at hd
      split_ifs at hd with h0
      · omega
      · exact absurd rfl hd
    have hbB : augProjB n b ∈ augDegLe n q := augProjK_mem_augDegLe .B hb
    have hmul : augMul (augProjA n a) (augProjB n b) ∈ augDegLe n D := by
      have h1 := augMul_mem_augDegLe haA hbB
      rw [zero_add] at h1
      exact augDegLe_mono (by omega) h1
    exact Submodule.subset_span ⟨augMul (augProjA n a) (augProjB n b), hmul, rfl⟩
  · change muMap n 0 ∈ cobar1Le n D; rw [LinearMap.map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r hx

lemma muMap_hom {n D : ℕ} {w : CobarTerm 2} (hw : cobar2DegProj n D w = w) :
    cobar1DegProj n D (muMap n w) = muMap n w := by
  rw [← hw]
  have h0 : ∀ x : CobarTerm 2, cobar1DegProj n D (muMap n (cobar2DegProj n D x)) =
      muMap n (cobar2DegProj n D x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero]
    | tmul u b =>
      induction u using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
      | tmul r a =>
        have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
        rcases hr with hr0 | hr1
        · change cobar1DegProj n D (muMap n (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))) =
            muMap n (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))
          rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
            LinearMap.map_zero, LinearMap.map_zero]
        · change cobar1DegProj n D (muMap n (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))) =
            muMap n (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))
          rw [hr1, cobar2DegProj_tmul, map_sum, map_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [muMap_tmul]
          change (1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n D _ = _
          by_cases hp0 : p = 0
          · subst hp0
            congr 1
            apply Subtype.ext; ext d
            change MvPolynomial.coeff d (polyDegProj n D ((augProjA n (augDegProj n 0 a)).1 *
              (augProjB n (augDegProj n (D - 0) b)).1)) = _
            rw [coeff_polyDegProj]
            by_cases hdD : d (vIdx n) = D
            · rw [if_pos hdD]; rfl
            · rw [if_neg hdD]
              symm
              by_contra hne
              have hmem := MvPolynomial.mem_support_iff.mpr hne
              rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
              have h1 : d₁ (vIdx n) = 0 := by
                rw [MvPolynomial.mem_support_iff, coeff_augProjA] at hd₁
                split_ifs at hd₁ with h; exact h; exact absurd rfl hd₁
              have h2 : d₂ (vIdx n) = D := by
                rw [MvPolynomial.mem_support_iff, coeff_augProjB] at hd₂
                split_ifs at hd₂ with h
                · change MvPolynomial.coeff d₂ (polyDegProj n (D - 0) b.1) ≠ 0 at hd₂
                  rw [coeff_polyDegProj] at hd₂
                  split_ifs at hd₂ with hD2
                  · omega
                  · exact absurd rfl hd₂
                · exact absurd rfl hd₂
              rw [Finsupp.add_apply, h1, h2, zero_add] at hdD
              exact hdD rfl
          · have hA0 : augProjA n (augDegProj n p a) = 0 := augProjA_eq_zero_of_deg_pos (by omega) a
            have hmul0 : augMul (augProjA n (augDegProj n p a)) (augProjB n (augDegProj n (D - p) b)) = 0 := by
              apply Subtype.ext; change (augProjA n (augDegProj n p a)).1 * _ = 0
              rw [hA0, ZeroMemClass.coe_zero, zero_mul]
            rw [hmul0, LinearMap.map_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
    | add x y hx hy =>
      simp only [LinearMap.map_add, hx, hy]
  exact h0 w

lemma proj2_AB_grDiff1_muMap {n D : ℕ} {w : CobarTerm 2} (hw : w ∈ cobar2Le n D) :
    proj2 n .A .B (grDiff1 n (muMap n w)) = proj2 n .A .B w := by
  refine Submodule.span_induction
    (p := fun w _ => proj2 n .A .B (grDiff1 n (muMap n w)) = proj2 n .A .B w) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, a, b, _, ha, _, rfl⟩
    rw [muMap_tmul, proj2_tmul]
    have haA_sub : (augProjA n a).1 ∈ milnorSubalg n := by
      rw [mem_milnorSubalg_iff]
      intro d hd v hv
      rw [MvPolynomial.mem_support_iff, coeff_augProjA] at hd
      split_ifs at hd with h0
      · have hle := (mem_milnorSubalg_iff (n + 1) a.1).mp (mem_augDegLe.mp ha).1 d
          (MvPolynomial.mem_support_iff.mpr hd) v hv
        have hne : (v : ℕ) ≠ n + 1 := fun h => by
          have : v = vIdx n := Subtype.ext h
          subst this; exact hv h0
        omega
      · exact absurd rfl hd
    have hbB_idem : augProjB n (augProjB n b) = augProjB n b := by
      simpa [augProjK] using augProjK_comp n .B .B b
    have hAB := (grBarComul_mul_AB haA_sub hbB_idem).1
    have hgr : proj2 n .A .B (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul (augProjA n a) (augProjB n b))) =
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2]
            TensorProduct.map (augProjK n .A) (augProjK n .B)
              (grBarComul n (augMul (augProjA n a) (augProjB n b)))) := by
      have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
          proj2 n .A .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (augProjK n .A) (augProjK n .B) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
        | tmul x y =>
          rw [TensorProduct.assoc_symm_tmul, proj2_tmul, TensorProduct.map_tmul,
            TensorProduct.assoc_symm_tmul]
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, hx, hy]
      exact hcomm (grBarComul n (augMul (augProjA n a) (augProjB n b)))
    rw [hgr, hAB, TensorProduct.assoc_symm_tmul]
    rfl
  · simp only [LinearMap.map_zero]
  · intro x y _ _ hx hy; simp only [LinearMap.map_add, hx, hy]
  · intro r x _ hx; simp only [LinearMap.map_smul, hx]

/-- Left-multiplication map `CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2` applying `mulAB n` to slots 1, 2. -/
noncomputable def mulABLeft (n : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map (muMap n) LinearMap.id

/-- Right-multiplication map `CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2` applying `mulAB n` to slots 2, 3. -/
noncomputable def mulABRight (n : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  (TensorProduct.map (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1) (mulAB n)).comp
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).toLinearMap

lemma mulABLeft_tmul (n : ℕ) (a b c : milnorAugIdeal) :
    mulABLeft n ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul (augProjA n a) (augProjB n b)) ⊗ₜ[ZMod 2] c : CobarTerm 2) := by
  rw [mulABLeft, TensorProduct.map_tmul, muMap_tmul, LinearMap.id_apply]

lemma mulABRight_tmul (n : ℕ) (a b c : milnorAugIdeal) :
    mulABRight n ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augMul (augProjA n b) (augProjB n c) : CobarTerm 2) := by
  change (TensorProduct.map LinearMap.id (mulAB n))
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal)
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c)) = _
  rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, mulAB_tmul]

/-- Left component of `grDiff2 n`: `d_gr ⊗ id`. -/
noncomputable def grDiff2Left (n : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map (grDiff1 n) LinearMap.id

/-- Right component of `grDiff2 n`: `id ⊗ grBarComul`. -/
noncomputable def grDiff2Right (n : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
    (TensorProduct.map (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1) (grBarComul n))

lemma grDiff2_eq_left_add_right (n : ℕ) (w : CobarTerm 2) :
    grDiff2 n w = grDiff2Left n w + grDiff2Right n w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, add_zero]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero, add_zero]
    | tmul r a =>
      have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
      rcases hr with hr0 | hr1
      · change grDiff2 n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) =
          grDiff2Left n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) +
          grDiff2Right n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)
        rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
          LinearMap.map_zero, LinearMap.map_zero, add_zero]
      · change grDiff2 n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) =
          grDiff2Left n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) +
          grDiff2Right n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)
        rw [hr1]
        rfl
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]; abel
  | add x y hx hy =>
    simp only [LinearMap.map_add, hx, hy]; abel

lemma proj3_grDiff2Left_comm_proj2 (n : ℕ) (X Y Z : AugKind) (w : CobarTerm 2) :
    proj3 n X Y Z (grDiff2Left n w) =
      TensorProduct.map (proj2 n X Y ∘ₗ grDiff1 n) (augProjK n Z) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul u b =>
    rw [grDiff2Left, TensorProduct.map_tmul, LinearMap.id_apply, proj3, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.comp_apply]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

lemma proj3_grDiff2Right_comm_proj2 (n : ℕ) (X Y Z : AugKind) (w : CobarTerm 2) :
    proj3 n X Y Z (grDiff2Right n w) =
      (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (TensorProduct.map
          (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n X))
          (TensorProduct.map (augProjK n Y) (augProjK n Z) ∘ₗ grBarComul n) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero]
  | tmul u b =>
    rw [grDiff2Right, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply]
    generalize grBarComul n b = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul y z =>
      change proj3 n X Y Z ((u ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z) = _
      rw [proj3, TensorProduct.map_tmul, proj2, TensorProduct.map_tmul, TensorProduct.map_tmul]
      rfl
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, ht₁, ht₂]
  | add x y hx hy => simp only [LinearMap.map_add, LinearEquiv.map_add, hx, hy]

private lemma proj2_grDiff1_filter {n : ℕ} (X Y W : AugKind) {a : milnorAugIdeal}
    (hvan : TensorProduct.map (augProjK n X) (augProjK n Y) (grBarComul n (augProjK n W a)) = 0) :
    proj2 n X Y (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n W a)) = 0 := by
  have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
      proj2 n X Y ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (augProjK n X) (augProjK n Y) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, proj2_tmul, TensorProduct.map_tmul,
        TensorProduct.assoc_symm_tmul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
  change proj2 n X Y ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
    ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (augProjK n W a))) = 0
  rw [hcomm, hvan, TensorProduct.tmul_zero, LinearEquiv.map_zero]

private lemma grBarComul_projK_vanish {n : ℕ} {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg (n + 1)) :
    (∀ X Y, (X ≠ .A ∨ Y ≠ .A) →
      TensorProduct.map (augProjK n X) (augProjK n Y) (grBarComul n (augProjK n .A a)) = 0) ∧
    (∀ X Y, (X ≠ .B ∨ Y ≠ .B) →
      TensorProduct.map (augProjK n X) (augProjK n Y) (grBarComul n (augProjK n .B a)) = 0) ∧
    (TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n (augProjK n .AB a)) = 0) ∧
    (TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n (augProjK n .AB a)) = 0) := by
  have hcomp : ∀ (X Y U V : AugKind) (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal),
      (X ≠ U ∨ Y ≠ V) →
      TensorProduct.map (augProjK n X) (augProjK n Y)
        (TensorProduct.map (augProjK n U) (augProjK n V) t) = 0 := by
    intro X Y U V t hne
    induction t using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero]
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, augProjK_comp, augProjK_comp]
      rcases hne with hXU | hYV
      · rw [if_neg hXU, TensorProduct.zero_tmul]
      · rw [if_neg hYV, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [LinearMap.map_add, hx, hy, add_zero]
  refine ⟨?_, ?_, (grBarComul_projAB ha).2.1, (grBarComul_projAB ha).2.2⟩
  · intro X Y hne
    rw [augProjK, ← grBarComul_projA ha]
    exact hcomp X Y .A .A _ hne
  · intro X Y hne
    rw [augProjK, ← grBarComul_projB n a]
    exact hcomp X Y .B .B _ hne

/-- Left-projection reduction on `cobar2Le n D`:
- `(A, A, Z)` depends only on `proj2 n .A Z w`;
- `(B, B, Z)` depends only on `proj2 n .B Z w`;
- `(A, B, Z)` and `(B, A, Z)` depend only on `proj2 n .AB Z w`;
- `mulABLeft n (proj3 n .A .B Z (grDiff2Left n w)) = proj2 n .AB Z w`. -/
lemma proj3_grDiff2Left_reduction {n D : ℕ} {w : CobarTerm 2} (hw : w ∈ cobar2Le n D) (Z : AugKind) :
    proj3 n .A .A Z (grDiff2Left n w) = proj3 n .A .A Z (grDiff2Left n (proj2 n .A Z w)) ∧
    proj3 n .B .B Z (grDiff2Left n w) = proj3 n .B .B Z (grDiff2Left n (proj2 n .B Z w)) ∧
    proj3 n .B .A Z (grDiff2Left n w) = proj3 n .B .A Z (grDiff2Left n (proj2 n .AB Z w)) ∧
    mulABLeft n (proj3 n .A .B Z (grDiff2Left n w)) = proj2 n .AB Z w := by
  refine Submodule.span_induction
    (p := fun w _ =>
      proj3 n .A .A Z (grDiff2Left n w) = proj3 n .A .A Z (grDiff2Left n (proj2 n .A Z w)) ∧
      proj3 n .B .B Z (grDiff2Left n w) = proj3 n .B .B Z (grDiff2Left n (proj2 n .B Z w)) ∧
      proj3 n .B .A Z (grDiff2Left n w) = proj3 n .B .A Z (grDiff2Left n (proj2 n .AB Z w)) ∧
      mulABLeft n (proj3 n .A .B Z (grDiff2Left n w)) = proj2 n .AB Z w) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, a, b, _, ha, _, rfl⟩
    have ha_sub : a.1 ∈ milnorSubalg (n + 1) := (mem_augDegLe.mp ha).1
    have hv := grBarComul_projK_vanish ha_sub
    have ha_sp : a = augProjK n .A a + augProjK n .B a + augProjK n .AB a := augProj_split n a
    have hZ_idem : augProjK n Z (augProjK n Z b) = augProjK n Z b := by
      rw [augProjK_comp, if_pos rfl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [proj3_grDiff2Left_comm_proj2, proj2_tmul, proj3_grDiff2Left_comm_proj2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, hZ_idem]
      congr 1
      change proj2 n .A .A (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] a)) =
        proj2 n .A .A (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .A a))
      conv_lhs => rw [ha_sp]
      simp only [TensorProduct.tmul_add, LinearMap.map_add]
      rw [proj2_grDiff1_filter .A .A .B (hv.2.1 .A .A (Or.inl (by decide))),
        proj2_grDiff1_filter .A .A .AB hv.2.2.1, add_zero, add_zero]
    · rw [proj3_grDiff2Left_comm_proj2, proj2_tmul, proj3_grDiff2Left_comm_proj2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, hZ_idem]
      congr 1
      change proj2 n .B .B (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] a)) =
        proj2 n .B .B (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .B a))
      conv_lhs => rw [ha_sp]
      simp only [TensorProduct.tmul_add, LinearMap.map_add]
      rw [proj2_grDiff1_filter .B .B .A (hv.1 .B .B (Or.inl (by decide))),
        proj2_grDiff1_filter .B .B .AB hv.2.2.2, zero_add, add_zero]
    · rw [proj3_grDiff2Left_comm_proj2, proj2_tmul, proj3_grDiff2Left_comm_proj2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, hZ_idem]
      congr 1
      change proj2 n .B .A (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] a)) =
        proj2 n .B .A (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .AB a))
      conv_lhs => rw [ha_sp]
      simp only [TensorProduct.tmul_add, LinearMap.map_add]
      rw [proj2_grDiff1_filter .B .A .A (hv.1 .B .A (Or.inl (by decide))),
        proj2_grDiff1_filter .B .A .B (hv.2.1 .B .A (Or.inr (by decide))), zero_add, zero_add]
    · rw [proj3_grDiff2Left_comm_proj2, TensorProduct.map_tmul, mulABLeft, TensorProduct.map_tmul,
        LinearMap.id_apply, proj2_tmul]
      congr 1
      change muMap n (proj2 n .A .B (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] a))) =
        (1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .AB a
      have hAB_only : proj2 n .A .B (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] a)) =
          proj2 n .A .B (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .AB a)) := by
        conv_lhs => rw [ha_sp]
        simp only [TensorProduct.tmul_add, LinearMap.map_add]
        rw [proj2_grDiff1_filter .A .B .A (hv.1 .A .B (Or.inr (by decide))),
          proj2_grDiff1_filter .A .B .B (hv.2.1 .A .B (Or.inl (by decide))), zero_add, zero_add]
      rw [hAB_only]
      have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
          muMap n (proj2 n .A .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] t))) =
          (1 : ZMod 2) ⊗ₜ[ZMod 2] mulAB n (TensorProduct.map (augProjK n .A) (augProjK n .B) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
        | tmul x y =>
          rw [TensorProduct.assoc_symm_tmul, proj2_tmul, muMap_tmul, TensorProduct.map_tmul,
            mulAB_tmul]
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
      change muMap n (proj2 n .A .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (augProjAB n a)))) = _
      rw [hcomm, (grBarComul_projAB ha_sub).1]
      rfl
  · simp only [LinearMap.map_zero, and_self]
  · intro x y _ _ ⟨h1a, h1b, h1c, h1d⟩ ⟨h2a, h2b, h2c, h2d⟩
    simp only [LinearMap.map_add, h1a, h2a, h1b, h2b, h1c, h2c, h1d, h2d, and_self]
  · intro r x _ ⟨ha, hb, hc, hd⟩
    simp only [LinearMap.map_smul, ha, hb, hc, hd, and_self]

/-- Right-projection reduction on `cobar2Le n D`:
- `(X, A, A)` depends only on `proj2 n X .A w`;
- `(X, B, B)` depends only on `proj2 n X .B w`;
- `(X, B, A)` depends only on `proj2 n X .AB w`;
- `mulABRight n (proj3 n X .A .B (grDiff2Right n w)) = proj2 n X .AB w`. -/
lemma proj3_grDiff2Right_reduction {n D : ℕ} {w : CobarTerm 2} (hw : w ∈ cobar2Le n D) (X : AugKind) :
    proj3 n X .A .A (grDiff2Right n w) = proj3 n X .A .A (grDiff2Right n (proj2 n X .A w)) ∧
    proj3 n X .B .B (grDiff2Right n w) = proj3 n X .B .B (grDiff2Right n (proj2 n X .B w)) ∧
    proj3 n X .B .A (grDiff2Right n w) = proj3 n X .B .A (grDiff2Right n (proj2 n X .AB w)) ∧
    mulABRight n (proj3 n X .A .B (grDiff2Right n w)) = proj2 n X .AB w := by
  refine Submodule.span_induction
    (p := fun w _ =>
      proj3 n X .A .A (grDiff2Right n w) = proj3 n X .A .A (grDiff2Right n (proj2 n X .A w)) ∧
      proj3 n X .B .B (grDiff2Right n w) = proj3 n X .B .B (grDiff2Right n (proj2 n X .B w)) ∧
      proj3 n X .B .A (grDiff2Right n w) = proj3 n X .B .A (grDiff2Right n (proj2 n X .AB w)) ∧
      mulABRight n (proj3 n X .A .B (grDiff2Right n w)) = proj2 n X .AB w) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, a, b, _, _, hb, rfl⟩
    have hb_sub : b.1 ∈ milnorSubalg (n + 1) := (mem_augDegLe.mp hb).1
    have hv := grBarComul_projK_vanish hb_sub
    have hb_sp : b = augProjK n .A b + augProjK n .B b + augProjK n .AB b := augProj_split n b
    have hX_idem : augProjK n X (augProjK n X a) = augProjK n X a := by
      rw [augProjK_comp, if_pos rfl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [proj3_grDiff2Right_comm_proj2, proj2_tmul, proj3_grDiff2Right_comm_proj2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, hX_idem]
      congr 2
      change TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n b) =
        TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n (augProjK n .A b))
      conv_lhs => rw [hb_sp]
      simp only [LinearMap.map_add]
      rw [hv.2.1 .A .A (Or.inl (by decide)), hv.2.2.1, add_zero, add_zero]
    · rw [proj3_grDiff2Right_comm_proj2, proj2_tmul, proj3_grDiff2Right_comm_proj2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, hX_idem]
      congr 2
      change TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n b) =
        TensorProduct.map (augProjK n .B) (augProjK n .B) (grBarComul n (augProjK n .B b))
      conv_lhs => rw [hb_sp]
      simp only [LinearMap.map_add]
      rw [hv.1 .B .B (Or.inl (by decide)), hv.2.2.2, zero_add, add_zero]
    · rw [proj3_grDiff2Right_comm_proj2, proj2_tmul, proj3_grDiff2Right_comm_proj2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, hX_idem]
      congr 2
      change TensorProduct.map (augProjK n .B) (augProjK n .A) (grBarComul n b) =
        TensorProduct.map (augProjK n .B) (augProjK n .A) (grBarComul n (augProjK n .AB b))
      conv_lhs => rw [hb_sp]
      simp only [LinearMap.map_add]
      rw [hv.1 .B .A (Or.inl (by decide)), hv.2.1 .B .A (Or.inr (by decide)), zero_add, zero_add]
    · rw [proj3_grDiff2Right_comm_proj2, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, proj2_tmul]
      change (TensorProduct.map LinearMap.id (mulAB n))
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal)
          ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n X a) ⊗ₜ[ZMod 2]
              TensorProduct.map (augProjK n .A) (augProjK n .B) (grBarComul n b)))) = _
      rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      have hAB_only : TensorProduct.map (augProjK n .A) (augProjK n .B) (grBarComul n b) =
          TensorProduct.map (augProjK n .A) (augProjK n .B) (grBarComul n (augProjK n .AB b)) := by
        conv_lhs => rw [hb_sp]
        simp only [LinearMap.map_add]
        rw [hv.1 .A .B (Or.inr (by decide)), hv.2.1 .A .B (Or.inl (by decide)), zero_add, zero_add]
      rw [hAB_only]
      exact (grBarComul_projAB hb_sub).1
  · simp only [LinearMap.map_zero, and_self]
  · intro x y _ _ ⟨h1a, h1b, h1c, h1d⟩ ⟨h2a, h2b, h2c, h2d⟩
    simp only [LinearMap.map_add, h1a, h2a, h1b, h2b, h1c, h2c, h1d, h2d, and_self]
  · intro r x _ ⟨ha, hb, hc, hd⟩
    simp only [LinearMap.map_smul, ha, hb, hc, hd, and_self]

/-- **5-step domino**: if `r' ∈ cobar2Le n D` has `grDiff2 n r' = 0`, `proj2 n .A .A r' = 0`,
and `proj2 n .A .B r' = 0`, then all five `AB`-blocks vanish, leaving only `B ⊗ A` and `B ⊗ B`. -/
lemma proj2_domino {n D : ℕ} {r' : CobarTerm 2}
    (hr' : r' ∈ cobar2Le n D) (hgr : grDiff2 n r' = 0)
    (hAA : proj2 n .A .A r' = 0) (hAB : proj2 n .A .B r' = 0) :
    proj2 n .A .AB r' = 0 ∧
    proj2 n .AB .A r' = 0 ∧
    proj2 n .AB .B r' = 0 ∧
    proj2 n .B .AB r' = 0 ∧
    proj2 n .AB .AB r' = 0 ∧
    r' = proj2 n .B .A r' + proj2 n .B .B r' := by
  have hproj3 : ∀ X Y Z : AugKind,
      proj3 n X Y Z (grDiff2Left n r') + proj3 n X Y Z (grDiff2Right n r') = 0 := by
    intro X Y Z
    rw [← LinearMap.map_add, ← grDiff2_eq_left_add_right, hgr, LinearMap.map_zero]
  -- Step 1: (A, A, B) kills P_{A, AB}
  have hA_AB : proj2 n .A .AB r' = 0 := by
    have h1 := hproj3 .A .A .B
    rw [(proj3_grDiff2Left_reduction hr' .B).1, hAB, LinearMap.map_zero, LinearMap.map_zero,
      zero_add] at h1
    have h2 := congrArg (mulABRight n) h1
    rw [(proj3_grDiff2Right_reduction hr' .A).2.2.2, LinearMap.map_zero] at h2
    exact h2
  -- Step 2: (A, B, A) kills P_{AB, A}
  have hAB_A : proj2 n .AB .A r' = 0 := by
    have h1 := hproj3 .A .B .A
    rw [(proj3_grDiff2Right_reduction hr' .A).2.2.1, hA_AB, LinearMap.map_zero, LinearMap.map_zero,
      add_zero] at h1
    have h2 := congrArg (mulABLeft n) h1
    rw [(proj3_grDiff2Left_reduction hr' .A).2.2.2, LinearMap.map_zero] at h2
    exact h2
  -- Step 3: (A, B, B) kills P_{AB, B}
  have hAB_B : proj2 n .AB .B r' = 0 := by
    have h1 := hproj3 .A .B .B
    rw [(proj3_grDiff2Right_reduction hr' .A).2.1, hAB, LinearMap.map_zero, LinearMap.map_zero,
      add_zero] at h1
    have h2 := congrArg (mulABLeft n) h1
    rw [(proj3_grDiff2Left_reduction hr' .B).2.2.2, LinearMap.map_zero] at h2
    exact h2
  -- Step 4: (B, A, B) kills P_{B, AB}
  have hB_AB : proj2 n .B .AB r' = 0 := by
    have h1 := hproj3 .B .A .B
    rw [(proj3_grDiff2Left_reduction hr' .B).2.2.1, hAB_B, LinearMap.map_zero, LinearMap.map_zero,
      zero_add] at h1
    have h2 := congrArg (mulABRight n) h1
    rw [(proj3_grDiff2Right_reduction hr' .B).2.2.2, LinearMap.map_zero] at h2
    exact h2
  -- Step 5: (A, B, AB) kills P_{AB, AB}
  have hAB_AB : proj2 n .AB .AB r' = 0 := by
    have h1 := hproj3 .A .B .AB
    have hright0 : proj3 n .A .B .AB (grDiff2Right n r') = 0 := by
      have hA_zero : TensorProduct.map
          (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n .A))
          (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) r' = 0 := by
        have hsp : ∀ w : CobarTerm 2,
            TensorProduct.map
              (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n .A))
              (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) w =
            proj2 n .A .A w + proj2 n .A .B w + proj2 n .A .AB w := by
          intro w
          induction w using TensorProduct.induction_on with
          | zero => simp only [LinearMap.map_zero, add_zero]
          | tmul u b =>
            have hb : b = augProjK n .A b + augProjK n .B b + augProjK n .AB b := augProj_split n b
            have hp : ∀ Y : AugKind,
                proj2 n .A Y (u ⊗ₜ[ZMod 2] b) =
                  (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n .A)) u ⊗ₜ[ZMod 2]
                    augProjK n Y b := fun Y => by
              rw [proj2, TensorProduct.map_tmul]
            rw [TensorProduct.map_tmul, LinearMap.id_apply, hp .A, hp .B, hp .AB]
            conv_lhs => rw [hb]
            simp only [TensorProduct.tmul_add]
          | add x y hx hy => simp only [LinearMap.map_add, hx, hy]; abel
        rw [hsp r', hAA, hAB, hA_AB, add_zero, add_zero]
      rw [proj3_grDiff2Right_comm_proj2]
      have hfac : ∀ w : CobarTerm 2,
          TensorProduct.map
            (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n .A))
            (TensorProduct.map (augProjK n .B) (augProjK n .AB) ∘ₗ grBarComul n) w =
          TensorProduct.map LinearMap.id
            (TensorProduct.map (augProjK n .B) (augProjK n .AB) ∘ₗ grBarComul n)
            (TensorProduct.map
              (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjK n .A))
              (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp only [LinearMap.map_zero]
        | tmul u b => simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        | add x y hx hy => simp only [LinearMap.map_add, hx, hy]
      rw [hfac r', hA_zero, LinearMap.map_zero, LinearEquiv.map_zero]
    rw [hright0, add_zero] at h1
    have h2 := congrArg (mulABLeft n) h1
    rw [(proj3_grDiff2Left_reduction hr' .AB).2.2.2, LinearMap.map_zero] at h2
    exact h2
  refine ⟨hA_AB, hAB_A, hAB_B, hB_AB, hAB_AB, ?_⟩
  conv_lhs => rw [proj2_split n r']
  rw [hAA, hAB, hA_AB, hAB_A, hAB_B, hB_AB, hAB_AB]
  abel

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span
