import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main

/-!
# Additive Mod 2 Singular Cohomology of Finite Complex Projective Spaces `ℂPⁿ`

Proves by induction on `n` that for every `n : ℕ`:
- `cpn_even_finrank`: `k ≤ n → Module.finrank (ZMod 2) (SingCohomology (CPn n) (2 * k)) = 1`
- `cpn_odd_subsingleton`: `Subsingleton (SingCohomology (CPn n) (2 * k + 1))`
- `cpn_high_subsingleton`: `2 * n < k → Subsingleton (SingCohomology (CPn n) k)`
- `cpIncl_cohomologyMap_bijective`: `k ≤ 2 * n → Function.Bijective (cohomologyMap (cpIncl n) k)`

Uses `HomotopyInvariance.bundle`, `PairLES.bundle`, `Excision.bundle`, and `SphereCoho.bundle`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model

/-! ### General cohomology & exact-sequence helpers -/

lemma cohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (u : C(Y, Z)) (v : C(X, Y)) (k : ℕ) :
    cohomologyMap (u.comp v) k = (cohomologyMap v k).comp (cohomologyMap u k) := by
  apply LinearMap.ext; intro x
  cases k with
  | zero => apply Subtype.ext; rfl
  | succ n => induction x using Submodule.Quotient.induction_on with | _ φ => rfl

lemma cohomologyMap_id {X : Type} [TopologicalSpace X] (k : ℕ) :
    cohomologyMap (ContinuousMap.id X) k = LinearMap.id := by
  apply LinearMap.ext; intro x
  cases k with
  | zero => apply Subtype.ext; rfl
  | succ n => induction x using Submodule.Quotient.induction_on with | _ φ => rfl

noncomputable def cohomologyEquivOfHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (k : ℕ) :
    SingCohomology Y k ≃ₗ[ZMod 2] SingCohomology X k :=
  LinearEquiv.ofLinear (cohomologyMap f k) (cohomologyMap g k)
    (by rw [← cohomologyMap_comp,
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hgf k,
      cohomologyMap_id])
    (by rw [← cohomologyMap_comp,
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hfg k,
      cohomologyMap_id])

noncomputable def cohomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) :
    SingCohomology Y k ≃ₗ[ZMod 2] SingCohomology X k :=
  LinearEquiv.ofLinear (cohomologyMap (e : C(X, Y)) k) (cohomologyMap (e.symm : C(Y, X)) k)
    (by
      rw [← cohomologyMap_comp]
      have h : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
        ext x; exact e.symm_apply_apply x
      rw [h, cohomologyMap_id])
    (by
      rw [← cohomologyMap_comp]
      have h : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
        ext y; exact e.apply_symm_apply y
      rw [h, cohomologyMap_id])

lemma relCohomologyMap_comp_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, e x ∈ B ↔ x ∈ A) (k : ℕ) :
    (relCohomologyMap (e : C(X, Y)) (fun x hx => (hAB x).mpr hx) k).comp
      (relCohomologyMap (e.symm : C(Y, X)) (fun y hy => (hAB (e.symm y)).mp (by simpa using hy)) k) =
      LinearMap.id := by
  apply LinearMap.ext; intro x
  cases k with
  | zero =>
      apply Subtype.ext; apply Subtype.ext; ext σ
      change x.1.1 (((e.symm : C(Y, X)).comp (e : C(X, Y))).comp σ) = x.1.1 σ
      exact congrArg x.1.1 (ContinuousMap.ext fun t => e.symm_apply_apply (σ t))
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
          change φ.1.1 (((e.symm : C(Y, X)).comp (e : C(X, Y))).comp σ) = φ.1.1 σ
          exact congrArg φ.1.1 (ContinuousMap.ext fun t => e.symm_apply_apply (σ t))

noncomputable def relCohomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, e x ∈ B ↔ x ∈ A) (k : ℕ) :
    RelSingCohomology Y B k ≃ₗ[ZMod 2] RelSingCohomology X A k :=
  LinearEquiv.ofLinear
    (relCohomologyMap (e : C(X, Y)) (fun x hx => (hAB x).mpr hx) k)
    (relCohomologyMap (e.symm : C(Y, X)) (fun y hy => (hAB (e.symm y)).mp (by simpa using hy)) k)
    (relCohomologyMap_comp_homeo e hAB k)
    (by
      have hAB' : ∀ y, e.symm y ∈ A ↔ y ∈ B := fun y => by simpa using (hAB (e.symm y)).symm
      exact relCohomologyMap_comp_homeo e.symm hAB' k)

lemma bijective_of_exact_zero {V₁ V₂ V₃ V₄ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    [AddCommGroup V₃] [Module (ZMod 2) V₃]
    [AddCommGroup V₄] [Module (ZMod 2) V₄]
    [Subsingleton V₁] [Subsingleton V₄]
    (f : V₁ →ₗ[ZMod 2] V₂) (g : V₂ →ₗ[ZMod 2] V₃) (h : V₃ →ₗ[ZMod 2] V₄)
    (h1 : LinearMap.range f = LinearMap.ker g)
    (h2 : LinearMap.range g = LinearMap.ker h) :
    Function.Bijective g := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [← h1] at hx
    rcases hx with ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
  · intro z
    have hz : z ∈ LinearMap.ker h := by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    rw [← h2] at hz
    exact hz

lemma subsingleton_of_exact_zero {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    [AddCommGroup V₃] [Module (ZMod 2) V₃]
    [Subsingleton V₁] [Subsingleton V₃]
    (f : V₁ →ₗ[ZMod 2] V₂) (g : V₂ →ₗ[ZMod 2] V₃)
    (h1 : LinearMap.range f = LinearMap.ker g) :
    Subsingleton V₂ := by
  refine ⟨fun a b => ?_⟩
  have hker : a - b ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← h1] at hker
  rcases hker with ⟨y, hy⟩
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact sub_eq_zero.mp hy.symm

lemma bijective_of_finrank_one {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W)
    (hV : Module.finrank (ZMod 2) V = 1)
    (hW : Module.finrank (ZMod 2) W = 1)
    (hne : ∃ v : V, f v ≠ 0) :
    Function.Bijective f := by
  haveI : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  rcases hne with ⟨v, hv⟩
  have hr_pos : 0 < Module.finrank (ZMod 2) (LinearMap.range f) := by
    by_contra h0
    have h0' : Module.finrank (ZMod 2) (LinearMap.range f) = 0 := by omega
    have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp h0'
    have hmem : f v ∈ LinearMap.range f := ⟨v, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv hmem
  have hr_le : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
    rw [← hW]; exact Submodule.finrank_le (LinearMap.range f)
  have hr_eq : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by omega
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (hr_eq.trans hW.symm)
  have hker0 : Module.finrank (ZMod 2) (LinearMap.ker f) = 0 := by
    have hrt := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hker0
  exact ⟨hinj, hsurj⟩

/-! ### Cohomology of `PUnit` and contractible spaces -/

lemma finrank_singCohomology_punit_zero :
    Module.finrank (ZMod 2) (SingCohomology PUnit 0) = 1 := by
  let c0 : SingSimplex PUnit 0 := ContinuousMap.const _ PUnit.unit
  have huniq : ∀ σ : SingSimplex PUnit 0, σ = c0 := fun _ => by ext t
  let e : SingCohomology PUnit 0 ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x.1 c0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨fun _ => a, by
        ext σ
        change ∑ _ : Fin 2, a = 0
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
        rw [h2, zero_mul]⟩
      left_inv := fun x => by apply Subtype.ext; ext σ; rw [huniq σ]
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

lemma subsingleton_singCohomology_punit_succ (k : ℕ) :
    Subsingleton (SingCohomology PUnit (k + 1)) := by
  let c : ∀ r : ℕ, SingSimplex PUnit r := fun _ => ContinuousMap.const _ PUnit.unit
  have huniq : ∀ {r : ℕ} (σ : SingSimplex PUnit r), σ = c r := fun _ => by ext t
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    induction y using Submodule.Quotient.induction_on with
    | _ ψ =>
      change Submodule.Quotient.mk φ = Submodule.Quotient.mk ψ
      rw [Submodule.Quotient.eq]
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hkz : ∀ z : LinearMap.ker (coboundary PUnit (k + 1)), z.1 = 0 := by
          intro z; ext σ; rw [huniq σ]
          have hz := congrFun (LinearMap.mem_ker.mp z.2) (c (k + 2))
          change ∑ j : Fin (k + 3), z.1 ((c (k + 2)).comp (faceMap j)) = 0 at hz
          have hc : ∀ j : Fin (k + 3), (c (k + 2)).comp (faceMap j) = c (k + 1) := fun _ => huniq _
          simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hz
          have hodd : ((k + 3 : ℕ) : ZMod 2) = 1 := by
            have hk : k + 3 = 2 * (r + 1) + 1 := by omega
            rw [hk]; push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2]; simp
          rw [nsmul_eq_mul, hodd, one_mul] at hz; exact hz
        refine ⟨0, ?_⟩; apply Subtype.ext; rw [map_zero]
        change (0 : SingCochain PUnit (k + 1)) = φ.1 - ψ.1
        rw [hkz φ, hkz ψ, sub_zero]
      · refine ⟨fun _ => (φ.1 - ψ.1) (c (k + 1)), ?_⟩
        apply Subtype.ext; ext σ; rw [huniq σ]
        change ∑ _ : Fin (k + 2), (φ.1 - ψ.1) (c (k + 1)) = (φ.1 - ψ.1) (c (k + 1))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
          have hk : k + 2 = 2 * (r + 1) + 1 := by omega
          rw [hk]; push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2]; simp
        rw [hodd, one_mul]

lemma cohomologyOne_ne_zero {X : Type} [TopologicalSpace X] (x₀ : X) :
    cohomologyOne X ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) (ContinuousMap.const (StdSimplex 0) x₀)
  exact one_ne_zero h1

lemma cohomologyMap_zero_cohomologyOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

/-! ### Base case `CPn 0 ≃ₜ PUnit` -/

def cp0HomeoPUnit : CPn 0 ≃ₜ PUnit where
  toFun := fun _ => PUnit.unit
  invFun := fun _ => Quotient.mk (cpSetoid 0)
    ⟨fun _ => 1, by simp⟩
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ z =>
      apply Quotient.sound
      have hz1 : ‖z.1 0‖ ^ 2 = 1 := by simpa using z.2
      have hzn : ‖z.1 0‖ = 1 := by nlinarith [norm_nonneg (z.1 0)]
      refine ⟨z.1 0, hzn, fun i => ?_⟩
      have hi : i = 0 := Fin.eq_zero i
      subst hi; simp
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-! ### Inductive geometry on `CPn (n + 1)` -/

/-- The quotient map `UnitSphereC n → CPn n` is an open map. -/
lemma cpQuot_isOpenMap (n : ℕ) : IsOpenMap (cpQuot n) := by
  intro U hU
  change IsOpen (Quotient.mk (cpSetoid n) ⁻¹' (Quotient.mk (cpSetoid n) '' U))
  have hpre : Quotient.mk (cpSetoid n) ⁻¹' (Quotient.mk (cpSetoid n) '' U) =
      ⋃ u : { u : ℂ // ‖u‖ = 1 },
        (fun z : UnitSphereC n => (⟨fun i => u.1⁻¹ * z.1 i, by
          have hu : ‖u.1⁻¹‖ = 1 := by rw [norm_inv, u.2, inv_one]
          simpa [norm_mul, hu] using z.2⟩ : UnitSphereC n)) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hwz⟩
      rcases Quotient.exact hwz with ⟨u, hu, hzw⟩
      refine ⟨⟨u, hu⟩, ?_⟩
      have hne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      have hu' : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
      have heq : (⟨fun i => u⁻¹ * z.1 i, by simpa [norm_mul, hu'] using z.2⟩ : UnitSphereC n) = w := by
        apply Subtype.ext; funext i
        dsimp only
        rw [hzw i, inv_mul_cancel_left₀ hne]
      rwa [heq]
    · rintro ⟨⟨u, hu⟩, hz⟩
      have hu' : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
      refine ⟨⟨fun i => u⁻¹ * z.1 i, by simpa [norm_mul, hu'] using z.2⟩, hz, ?_⟩
      refine @Quotient.sound _ (cpSetoid n) _ _ ⟨u, hu, fun i => ?_⟩
      have hne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      change z.1 i = u * (u⁻¹ * z.1 i)
      rw [mul_inv_cancel_left₀ hne]
  rw [hpre]
  refine isOpen_iUnion fun u => hU.preimage ?_
  apply Continuous.subtype_mk
  apply continuous_pi; intro i
  exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

/-- The squared norm of the last homogeneous coordinate `‖z_{n+1}‖²` on `CPn (n + 1)`. -/
noncomputable def lastSq (n : ℕ) : C(CPn (n + 1), ℝ) where
  toFun := Quotient.lift (fun z : UnitSphereC (n + 1) => ‖z.1 (Fin.last (n + 1))‖ ^ 2) (by
    intro z w ⟨u, hu, hzw⟩
    dsimp only
    rw [hzw (Fin.last (n + 1)), norm_mul, hu, one_mul])
  continuous_toFun := continuous_quot_lift _
    (((continuous_norm.comp ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val)).pow 2))

/-- Open collar `A = { [z] ∈ CPn (n + 1) | ‖z_{n+1}‖² < 3/4 }` around `CPn n`. -/
def cpCollar (n : ℕ) : Set (CPn (n + 1)) :=
  { x | lastSq n x < 3 / 4 }

/-- Smaller open collar `U = { [z] ∈ CPn (n + 1) | ‖z_{n+1}‖² < 1/4 }` to excise. -/
def cpExciseOpen (n : ℕ) : Set (CPn (n + 1)) :=
  { x | lastSq n x < 1 / 4 }

lemma isOpen_cpCollar (n : ℕ) : IsOpen (cpCollar n) :=
  isOpen_lt (lastSq n).continuous continuous_const

lemma closure_cpExciseOpen_subset_interior_cpCollar (n : ℕ) :
    closure (cpExciseOpen n) ⊆ interior (cpCollar n) := by
  rw [(isOpen_cpCollar n).interior_eq]
  have hsub : cpExciseOpen n ⊆ { x | lastSq n x ≤ 1 / 4 } :=
    fun _ hx => le_of_lt (show lastSq n _ < 1 / 4 from hx)
  have hcl : IsClosed { x : CPn (n + 1) | lastSq n x ≤ 1 / 4 } :=
    isClosed_le (lastSq n).continuous continuous_const
  exact (closure_minimal hsub hcl).trans (fun _ hx => by
    change lastSq n _ < 3 / 4
    change lastSq n _ ≤ 1 / 4 at hx
    linarith)

lemma cpIncl_mem_cpCollar (n : ℕ) (x : CPn n) : cpIncl n x ∈ cpCollar n := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change ‖(if hi : (Fin.last (n + 1)).1 < n + 1 then z.1 ⟨(Fin.last (n + 1)).1, hi⟩ else 0)‖ ^ 2 < 3 / 4
    have hnot : ¬ (Fin.last (n + 1)).1 < n + 1 := by simp [Fin.last]
    rw [dif_neg hnot]; norm_num

/-- Inclusion `CPn n → cpCollar n`. -/
def cpInclToCollar (n : ℕ) : C(CPn n, cpCollar n) where
  toFun x := ⟨cpIncl n x, cpIncl_mem_cpCollar n x⟩
  continuous_toFun := (cpIncl n).continuous.subtype_mk _

private lemma sum_init_eq_one_sub_last (n : ℕ) (z : UnitSphereC (n + 1)) :
    (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) = 1 - ‖z.1 (Fin.last (n + 1))‖ ^ 2 := by
  have h := z.2
  rw [Fin.sum_univ_castSucc] at h
  linarith

/-- Retraction `cpCollar n → CPn n` dropping the last coordinate and normalizing. -/
noncomputable def cpCollarRetract (n : ℕ) : C(cpCollar n, CPn n) where
  toFun x :=
    Quotient.liftOn x.1 (fun z =>
      let S := ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2
      if hS : 0 < S then
        Quotient.mk (cpSetoid n)
          ⟨fun i => z.1 i.castSucc / (Real.sqrt S : ℂ), by
            have hsqrt_ne : Real.sqrt S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
            have hsq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt (le_of_lt hS)
            calc ∑ i : Fin (n + 1), ‖z.1 i.castSucc / (Real.sqrt S : ℂ)‖ ^ 2
                = ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2 / (Real.sqrt S) ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg S), div_pow]
              _ = (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) / S := by
                    rw [← Finset.sum_div, hsq]
              _ = 1 := div_self (ne_of_gt hS)⟩
      else Quotient.mk (cpSetoid n) ⟨fun i => if i = 0 then 1 else 0, by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h⟩)
      (by
        intro z w ⟨u, hu, hzw⟩
        have hSeq : (∑ i : Fin (n + 1), ‖w.1 i.castSucc‖ ^ 2) =
            (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hzw i.castSucc, norm_mul, hu, one_mul]
        dsimp only
        by_cases hS : 0 < ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2
        · have hSw : 0 < ∑ i : Fin (n + 1), ‖w.1 i.castSucc‖ ^ 2 := by linarith
          rw [dif_pos hS, dif_pos hSw]
          refine @Quotient.sound _ (cpSetoid n) _ _ ?_
          refine ⟨u, hu, fun i => ?_⟩
          change w.1 i.castSucc / _ = u * (z.1 i.castSucc / _)
          rw [hSeq, hzw i.castSucc, mul_div_assoc]
        · have hSw : ¬ 0 < ∑ i : Fin (n + 1), ‖w.1 i.castSucc‖ ^ 2 := by linarith
          rw [dif_neg hS, dif_neg hSw])
  continuous_toFun := by
    let A0 := { z : UnitSphereC (n + 1) // ‖z.1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 }
    let qA : A0 → cpCollar n :=
      fun z => ⟨Quotient.mk (cpSetoid (n + 1)) z.1, z.2⟩
    have hqA_quot : Topology.IsQuotientMap qA := by
      have hqm : Topology.IsQuotientMap (cpQuot (n + 1)) := ⟨Quotient.mk_surjective, rfl⟩
      exact hqm.restrictPreimage_isOpen (isOpen_cpCollar n)
    rw [hqA_quot.continuous_iff]
    let fA0 : A0 → CPn n := fun z =>
      Quotient.mk (cpSetoid n)
        ⟨fun i => z.1.1 i.castSucc /
            (Real.sqrt (∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2) : ℂ), by
          have hS : 0 < ∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2 := by
            rw [sum_init_eq_one_sub_last]; linarith [z.2]
          have hsq : (Real.sqrt (∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2)) ^ 2 =
              ∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2 := Real.sq_sqrt (le_of_lt hS)
          calc ∑ i : Fin (n + 1), ‖z.1.1 i.castSucc /
                  (Real.sqrt (∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2) : ℂ)‖ ^ 2
              = ∑ i : Fin (n + 1), ‖z.1.1 i.castSucc‖ ^ 2 /
                  (Real.sqrt (∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2)) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow]
            _ = (∑ i : Fin (n + 1), ‖z.1.1 i.castSucc‖ ^ 2) /
                  (∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2) := by rw [← Finset.sum_div, hsq]
            _ = 1 := div_self (ne_of_gt hS)⟩
    have hfA0 : Continuous fA0 := by
      apply continuous_quot_mk.comp
      apply Continuous.subtype_mk
      apply continuous_pi; intro i
      have hScont : Continuous (fun z : A0 => ∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2) :=
        continuous_finset_sum _ fun j _ =>
          (continuous_norm.comp ((continuous_apply j.castSucc).comp
            (continuous_subtype_val.comp continuous_subtype_val))).pow 2
      exact ((continuous_apply i.castSucc).comp (continuous_subtype_val.comp continuous_subtype_val)).div
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hScont))
        (fun z => by
          have hS : 0 < ∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2 := by
            rw [sum_init_eq_one_sub_last]; linarith [z.2]
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hS)))
    exact hfA0.congr fun z => by
      have hS : 0 < ∑ j : Fin (n + 1), ‖z.1.1 j.castSucc‖ ^ 2 := by
        rw [sum_init_eq_one_sub_last]; linarith [z.2]
      dsimp only [fA0, Function.comp_apply, qA, Quotient.liftOn_mk]
      rw [dif_pos hS]

private lemma cpCollar_homotopy_exists (n : ℕ) :
    Nonempty (ContinuousMap.Homotopy ((cpInclToCollar n).comp (cpCollarRetract n))
      (ContinuousMap.id (cpCollar n))) := by
  -- Straight-line homotopy on the last coordinate from `t = 0` (`incl ∘ retract`) to `t = 1` (`id`)
  let D (t : unitInterval) (z : UnitSphereC (n + 1)) : ℝ :=
    (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) + ((t : ℝ) ^ 2) * ‖z.1 (Fin.last (n + 1))‖ ^ 2
  have hD_pos : ∀ (t : unitInterval) (z : UnitSphereC (n + 1)),
      ‖z.1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 → 0 < D t z := by
    intro t z hz
    have hS : 0 < ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2 := by
      rw [sum_init_eq_one_sub_last]; linarith
    have h2 : 0 ≤ ((t : ℝ) ^ 2) * ‖z.1 (Fin.last (n + 1))‖ ^ 2 := by positivity
    change 0 < (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) + ((t : ℝ) ^ 2) * ‖z.1 (Fin.last (n + 1))‖ ^ 2
    linarith
  let scaleZ (t : unitInterval) (z : UnitSphereC (n + 1)) (hpos : 0 < D t z) : UnitSphereC (n + 1) :=
    ⟨fun i => (if i = Fin.last (n + 1) then ((t : ℝ) : ℂ) * z.1 i else z.1 i) / (Real.sqrt (D t z) : ℂ), by
      have hsq : (Real.sqrt (D t z)) ^ 2 = D t z := Real.sq_sqrt (le_of_lt hpos)
      rw [Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin (n + 1),
          ‖(if i.castSucc = Fin.last (n + 1) then ((t : ℝ) : ℂ) * z.1 i.castSucc else z.1 i.castSucc) /
            (Real.sqrt (D t z) : ℂ)‖ ^ 2 =
          (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) / D t z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne
        rw [if_neg hne, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq]
      have hlast : ‖(if Fin.last (n + 1) = Fin.last (n + 1) then ((t : ℝ) : ℂ) * z.1 (Fin.last (n + 1))
            else z.1 (Fin.last (n + 1))) / (Real.sqrt (D t z) : ℂ)‖ ^ 2 =
          ((t : ℝ) ^ 2 * ‖z.1 (Fin.last (n + 1))‖ ^ 2) / D t z := by
        rw [if_pos rfl, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hsq]
      rw [hinit, hlast, ← add_div]
      exact div_self (ne_of_gt hpos)⟩
  have hscaleZ_mem : ∀ (t : unitInterval) (z : UnitSphereC (n + 1)) (hz : ‖z.1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4),
      ‖(scaleZ t z (hD_pos t z hz)).1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 := by
    intro t z hz
    have hpos := hD_pos t z hz
    have hsq : (Real.sqrt (D t z)) ^ 2 = D t z := Real.sq_sqrt (le_of_lt hpos)
    change ‖(if Fin.last (n + 1) = Fin.last (n + 1) then ((t : ℝ) : ℂ) * z.1 (Fin.last (n + 1))
        else z.1 (Fin.last (n + 1))) / (Real.sqrt (D t z) : ℂ)‖ ^ 2 < 3 / 4
    rw [if_pos rfl, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hsq]
    rw [div_lt_iff₀ hpos]
    have hS : ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2 = 1 - ‖z.1 (Fin.last (n + 1))‖ ^ 2 :=
      sum_init_eq_one_sub_last n z
    have ht2 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    have hzn : 0 ≤ ‖z.1 (Fin.last (n + 1))‖ ^ 2 := sq_nonneg _
    change (t : ℝ) ^ 2 * ‖z.1 (Fin.last (n + 1))‖ ^ 2 <
      3 / 4 * ((∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) + (t : ℝ) ^ 2 * ‖z.1 (Fin.last (n + 1))‖ ^ 2)
    rw [hS]
    nlinarith
  refine ⟨
    { toFun := fun tx =>
        Quotient.liftOn tx.2.1 (fun z =>
          if hpos : 0 < D tx.1 z then
            if hmem : ‖(scaleZ tx.1 z hpos).1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 then
              ⟨Quotient.mk (cpSetoid (n + 1)) (scaleZ tx.1 z hpos), hmem⟩
            else tx.2
          else tx.2)
          (by
            intro z w ⟨u, hu, hzw⟩
            have hDeq : D tx.1 w = D tx.1 z := by
              change (∑ i : Fin (n + 1), ‖w.1 i.castSucc‖ ^ 2) + _ =
                (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) + _
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [hzw i.castSucc, norm_mul, hu, one_mul]
              · rw [hzw (Fin.last (n + 1)), norm_mul, hu, one_mul]
            dsimp only
            by_cases h1 : 0 < D tx.1 z
            · have h3 : 0 < D tx.1 w := by linarith
              rw [dif_pos h1, dif_pos h3]
              have hne : ‖(scaleZ tx.1 w h3).1 (Fin.last (n + 1))‖ = ‖(scaleZ tx.1 z h1).1 (Fin.last (n + 1))‖ := by
                change ‖(if Fin.last (n + 1) = Fin.last (n + 1) then ((tx.1 : ℝ) : ℂ) * w.1 _ else _) / _‖ =
                  ‖(if Fin.last (n + 1) = Fin.last (n + 1) then ((tx.1 : ℝ) : ℂ) * z.1 _ else _) / _‖
                rw [if_pos rfl, if_pos rfl, hDeq, hzw (Fin.last (n + 1))]
                simp [norm_div, norm_mul, hu]
              by_cases h2 : ‖(scaleZ tx.1 z h1).1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4
              · have h4 : ‖(scaleZ tx.1 w h3).1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 := by rwa [hne]
                rw [dif_pos h2, dif_pos h4]
                apply Subtype.ext
                refine @Quotient.sound _ (cpSetoid (n + 1)) _ _ ?_
                refine ⟨u, hu, fun i => ?_⟩
                change (if i = Fin.last (n + 1) then ((tx.1 : ℝ) : ℂ) * w.1 i else w.1 i) / (Real.sqrt (D tx.1 w) : ℂ) =
                  u * ((if i = Fin.last (n + 1) then ((tx.1 : ℝ) : ℂ) * z.1 i else z.1 i) / (Real.sqrt (D tx.1 z) : ℂ))
                rw [hDeq, hzw i]; split_ifs <;> ring
              · have h4 : ¬ ‖(scaleZ tx.1 w h3).1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 := by rwa [hne]
                rw [dif_neg h2, dif_neg h4]
            · have h3 : ¬ 0 < D tx.1 w := by linarith
              rw [dif_neg h1, dif_neg h3])
      continuous_toFun := by
        let A0 := { z : UnitSphereC (n + 1) // ‖z.1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 }
        let qA : A0 → cpCollar n := fun z => ⟨Quotient.mk (cpSetoid (n + 1)) z.1, z.2⟩
        have hqA_open : IsOpenMap qA := by
          intro U hU
          rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
          have himg : qA '' (Subtype.val ⁻¹' V) =
              Subtype.val ⁻¹' (cpQuot (n + 1) '' (V ∩ (cpQuot (n + 1) ⁻¹' cpCollar n))) := by
            ext ⟨y, hy⟩
            simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
            constructor
            · rintro ⟨⟨z, hz⟩, hzV, hzy⟩
              exact ⟨z, ⟨hzV, hz⟩, congrArg Subtype.val hzy⟩
            · rintro ⟨z, ⟨hzV, hz⟩, hzy⟩
              exact ⟨⟨z, hz⟩, hzV, Subtype.ext hzy⟩
          rw [himg]
          exact ((cpQuot_isOpenMap (n + 1)) _ (hV.inter ((isOpen_cpCollar n).preimage (cpQuot (n + 1)).continuous))).preimage
            continuous_subtype_val
        have hqA_cont : Continuous qA :=
          ((cpQuot (n + 1)).continuous.comp continuous_subtype_val).subtype_mk _
        have hqA_surj : Function.Surjective qA := by
          rintro ⟨x, hx⟩
          induction x using Quotient.inductionOn with
          | _ z => exact ⟨⟨z, hx⟩, rfl⟩
        have hprod : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) qA) :=
          (IsOpenMap.id.prodMap hqA_open).isQuotientMap (continuous_id.prodMap hqA_cont)
            (Function.surjective_id.prodMap hqA_surj)
        rw [hprod.continuous_iff]
        let fH : unitInterval × A0 → cpCollar n := fun tz =>
          ⟨Quotient.mk (cpSetoid (n + 1)) (scaleZ tz.1 tz.2.1 (hD_pos tz.1 tz.2.1 tz.2.2)),
            hscaleZ_mem tz.1 tz.2.1 tz.2.2⟩
        have hfH : Continuous fH := by
          apply Continuous.subtype_mk
          apply continuous_quot_mk.comp
          apply Continuous.subtype_mk
          apply continuous_pi; intro i
          have hDcont : Continuous (fun tz : unitInterval × A0 => D tz.1 tz.2.1) := by
            refine (continuous_finset_sum _ fun j _ =>
              (continuous_norm.comp ((continuous_apply j.castSucc).comp
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).pow 2).add ?_
            exact ((continuous_subtype_val.comp continuous_fst).pow 2).mul
              ((continuous_norm.comp ((continuous_apply (Fin.last (n + 1))).comp
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).pow 2)
          have hnum : Continuous (fun tz : unitInterval × A0 =>
              if i = Fin.last (n + 1) then ((tz.1 : ℝ) : ℂ) * tz.2.1.1 i else tz.2.1.1 i) := by
            by_cases hi : i = Fin.last (n + 1)
            · simp only [if_pos hi]
              exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
                ((continuous_apply _).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
            · simp only [if_neg hi]
              exact (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
          exact hnum.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hDcont))
            (fun tz => Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hD_pos tz.1 tz.2.1 tz.2.2))))
        exact hfH.congr fun ⟨t, z⟩ => by
          dsimp only [fH, Function.comp_apply, Prod.map, id_eq, qA]
          simp only [Quotient.liftOn_mk]
          rw [dif_pos (hD_pos t z.1 z.2), dif_pos (hscaleZ_mem t z.1 z.2)]
      map_zero_left := fun x => by
        rcases x with ⟨x, hx⟩
        induction x using Quotient.inductionOn with
        | _ z =>
          have hz : ‖z.1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 := hx
          apply Subtype.ext
          dsimp only [cpInclToCollar, cpCollarRetract, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          simp only [Quotient.liftOn_mk]
          have hS : 0 < ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2 := by
            rw [sum_init_eq_one_sub_last]; linarith
          have hD0 : D 0 z = ∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2 := by
            simp [D]
          rw [dif_pos (hD_pos 0 z hz), dif_pos (hscaleZ_mem 0 z hz), dif_pos hS]
          change Quotient.mk (cpSetoid (n + 1)) (scaleZ 0 z (hD_pos 0 z hz)) =
            Quotient.mk (cpSetoid (n + 1)) (unitSphereCInclLe (Nat.le_succ n) _)
          congr 1; apply Subtype.ext; funext i
          change (if i = Fin.last (n + 1) then ((0 : ℝ) : ℂ) * z.1 i else z.1 i) / (Real.sqrt (D 0 z) : ℂ) =
            if hi : i.1 < n + 1 then z.1 (⟨i.1, hi⟩ : Fin (n + 1)).castSucc / (Real.sqrt (∑ j : Fin (n + 1), ‖z.1 j.castSucc‖ ^ 2) : ℂ) else 0
          rw [hD0]
          by_cases hi : i = Fin.last (n + 1)
          · subst hi
            have hnot : ¬ (Fin.last (n + 1)).1 < n + 1 := by simp [Fin.last]
            rw [if_pos rfl, dif_neg hnot]; simp
          · have hlt : i.1 < n + 1 := by
              have h1 := i.isLt
              have h2 : i.1 ≠ n + 1 := fun h => hi (Fin.ext h)
              omega
            rw [if_neg hi, dif_pos hlt]; rfl
      map_one_left := fun x => by
        rcases x with ⟨x, hx⟩
        induction x using Quotient.inductionOn with
        | _ z =>
          have hz : ‖z.1 (Fin.last (n + 1))‖ ^ 2 < 3 / 4 := hx
          apply Subtype.ext
          dsimp only [ContinuousMap.id_apply]
          simp only [Quotient.liftOn_mk]
          rw [dif_pos (hD_pos 1 z hz), dif_pos (hscaleZ_mem 1 z hz)]
          change Quotient.mk (cpSetoid (n + 1)) (scaleZ 1 z (hD_pos 1 z hz)) = Quotient.mk (cpSetoid (n + 1)) z
          have hD1 : D 1 z = 1 := by
            change (∑ i : Fin (n + 1), ‖z.1 i.castSucc‖ ^ 2) + 1 ^ 2 * ‖z.1 (Fin.last (n + 1))‖ ^ 2 = 1
            rw [sum_init_eq_one_sub_last]; ring
          congr 1; apply Subtype.ext; funext i
          change (if i = Fin.last (n + 1) then ((1 : ℝ) : ℂ) * z.1 i else z.1 i) / (Real.sqrt (D 1 z) : ℂ) = z.1 i
          rw [hD1, Real.sqrt_one]
          split_ifs <;> simp }⟩

/-- `cpCollar n` deformation retracts onto `CPn n` via `cpInclToCollar n` and `cpCollarRetract n`. -/
noncomputable def cpCollarCohomologyEquiv (n k : ℕ) :
    SingCohomology (cpCollar n) k ≃ₗ[ZMod 2] SingCohomology (CPn n) k := by
  have hcomp_id : (cpCollarRetract n).comp (cpInclToCollar n) = ContinuousMap.id (CPn n) := by
    ext x
    induction x using Quotient.inductionOn with
    | _ z =>
      change dite (0 < ∑ i : Fin (n + 1), ‖(unitSphereCInclLe (Nat.le_succ n) z).1 i.castSucc‖ ^ 2) _ _ =
        Quotient.mk (cpSetoid n) z
      have hsum : (∑ i : Fin (n + 1), ‖(unitSphereCInclLe (Nat.le_succ n) z).1 i.castSucc‖ ^ 2) = 1 := by
        have h1 : ∀ i : Fin (n + 1), (unitSphereCInclLe (Nat.le_succ n) z).1 i.castSucc = z.1 i := by
          intro i; change (if hi : i.1 < n + 1 then z.1 ⟨i.1, hi⟩ else 0) = z.1 i
          rw [dif_pos i.isLt]
        simp_rw [h1]; exact z.2
      rw [dif_pos (by linarith)]
      congr 1; apply Subtype.ext; funext i
      have h1 : (unitSphereCInclLe (Nat.le_succ n) z).1 i.castSucc = z.1 i := by
        change (if hi : i.1 < n + 1 then z.1 ⟨i.1, hi⟩ else 0) = z.1 i
        rw [dif_pos i.isLt]
      dsimp only
      rw [h1, hsum, Real.sqrt_one]; simp
  have hgf : ContinuousMap.Homotopy ((cpCollarRetract n).comp (cpInclToCollar n)) (ContinuousMap.id (CPn n)) := by
    rw [hcomp_id]; exact ContinuousMap.Homotopy.refl _
  exact cohomologyEquivOfHomotopy (cpInclToCollar n) (cpCollarRetract n)
    (Classical.choice (cpCollar_homotopy_exists n)) hgf k

/-! ### Homeomorphism `(cpExciseOpen n)ᶜ ≃ₜ ClosedBall (2 * n + 2)` and relative cohomology -/

/-- Equivalence `(Fin (n + 1) × Fin 2) ≃ Fin (2 * n + 2)`. -/
def cIdxEquiv (n : ℕ) : Fin (n + 1) × Fin 2 ≃ Fin (2 * n + 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

noncomputable def cToEuc (n : ℕ) (v : Fin (n + 1) → ℂ) : EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  (EuclideanSpace.equiv (Fin (2 * n + 2)) ℝ).symm fun j =>
    let p := (cIdxEquiv n).symm j
    if p.2 = 0 then (v p.1).re else (v p.1).im

def eucToC (n : ℕ) (y : EuclideanSpace ℝ (Fin (2 * n + 2))) : Fin (n + 1) → ℂ :=
  fun i => ⟨y (cIdxEquiv n (i, 0)), y (cIdxEquiv n (i, 1))⟩

private lemma cToEuc_norm_sq (n : ℕ) (v : Fin (n + 1) → ℂ) :
    ‖cToEuc n v‖ ^ 2 = ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ j : Fin (2 * n + 2), ‖(cToEuc n v) j‖ ^ 2
      = ∑ p : Fin (n + 1) × Fin 2, ‖(cToEuc n v) (cIdxEquiv n p)‖ ^ 2 :=
          (Fintype.sum_equiv (cIdxEquiv n) _ _ fun _ => rfl).symm
    _ = ∑ i : Fin (n + 1), ∑ b : Fin 2, ‖(cToEuc n v) (cIdxEquiv n (i, b))‖ ^ 2 :=
          Fintype.sum_prod_type _
    _ = ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          change ‖if ((cIdxEquiv n).symm (cIdxEquiv n (i, 0))).2 = 0 then _ else _‖ ^ 2 +
            ‖if ((cIdxEquiv n).symm (cIdxEquiv n (i, 1))).2 = 0 then _ else _‖ ^ 2 = ‖v i‖ ^ 2
          simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            Real.norm_eq_abs, sq_abs]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma eucToC_norm_sq (n : ℕ) (y : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    (∑ i : Fin (n + 1), ‖eucToC n y i‖ ^ 2) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  symm
  calc ∑ j : Fin (2 * n + 2), ‖y j‖ ^ 2
      = ∑ p : Fin (n + 1) × Fin 2, ‖y (cIdxEquiv n p)‖ ^ 2 :=
          (Fintype.sum_equiv (cIdxEquiv n) _ _ fun _ => rfl).symm
    _ = ∑ i : Fin (n + 1), ∑ b : Fin 2, ‖y (cIdxEquiv n (i, b))‖ ^ 2 :=
          Fintype.sum_prod_type _
    _ = ∑ i : Fin (n + 1), ‖eucToC n y i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          simp only [eucToC, Real.norm_eq_abs, sq_abs]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only; ring

private lemma eucToC_cToEuc (n : ℕ) (v : Fin (n + 1) → ℂ) : eucToC n (cToEuc n v) = v := by
  funext i
  apply Complex.ext <;> simp [eucToC, cToEuc]

private lemma cToEuc_eucToC (n : ℕ) (y : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    cToEuc n (eucToC n y) = y := by
  ext j
  change (if ((cIdxEquiv n).symm j).2 = 0 then (eucToC n y ((cIdxEquiv n).symm j).1).re
    else (eucToC n y ((cIdxEquiv n).symm j).1).im) = y j
  have h : (cIdxEquiv n) ((cIdxEquiv n).symm j) = j := (cIdxEquiv n).apply_symm_apply j
  rcases eq : (cIdxEquiv n).symm j with ⟨i, b⟩
  rw [eq] at h
  fin_cases b
  · change y (cIdxEquiv n (i, 0)) = y j; exact congrArg y h
  · change y (cIdxEquiv n (i, 1)) = y j; exact congrArg y h

private noncomputable def capToBallFun (n : ℕ) (x : ((cpExciseOpen n)ᶜ : Set (CPn (n + 1)))) :
    ClosedBall (2 * n + 2) :=
  let c : ℝ := Real.sqrt (3 / 4)
  Quotient.liftOn x.1 (fun z =>
    if _ : 0 < ‖z.1 (Fin.last (n + 1))‖ then
      let v : Fin (n + 1) → ℂ := fun i =>
        (z.1 i.castSucc * starRingEnd ℂ (z.1 (Fin.last (n + 1)))) /
          ((‖z.1 (Fin.last (n + 1))‖ * c : ℝ) : ℂ)
      if hv : ‖cToEuc n v‖ ≤ 1 then
        ⟨cToEuc n v, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv⟩
      else ⟨0, by simp [Metric.mem_closedBall]⟩
    else ⟨0, by simp [Metric.mem_closedBall]⟩)
    (by
      intro z w ⟨u, hu, hzw⟩
      have hnorm_last : ‖w.1 (Fin.last (n + 1))‖ = ‖z.1 (Fin.last (n + 1))‖ := by
        rw [hzw (Fin.last (n + 1)), norm_mul, hu, one_mul]
      have hv_eq : (fun i : Fin (n + 1) =>
          (w.1 i.castSucc * starRingEnd ℂ (w.1 (Fin.last (n + 1)))) /
            ((‖w.1 (Fin.last (n + 1))‖ * c : ℝ) : ℂ)) =
          (fun i : Fin (n + 1) =>
            (z.1 i.castSucc * starRingEnd ℂ (z.1 (Fin.last (n + 1)))) /
              ((‖z.1 (Fin.last (n + 1))‖ * c : ℝ) : ℂ)) := by
        funext i
        rw [hnorm_last, hzw i.castSucc, hzw (Fin.last (n + 1)), map_mul]
        have huu : u * starRingEnd ℂ u = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
        have hnum : u * z.1 i.castSucc * (starRingEnd ℂ u * starRingEnd ℂ (z.1 (Fin.last (n + 1)))) =
            z.1 i.castSucc * starRingEnd ℂ (z.1 (Fin.last (n + 1))) := by
          calc u * z.1 i.castSucc * (starRingEnd ℂ u * starRingEnd ℂ (z.1 (Fin.last (n + 1))))
              = (u * starRingEnd ℂ u) * (z.1 i.castSucc * starRingEnd ℂ (z.1 (Fin.last (n + 1)))) := by ring
            _ = z.1 i.castSucc * starRingEnd ℂ (z.1 (Fin.last (n + 1))) := by rw [huu, one_mul]
        rw [hnum]
      dsimp only
      rw [hv_eq, hnorm_last])

private noncomputable def capFromBallFun (n : ℕ) (y : ClosedBall (2 * n + 2)) :
    ((cpExciseOpen n)ᶜ : Set (CPn (n + 1))) :=
  let c : ℝ := Real.sqrt (3 / 4)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hy1 : ‖y.1‖ ^ 2 ≤ 1 := by
    have h : ‖y.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp y.2
    nlinarith [norm_nonneg y.1]
  have hrem : 1 / 4 ≤ 1 - (3 / 4) * ‖y.1‖ ^ 2 := by nlinarith
  let r : ℝ := Real.sqrt (1 - (3 / 4) * ‖y.1‖ ^ 2)
  have hr_sq : r ^ 2 = 1 - (3 / 4) * ‖y.1‖ ^ 2 := Real.sq_sqrt (by linarith)
  let z : UnitSphereC (n + 1) :=
    ⟨Fin.snoc (α := fun _ => ℂ) (fun i : Fin (n + 1) => (c : ℂ) * eucToC n y.1 i) (r : ℂ), by
      rw [Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin (n + 1),
          ‖Fin.snoc (α := fun _ => ℂ) (fun j : Fin (n + 1) => (c : ℂ) * eucToC n y.1 j) (r : ℂ) i.castSucc‖ ^ 2 =
          (3 / 4) * ‖y.1‖ ^ 2 := by
        simp_rw [Fin.snoc_castSucc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos),
          mul_pow, hc_sq, ← Finset.mul_sum, eucToC_norm_sq]
      have hlast : ‖Fin.snoc (α := fun _ => ℂ) (fun j : Fin (n + 1) => (c : ℂ) * eucToC n y.1 j) (r : ℂ) (Fin.last (n + 1))‖ ^ 2 =
          1 - (3 / 4) * ‖y.1‖ ^ 2 := by
        rw [Fin.snoc_last, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hr_sq]
      rw [hinit, hlast]; ring⟩
  ⟨Quotient.mk (cpSetoid (n + 1)) z, by
    change ¬ (‖z.1 (Fin.last (n + 1))‖ ^ 2 < 1 / 4)
    have hlast : ‖z.1 (Fin.last (n + 1))‖ ^ 2 = 1 - (3 / 4) * ‖y.1‖ ^ 2 := by
      change ‖Fin.snoc (α := fun _ => ℂ) _ (r : ℂ) (Fin.last (n + 1))‖ ^ 2 = _
      rw [Fin.snoc_last, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hr_sq]
    linarith⟩

/-- Homeomorphism between the closed cap `(cpExciseOpen n)ᶜ` and `ClosedBall (2 * n + 2)`. -/
noncomputable def capHomeoClosedBall (n : ℕ) :
    ((cpExciseOpen n)ᶜ : Set (CPn (n + 1))) ≃ₜ ClosedBall (2 * n + 2) := by
  let c : ℝ := Real.sqrt (3 / 4)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hfrom_cont : Continuous (capFromBallFun n) := by
    apply Continuous.subtype_mk
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi; intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))))
    · simp only [Fin.snoc_castSucc]
      refine continuous_const.mul ?_
      have heq : (fun y : ClosedBall (2 * n + 2) => eucToC n y.1 j) =
          fun y => (y.1 (cIdxEquiv n (j, 0)) : ℂ) + (y.1 (cIdxEquiv n (j, 1)) : ℂ) * Complex.I := by
        funext y; apply Complex.ext <;> simp [eucToC]
      rw [heq]
      exact (Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)).mul continuous_const)
  have hright : Function.RightInverse (capFromBallFun n) (capToBallFun n) := by
    intro y
    apply Subtype.ext
    have hy_le : ‖y.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp y.2
    have hy1 : ‖y.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y.1]
    have hrem : 1 / 4 ≤ 1 - (3 / 4) * ‖y.1‖ ^ 2 := by nlinarith
    set r : ℝ := Real.sqrt (1 - (3 / 4) * ‖y.1‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_norm : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
    unfold capToBallFun capFromBallFun
    dsimp only
    simp only [Quotient.liftOn_mk, Fin.snoc_castSucc, Fin.snoc_last]
    have hpos_r : 0 < ‖(r : ℂ)‖ := by linarith [hr_norm]
    rw [dif_pos hpos_r]
    have hv_eq : (fun i : Fin (n + 1) =>
        ((c : ℂ) * eucToC n y.1 i * starRingEnd ℂ (r : ℂ)) / ((‖(r : ℂ)‖ * c : ℝ) : ℂ)) =
        eucToC n y.1 := by
      funext i
      rw [hr_norm, Complex.conj_ofReal]
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
      push_cast
      field_simp [hrne, hcne]; ring
    dsimp only [c, r] at hv_eq
    simp only [hv_eq, cToEuc_eucToC, dif_pos hy_le]
  have hleft : Function.LeftInverse (capFromBallFun n) (capToBallFun n) := by
    intro x
    rcases x with ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | _ z =>
      have hge : 1 / 4 ≤ ‖z.1 (Fin.last (n + 1))‖ ^ 2 := not_lt.mp hx
      have hzn_pos : 0 < ‖z.1 (Fin.last (n + 1))‖ := by
        nlinarith [norm_nonneg (z.1 (Fin.last (n + 1)))]
      let v : Fin (n + 1) → ℂ := fun i =>
        (z.1 i.castSucc * starRingEnd ℂ (z.1 (Fin.last (n + 1)))) /
          ((‖z.1 (Fin.last (n + 1))‖ * c : ℝ) : ℂ)
      have hv_norm_sq : ‖cToEuc n v‖ ^ 2 = (1 - ‖z.1 (Fin.last (n + 1))‖ ^ 2) / (3 / 4) := by
        rw [cToEuc_norm_sq]
        have hterm : ∀ i : Fin (n + 1), ‖v i‖ ^ 2 = ‖z.1 i.castSucc‖ ^ 2 / (3 / 4) := by
          intro i
          simp only [v, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt hc_pos))]
          have hconj : ‖(starRingEnd ℂ) (z.1 (Fin.last (n + 1)))‖ = ‖z.1 (Fin.last (n + 1))‖ :=
            norm_star (z.1 (Fin.last (n + 1)))
          rw [hconj]
          have hzn_ne : ‖z.1 (Fin.last (n + 1))‖ ≠ 0 := ne_of_gt hzn_pos
          have hsq_ne : ‖z.1 (Fin.last (n + 1))‖ ^ 2 ≠ 0 := pow_ne_zero 2 hzn_ne
          rw [div_pow, mul_pow, mul_pow, hc_sq, mul_comm (‖z.1 (Fin.last (n + 1))‖ ^ 2) (3 / 4),
            mul_div_mul_right _ _ hsq_ne]
        simp_rw [hterm, ← Finset.sum_div, sum_init_eq_one_sub_last]
      have hv_le : ‖cToEuc n v‖ ≤ 1 := by
        have hsq : ‖cToEuc n v‖ ^ 2 ≤ 1 := by rw [hv_norm_sq]; linarith
        nlinarith [norm_nonneg (cToEuc n v)]
      have hto : capToBallFun n ⟨Quotient.mk (cpSetoid (n + 1)) z, hx⟩ =
          ⟨cToEuc n v, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_le⟩ := by
        unfold capToBallFun
        dsimp only [Quotient.liftOn_mk]
        rw [dif_pos hzn_pos, dif_pos hv_le]
      rw [hto]
      apply Subtype.ext
      unfold capFromBallFun
      dsimp only
      refine @Quotient.sound _ (cpSetoid (n + 1)) _ _ ?_
      let u : ℂ := z.1 (Fin.last (n + 1)) / (‖z.1 (Fin.last (n + 1))‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hzn_pos),
          div_self (ne_of_gt hzn_pos)]
      refine ⟨u, hu, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp only
        rw [Fin.snoc_last]
        have hrad : Real.sqrt (1 - (3 / 4) * ‖cToEuc n v‖ ^ 2) = ‖z.1 (Fin.last (n + 1))‖ := by
          rw [hv_norm_sq]
          have h1 : 1 - (3 / 4) * ((1 - ‖z.1 (Fin.last (n + 1))‖ ^ 2) / (3 / 4)) =
              ‖z.1 (Fin.last (n + 1))‖ ^ 2 := by ring
          rw [h1, Real.sqrt_sq (le_of_lt hzn_pos)]
        rw [hrad]
        have hne : (‖z.1 (Fin.last (n + 1))‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzn_pos)
        simp only [u]; exact (div_mul_cancel₀ _ hne).symm
      · dsimp only
        rw [Fin.snoc_castSucc, eucToC_cToEuc]
        have hne : (‖z.1 (Fin.last (n + 1))‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzn_pos)
        have hcne : (Real.sqrt (3 / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
        have hzz : z.1 (Fin.last (n + 1)) * starRingEnd ℂ (z.1 (Fin.last (n + 1))) =
            (‖z.1 (Fin.last (n + 1))‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have hmul : ((‖z.1 (Fin.last (n + 1))‖ * Real.sqrt (3 / 4) : ℝ) : ℂ) =
            (‖z.1 (Fin.last (n + 1))‖ : ℂ) * (Real.sqrt (3 / 4) : ℂ) := Complex.ofReal_mul _ _
        simp only [u, v, c, hmul]
        have hstep : ∀ (x y w d e : ℂ), d ≠ 0 → e ≠ 0 →
            (y / d) * (e * (x * w / (d * e))) = x * ((y * w) / d ^ 2) := by
          intro x y w d e hd he; field_simp [hd, he]; ring
        rw [hstep _ _ _ _ _ hne hcne, hzz, div_self (pow_ne_zero 2 hne), mul_one]
  haveI : CompactSpace (ClosedBall (2 * n + 2)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let eInv : ClosedBall (2 * n + 2) ≃ₜ ((cpExciseOpen n)ᶜ : Set (CPn (n + 1))) :=
    Continuous.homeoOfEquivCompactToT2 (f := ⟨capFromBallFun n, capToBallFun n, hright, hleft⟩) hfrom_cont
  exact eInv.symm

lemma capHomeoClosedBall_mem_collar_iff (n : ℕ) (x : ((cpExciseOpen n)ᶜ : Set (CPn (n + 1)))) :
    (1 / 3 : ℝ) < ‖(capHomeoClosedBall n x).1‖ ^ 2 ↔ x.1 ∈ cpCollar n := by
  let y := capHomeoClosedBall n x
  have hx : (capHomeoClosedBall n).symm y = x := (capHomeoClosedBall n).symm_apply_apply x
  rw [← hx, (capHomeoClosedBall n).apply_symm_apply]
  have hlast : lastSq n ((capHomeoClosedBall n).symm y).1 = 1 - (3 / 4) * ‖y.1‖ ^ 2 := by
    have hy1 : ‖y.1‖ ^ 2 ≤ 1 := by
      have h : ‖y.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp y.2
      nlinarith [norm_nonneg y.1]
    have hrem : 0 ≤ 1 - (3 / 4) * ‖y.1‖ ^ 2 := by nlinarith
    change ‖Fin.snoc (α := fun _ => ℂ) _ ((Real.sqrt (1 - (3 / 4) * ‖y.1‖ ^ 2) : ℝ) : ℂ) (Fin.last (n + 1))‖ ^ 2 = _
    rw [Fin.snoc_last, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem]
  change (1 / 3 : ℝ) < ‖y.1‖ ^ 2 ↔ lastSq n ((capHomeoClosedBall n).symm y).1 < 3 / 4
  rw [hlast]
  constructor <;> intro h <;> linarith

/-- Relative cohomology `H^k(CPn (n + 1), cpCollar n)` is `ℤ₂` in degree `2n+2` and `0` otherwise. -/
lemma relCohomology_cpCollar (n k : ℕ) :
    (k = 2 * n + 2 →
      Module.finrank (ZMod 2) (RelSingCohomology (CPn (n + 1)) (cpCollar n) k) = 1) ∧
    (k ≠ 2 * n + 2 →
      Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) k)) := by
  -- Step 1: Excision `H^k(CPn (n + 1), cpCollar n) ≃ H^k((cpExciseOpen n)ᶜ, cpCollar n ∩ ...)`
  have hexc := HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision
    (cpExciseOpen n) (cpCollar n) (closure_cpExciseOpen_subset_interior_cpCollar n) k
  let eExc : RelSingCohomology (CPn (n + 1)) (cpCollar n) k ≃ₗ[ZMod 2]
      RelSingCohomology ((cpExciseOpen n)ᶜ : Set (CPn (n + 1)))
        { x : ((cpExciseOpen n)ᶜ : Set (CPn (n + 1))) | x.1 ∈ cpCollar n } k :=
    LinearEquiv.ofBijective _ hexc
  -- Step 2: Homeomorphism to `(ClosedBall (2*n+2), Ann)` where `Ann = { y | 1/3 < ‖y‖^2 }`
  let Ann : Set (ClosedBall (2 * n + 2)) := { y | (1 / 3 : ℝ) < ‖y.1‖ ^ 2 }
  let eBall : RelSingCohomology (ClosedBall (2 * n + 2)) Ann k ≃ₗ[ZMod 2]
      RelSingCohomology ((cpExciseOpen n)ᶜ : Set (CPn (n + 1)))
        { x : ((cpExciseOpen n)ᶜ : Set (CPn (n + 1))) | x.1 ∈ cpCollar n } k :=
    relCohomologyEquivOfHomeomorph (capHomeoClosedBall n) (capHomeoClosedBall_mem_collar_iff n) k
  let eTotal : RelSingCohomology (CPn (n + 1)) (cpCollar n) k ≃ₗ[ZMod 2]
      RelSingCohomology (ClosedBall (2 * n + 2)) Ann k :=
    eExc.trans eBall.symm
  -- Step 3: `ClosedBall (2 * n + 2)` is contractible (`≃ₕ PUnit`)
  let toU : C(ClosedBall (2 * n + 2), PUnit) := ContinuousMap.const _ PUnit.unit
  let fromU : C(PUnit, ClosedBall (2 * n + 2)) := ContinuousMap.const _ ⟨0, by simp [Metric.mem_closedBall]⟩
  have hBall_hom : ∀ m : ℕ, SingCohomology (ClosedBall (2 * n + 2)) m ≃ₗ[ZMod 2] SingCohomology PUnit m := by
    intro m
    refine cohomologyEquivOfHomotopy fromU toU ?_ (ContinuousMap.Homotopy.refl _) m
    exact
      { toFun := fun ty =>
          ⟨(ty.1 : ℝ) • ty.2.1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ty.1.2.1]
            have hy : ‖ty.2.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp ty.2.2
            exact mul_le_one₀ ty.1.2.2 (norm_nonneg _) hy⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact (continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd)
        map_zero_left := fun _ => by apply Subtype.ext; simp [fromU, toU]
        map_one_left := fun _ => by apply Subtype.ext; simp }
  -- Step 4: `Ann` deformation retracts onto `Sphere (2 * n + 1)`
  let sToAnn : C(Sphere (2 * n + 1), Ann) :=
    { toFun := fun x => ⟨⟨x.1, Metric.sphere_subset_closedBall x.2⟩, by
        have hx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
        change (1 / 3 : ℝ) < ‖x.1‖ ^ 2
        rw [hx]; norm_num⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val }
  let annToS : C(Ann, Sphere (2 * n + 1)) :=
    { toFun := fun y => ⟨(‖y.1.1‖⁻¹) • y.1.1, by
        have hpos : 0 < ‖y.1.1‖ := by
          have h : (1 / 3 : ℝ) < ‖y.1.1‖ ^ 2 := y.2
          nlinarith [norm_nonneg y.1.1]
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
          inv_mul_cancel₀ (ne_of_gt hpos)]⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine Continuous.smul ?_ (continuous_subtype_val.comp continuous_subtype_val)
        refine Continuous.inv₀ (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)) ?_
        intro y
        have h : (1 / 3 : ℝ) < ‖y.1.1‖ ^ 2 := y.2
        nlinarith [norm_nonneg y.1.1] }
  have hAnn_hom : ∀ m : ℕ, SingCohomology Ann m ≃ₗ[ZMod 2] SingCohomology (Sphere (2 * n + 1)) m := by
    intro m
    have hcomp_s : annToS.comp sToAnn = ContinuousMap.id (Sphere (2 * n + 1)) := by
      ext x
      have hx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      simp [annToS, sToAnn, hx]
    refine cohomologyEquivOfHomotopy sToAnn annToS ?_ (by rw [hcomp_s]; exact ContinuousMap.Homotopy.refl _) m
    exact
      { toFun := fun ty =>
          let c := (1 - (ty.1 : ℝ)) * ‖ty.2.1.1‖⁻¹ + (ty.1 : ℝ)
          have hpos : 0 < ‖ty.2.1.1‖ := by
            have h : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
            nlinarith [norm_nonneg ty.2.1.1]
          have hy1 : ‖ty.2.1.1‖ ≤ 1 := by
            rw [← dist_zero_right]; exact Metric.mem_closedBall.mp ty.2.1.2
          have hc_nonneg : 0 ≤ c := by
            have h1 : 0 ≤ (1 - (ty.1 : ℝ)) * ‖ty.2.1.1‖⁻¹ :=
              mul_nonneg (sub_nonneg.mpr ty.1.2.2) (inv_nonneg.mpr (le_of_lt hpos))
            change 0 ≤ (1 - (ty.1 : ℝ)) * ‖ty.2.1.1‖⁻¹ + (ty.1 : ℝ)
            linarith [ty.1.2.1]
          have hnorm : ‖c • ty.2.1.1‖ = (1 - (ty.1 : ℝ)) + (ty.1 : ℝ) * ‖ty.2.1.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hc_nonneg, add_mul, mul_assoc,
              inv_mul_cancel₀ (ne_of_gt hpos), mul_one]
          ⟨⟨c • ty.2.1.1, by
              rw [Metric.mem_closedBall, dist_zero_right, hnorm]
              nlinarith [ty.1.2.1, ty.1.2.2]⟩, by
            change (1 / 3 : ℝ) < ‖c • ty.2.1.1‖ ^ 2
            rw [hnorm]
            have hge : ‖ty.2.1.1‖ ≤ (1 - (ty.1 : ℝ)) + (ty.1 : ℝ) * ‖ty.2.1.1‖ := by
              nlinarith [ty.1.2.1, ty.1.2.2]
            have h : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
            nlinarith [norm_nonneg ty.2.1.1]⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          apply Continuous.subtype_mk
          refine Continuous.smul ?_ (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
          have hinv : Continuous (fun ty : unitInterval × Ann => ‖ty.2.1.1‖⁻¹) :=
            Continuous.inv₀ (continuous_norm.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
              (fun ty => by
                have h : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
                nlinarith [norm_nonneg ty.2.1.1])
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hinv).add
            (continuous_subtype_val.comp continuous_fst)
        map_zero_left := fun y => by
          apply Subtype.ext; apply Subtype.ext
          simp [sToAnn, annToS]
        map_one_left := fun y => by
          apply Subtype.ext; apply Subtype.ext
          simp }
  -- Step 5: Pair LES of `(ClosedBall (2 * n + 2), Ann)`
  have hSphBundle := HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
    HopfInvariantOne.Impl.Cohomology.PairLES.bundle
    HopfInvariantOne.Impl.Cohomology.Excision.bundle
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hPair := hδ (ClosedBall (2 * n + 2)) Ann
  have hBall_fin0 : Module.finrank (ZMod 2) (SingCohomology (ClosedBall (2 * n + 2)) 0) = 1 := by
    rw [(hBall_hom 0).finrank_eq]; exact finrank_singCohomology_punit_zero
  have hAnn_fin0 : Module.finrank (ZMod 2) (SingCohomology Ann 0) = 1 := by
    rw [(hAnn_hom 0).finrank_eq]
    exact (hSphBundle.sphere (2 * n + 1) (by omega) 0).1 (Or.inl rfl)
  have hAnn_nonempty : Ann.Nonempty := by
    let e0 : Sphere (2 * n + 1) :=
      ⟨(EuclideanSpace.equiv (Fin (2 * n + 2)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        simp⟩
    exact ⟨(sToAnn e0).1, (sToAnn e0).2⟩
  have hres0_bij : Function.Bijective (cohomologyMap (subtypeIncl Ann) 0) := by
    refine bijective_of_finrank_one (cohomologyMap (subtypeIncl Ann) 0) hBall_fin0 hAnn_fin0 ?_
    refine ⟨cohomologyOne (ClosedBall (2 * n + 2)), ?_⟩
    rw [cohomologyMap_zero_cohomologyOne]
    obtain ⟨a₀, ha₀⟩ := hAnn_nonempty
    exact cohomologyOne_ne_zero ⟨a₀, ha₀⟩
  cases k with
  | zero =>
      refine ⟨fun h => by omega, fun _ => ?_⟩
      refine ⟨fun a b => ?_⟩
      apply eTotal.injective
      apply hPair.1
      have hsub : Subsingleton (RelSingCohomology (ClosedBall (2 * n + 2)) Ann 0) := by
        refine ⟨fun x y => hPair.1 ?_⟩
        apply hres0_bij.1
        have hx : relToAbsMap _ Ann 0 x ∈ LinearMap.ker (cohomologyMap (subtypeIncl Ann) 0) := by
          rw [← (hPair.2 0).1]; exact ⟨x, rfl⟩
        have hy : relToAbsMap _ Ann 0 y ∈ LinearMap.ker (cohomologyMap (subtypeIncl Ann) 0) := by
          rw [← (hPair.2 0).1]; exact ⟨y, rfl⟩
        rw [LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hy]
      rw [Subsingleton.elim (eTotal a) (eTotal b)]
  | succ m =>
      cases m with
      | zero =>
          refine ⟨fun h => by omega, fun _ => ?_⟩
          haveI : Subsingleton (SingCohomology PUnit 1) := subsingleton_singCohomology_punit_succ 0
          haveI : Subsingleton (SingCohomology (ClosedBall (2 * n + 2)) 1) :=
            (hBall_hom 1).toEquiv.subsingleton
          have hsub : Subsingleton (RelSingCohomology (ClosedBall (2 * n + 2)) Ann 1) := by
            refine ⟨fun x y => ?_⟩
            have hker : x - y ∈ LinearMap.ker (relToAbsMap (ClosedBall (2 * n + 2)) Ann 1) := by
              rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
            rw [← (hPair.2 0).2.2] at hker
            rcases hker with ⟨z, hz⟩
            obtain ⟨w, rfl⟩ := hres0_bij.2 z
            have h0 : δ (ClosedBall (2 * n + 2)) Ann 0 (cohomologyMap (subtypeIncl Ann) 0 w) = 0 := by
              have hmem : cohomologyMap (subtypeIncl Ann) 0 w ∈
                  LinearMap.ker (δ (ClosedBall (2 * n + 2)) Ann 0) := by
                rw [← (hPair.2 0).2.1]; exact ⟨w, rfl⟩
              exact LinearMap.mem_ker.mp hmem
            rw [h0] at hz
            exact sub_eq_zero.mp hz.symm
          exact eTotal.toEquiv.subsingleton
      | succ r =>
          haveI : Subsingleton (SingCohomology PUnit (r + 1)) := subsingleton_singCohomology_punit_succ r
          haveI : Subsingleton (SingCohomology PUnit (r + 2)) := subsingleton_singCohomology_punit_succ (r + 1)
          haveI : Subsingleton (SingCohomology (ClosedBall (2 * n + 2)) (r + 1)) :=
            (hBall_hom (r + 1)).toEquiv.subsingleton
          haveI : Subsingleton (SingCohomology (ClosedBall (2 * n + 2)) (r + 2)) :=
            (hBall_hom (r + 2)).toEquiv.subsingleton
          have hδ_bij : Function.Bijective (δ (ClosedBall (2 * n + 2)) Ann (r + 1)) :=
            bijective_of_exact_zero
              (cohomologyMap (subtypeIncl Ann) (r + 1))
              (δ (ClosedBall (2 * n + 2)) Ann (r + 1))
              (relToAbsMap (ClosedBall (2 * n + 2)) Ann (r + 2))
              (hPair.2 (r + 1)).2.1
              (hPair.2 (r + 1)).2.2
          let eRel : RelSingCohomology (CPn (n + 1)) (cpCollar n) (r + 2) ≃ₗ[ZMod 2]
              SingCohomology (Sphere (2 * n + 1)) (r + 1) :=
            eTotal.trans ((LinearEquiv.ofBijective _ hδ_bij).symm.trans (hAnn_hom (r + 1)))
          have hSph := hSphBundle.sphere (2 * n + 1) (by omega) (r + 1)
          constructor
          · intro hEq
            have hr : r + 1 = 2 * n + 1 := by omega
            rw [eRel.finrank_eq]
            exact hSph.1 (Or.inr hr)
          · intro hNe
            haveI : Subsingleton (SingCohomology (Sphere (2 * n + 1)) (r + 1)) :=
              hSph.2 (by omega) (by omega)
            exact eRel.toEquiv.subsingleton

/-! ### Main inductive theorem for `CPn n` -/

private theorem cpn_cohomology_all (n : ℕ) :
    (∀ k : ℕ, k ≤ n → Module.finrank (ZMod 2) (SingCohomology (CPn n) (2 * k)) = 1) ∧
    (∀ k : ℕ, Subsingleton (SingCohomology (CPn n) (2 * k + 1))) ∧
    (∀ k : ℕ, 2 * n < k → Subsingleton (SingCohomology (CPn n) k)) := by
  induction n with
  | zero =>
      refine ⟨fun k hk => ?_, fun k => ?_, fun k hk => ?_⟩
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [(cohomologyEquivOfHomeomorph cp0HomeoPUnit 0).symm.finrank_eq]
        exact finrank_singCohomology_punit_zero
      · haveI := subsingleton_singCohomology_punit_succ (2 * k)
        exact (cohomologyEquivOfHomeomorph cp0HomeoPUnit (2 * k + 1)).symm.toEquiv.subsingleton
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        haveI := subsingleton_singCohomology_punit_succ m
        exact (cohomologyEquivOfHomeomorph cp0HomeoPUnit (m + 1)).symm.toEquiv.subsingleton
  | succ n ih =>
      rcases ih with ⟨ih_even, ih_odd, ih_high⟩
      rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
      have hPair := hδ (CPn (n + 1)) (cpCollar n)
      -- Helper: for `m ≤ 2 * n`, `H^m(CPn (n + 1)) ≃ H^m(cpCollar n) ≃ H^m(CPn n)`
      have hres_bij : ∀ m : ℕ, m ≤ 2 * n →
          Function.Bijective (cohomologyMap (subtypeIncl (cpCollar n)) m) := by
        intro m hm
        haveI : Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) m) :=
          (relCohomology_cpCollar n m).2 (by omega)
        haveI : Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) (m + 1)) :=
          (relCohomology_cpCollar n (m + 1)).2 (by omega)
        exact bijective_of_exact_zero
          (relToAbsMap (CPn (n + 1)) (cpCollar n) m)
          (cohomologyMap (subtypeIncl (cpCollar n)) m)
          (δ (CPn (n + 1)) (cpCollar n) m)
          (hPair.2 m).1
          (hPair.2 m).2.1
      refine ⟨fun k hk => ?_, fun k => ?_, fun k hk => ?_⟩
      · by_cases hkn : k ≤ n
        · let e := (LinearEquiv.ofBijective _ (hres_bij (2 * k) (by omega))).trans
            (cpCollarCohomologyEquiv n (2 * k))
          rw [e.finrank_eq]
          exact ih_even k hkn
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          haveI : Subsingleton (SingCohomology (cpCollar n) (2 * n + 1)) := by
            haveI := ih_high (2 * n + 1) (by omega)
            exact (cpCollarCohomologyEquiv n (2 * n + 1)).toEquiv.subsingleton
          haveI : Subsingleton (SingCohomology (cpCollar n) (2 * n + 2)) := by
            haveI := ih_high (2 * n + 2) (by omega)
            exact (cpCollarCohomologyEquiv n (2 * n + 2)).toEquiv.subsingleton
          have hrel_bij : Function.Bijective (relToAbsMap (CPn (n + 1)) (cpCollar n) (2 * n + 2)) :=
            bijective_of_exact_zero
              (δ (CPn (n + 1)) (cpCollar n) (2 * n + 1))
              (relToAbsMap (CPn (n + 1)) (cpCollar n) (2 * n + 2))
              (cohomologyMap (subtypeIncl (cpCollar n)) (2 * n + 2))
              (hPair.2 (2 * n + 1)).2.2
              (hPair.2 (2 * n + 2)).1
          have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
          rw [h2, ← (LinearEquiv.ofBijective _ hrel_bij).finrank_eq]
          exact (relCohomology_cpCollar n (2 * n + 2)).1 rfl
      · haveI : Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) (2 * k + 1)) :=
          (relCohomology_cpCollar n (2 * k + 1)).2 (by omega)
        haveI : Subsingleton (SingCohomology (cpCollar n) (2 * k + 1)) := by
          haveI := ih_odd k
          exact (cpCollarCohomologyEquiv n (2 * k + 1)).toEquiv.subsingleton
        exact subsingleton_of_exact_zero
          (relToAbsMap (CPn (n + 1)) (cpCollar n) (2 * k + 1))
          (cohomologyMap (subtypeIncl (cpCollar n)) (2 * k + 1))
          (hPair.2 (2 * k + 1)).1
      · haveI : Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) k) :=
          (relCohomology_cpCollar n k).2 (by omega)
        haveI : Subsingleton (SingCohomology (cpCollar n) k) := by
          haveI := ih_high k (by omega)
          exact (cpCollarCohomologyEquiv n k).toEquiv.subsingleton
        exact subsingleton_of_exact_zero
          (relToAbsMap (CPn (n + 1)) (cpCollar n) k)
          (cohomologyMap (subtypeIncl (cpCollar n)) k)
          (hPair.2 k).1

theorem cpn_even_finrank (n k : ℕ) (h : k ≤ n) :
    Module.finrank (ZMod 2) (SingCohomology (CPn n) (2 * k)) = 1 :=
  (cpn_cohomology_all n).1 k h

theorem cpn_odd_subsingleton (n k : ℕ) :
    Subsingleton (SingCohomology (CPn n) (2 * k + 1)) :=
  (cpn_cohomology_all n).2.1 k

theorem cpn_high_subsingleton (n k : ℕ) (h : 2 * n < k) :
    Subsingleton (SingCohomology (CPn n) k) :=
  (cpn_cohomology_all n).2.2 k h

theorem cpIncl_cohomologyMap_bijective (n k : ℕ) (h : k ≤ 2 * n) :
    Function.Bijective (cohomologyMap (cpIncl n) k) := by
  have hfac : cpIncl n = (subtypeIncl (cpCollar n)).comp (cpInclToCollar n) := by
    ext x; rfl
  rw [hfac, cohomologyMap_comp]
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hPair := hδ (CPn (n + 1)) (cpCollar n)
  haveI : Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) k) :=
    (relCohomology_cpCollar n k).2 (by omega)
  haveI : Subsingleton (RelSingCohomology (CPn (n + 1)) (cpCollar n) (k + 1)) :=
    (relCohomology_cpCollar n (k + 1)).2 (by omega)
  have hres : Function.Bijective (cohomologyMap (subtypeIncl (cpCollar n)) k) :=
    bijective_of_exact_zero
      (relToAbsMap (CPn (n + 1)) (cpCollar n) k)
      (cohomologyMap (subtypeIncl (cpCollar n)) k)
      (δ (CPn (n + 1)) (cpCollar n) k)
      (hPair.2 k).1
      (hPair.2 k).2.1
  have hcol : Function.Bijective (cohomologyMap (cpInclToCollar n) k) :=
    (cpCollarCohomologyEquiv n k).bijective
  exact hcol.comp hres

end HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
