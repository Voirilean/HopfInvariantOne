import HopfInvariantOne.Specs.CohomologyBundles
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Basic Cohomology Tools for Computing `H*(S^n; ℤ₂)`

Functoriality of `cohomologyMap` and `relCohomologyMap`, invariance under
homotopy equivalences, the cohomology of `PUnit` and contractible spaces,
`H⁰` of path-connected spaces, and `H*(S⁰; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.Cohomology.SphereCoho

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open CategoryTheory

/-! ### Functoriality of `cohomologyMap` and `relCohomologyMap` -/

theorem cohomologyMap_id {X : Type*} [TopologicalSpace X] (n : ℕ) :
    cohomologyMap (ContinuousMap.id X) n = LinearMap.id := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro φ
    apply Subtype.ext; ext σ
    rfl
  | succ n =>
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro φ
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1

theorem cohomologyMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    cohomologyMap (g.comp f) n = (cohomologyMap f n).comp (cohomologyMap g n) := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro φ
    apply Subtype.ext; ext σ
    rfl
  | succ n =>
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro φ
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1

theorem relCohomologyMap_id {X : Type*} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relCohomologyMap (ContinuousMap.id X) (fun _ hx => hx) n =
      (LinearMap.id : RelSingCohomology X A n →ₗ[ZMod 2] RelSingCohomology X A n) := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro φ
    apply Subtype.ext; apply Subtype.ext; ext σ
    rfl
  | succ n =>
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro φ
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1

theorem relCohomologyMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ) :
    relCohomologyMap (g.comp f) (hg.comp hf) n =
      (relCohomologyMap f hf n).comp (relCohomologyMap g hg n) := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro φ
    apply Subtype.ext; apply Subtype.ext; ext σ
    rfl
  | succ n =>
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro φ
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1

/-- A homotopy equivalence `X ≃ₕ Y` induces a linear equivalence `H^n(Y; ℤ₂) ≃ₗ H^n(X; ℤ₂)`. -/
noncomputable def cohomologyEquivOfHomotopyEquiv (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (n : ℕ) :
    SingCohomology Y n ≃ₗ[ZMod 2] SingCohomology X n :=
  LinearEquiv.ofLinear (cohomologyMap f n) (cohomologyMap g n)
    (by
      rw [← cohomologyMap_comp, hHI.homotopy_invariance hgf n, cohomologyMap_id])
    (by
      rw [← cohomologyMap_comp, hHI.homotopy_invariance hfg n, cohomologyMap_id])

/-! ### Cohomology of `PUnit` and Contractible Spaces -/

/-- Canonical basepoint of `StdSimplex n` (all weight on vertex `0`). -/
noncomputable def stdSimplexPt (n : ℕ) : StdSimplex n :=
  ⟨fun i : Fin (n + 1) => if i = 0 then (1 : NNReal) else 0, by
    change ∑ i : Fin (n + 1), (if i = (0 : Fin (n + 1)) then (1 : NNReal) else 0) = 1
    simp⟩

/-- Every `n`-simplex in `PUnit` is constant. -/
lemma punit_simplex_eq_const (n : ℕ) (σ : SingSimplex PUnit.{1} n) :
    σ = ContinuousMap.const (StdSimplex n) PUnit.unit := by
  ext t

/-- `H⁰(PUnit; ℤ₂) ≃ₗ ℤ₂`. -/
noncomputable def singCohomologyPUnitZeroEquiv :
    SingCohomology PUnit.{1} 0 ≃ₗ[ZMod 2] ZMod 2 where
  toFun φ := φ.1 (ContinuousMap.const (StdSimplex 0) PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun _ => c, by
    ext σ
    change ∑ _ : Fin 2, c = 0
    rw [Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero c⟩
  left_inv φ := by
    apply Subtype.ext
    ext σ
    rw [punit_simplex_eq_const 0 σ]
  right_inv _ := rfl

theorem finrank_singCohomology_punit_zero :
    Module.finrank (ZMod 2) (SingCohomology PUnit.{1} 0) = 1 := by
  rw [singCohomologyPUnitZeroEquiv.finrank_eq, Module.finrank_self]

/-- On `PUnit`, `coboundary PUnit m φ const = (m + 2 : ZMod 2) * φ const`. -/
lemma coboundary_punit_apply (m : ℕ) (φ : SingCochain PUnit.{1} m)
    (σ : SingSimplex PUnit.{1} (m + 1)) :
    coboundary PUnit.{1} m φ σ =
      ((m + 2 : ℕ) : ZMod 2) * φ (ContinuousMap.const (StdSimplex m) PUnit.unit) := by
  change ∑ i : Fin (m + 2), φ (σ.comp (faceMap i)) = _
  have hterm : ∀ i : Fin (m + 2),
      φ (σ.comp (faceMap i)) = φ (ContinuousMap.const (StdSimplex m) PUnit.unit) := by
    intro i
    rw [punit_simplex_eq_const m (σ.comp (faceMap i))]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `H^{k+1}(PUnit; ℤ₂) = 0` for all `k : ℕ`. -/
theorem subsingleton_singCohomology_punit_succ (k : ℕ) :
    Subsingleton (SingCohomology PUnit.{1} (k + 1)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      suffices hzero : ∀ z : LinearMap.ker (coboundary PUnit.{1} (k + 1)),
          Submodule.Quotient.mk (p := LinearMap.range (coboundaryToKer PUnit.{1} k)) z = 0 by
        rw [hzero x, hzero y]
      intro z
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨0, ?_⟩
        rw [map_zero]
        apply Subtype.ext
        ext σ
        have hz := congrFun z.2 (ContinuousMap.const (StdSimplex (k + 2)) PUnit.unit)
        rw [coboundary_punit_apply] at hz
        have hodd : ((k + 1 + 2 : ℕ) : ZMod 2) = 1 := by
          have : k + 1 + 2 = 2 * (r + 1) + 1 := by omega
          rw [this]
          simp [CharTwo.two_eq_zero]
        rw [hodd, one_mul] at hz
        rw [punit_simplex_eq_const (k + 1) σ]
        exact hz.symm
      · refine ⟨fun _ => z.1 (ContinuousMap.const (StdSimplex (k + 1)) PUnit.unit), ?_⟩
        apply Subtype.ext
        ext σ
        change coboundary PUnit.{1} k _ σ = z.1 σ
        rw [coboundary_punit_apply]
        have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
          have : k + 2 = 2 * (r + 1) + 1 := by omega
          rw [this]
          simp [CharTwo.two_eq_zero]
        rw [hodd, one_mul, punit_simplex_eq_const (k + 1) σ]

/-- A space `X` with a contracting homotopy to a point `x₀` has the cohomology of a point. -/
theorem contractible_cohomology (hHI : HomotopyInvarianceBundle)
    {X : Type} [TopologicalSpace X] (x₀ : X)
    (hc : ContinuousMap.Homotopy (ContinuousMap.const X x₀) (ContinuousMap.id X)) :
    Module.finrank (ZMod 2) (SingCohomology X 0) = 1 ∧
      ∀ k : ℕ, Subsingleton (SingCohomology X (k + 1)) := by
  let f : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let g : C(PUnit.{1}, X) := ContinuousMap.const PUnit.{1} x₀
  have hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id PUnit.{1}) :=
    ContinuousMap.Homotopy.refl (ContinuousMap.id PUnit.{1})
  have hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X) := hc
  constructor
  · have e := cohomologyEquivOfHomotopyEquiv hHI f g hfg hgf 0
    rw [← e.finrank_eq, finrank_singCohomology_punit_zero]
  · intro k
    have e := cohomologyEquivOfHomotopyEquiv hHI f g hfg hgf (k + 1)
    haveI := subsingleton_singCohomology_punit_succ k
    exact e.symm.injective.subsingleton

/-! ### `H⁰(X)` for Path-Connected Spaces -/

/-- Evaluation of `faceMap 0` and `faceMap 1` on `stdSimplexPt 0`. -/
lemma faceMap_zero_pt : ((faceMap (n := 0) 0 (stdSimplexPt 0)).1 (1 : Fin 2) : ℝ) = 1 := by
  have h : (faceMap (n := 0) 0 (stdSimplexPt 0)).1 (1 : Fin 2) = 1 := by
    change (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 2)) (stdSimplexPt 0)).1 (1 : Fin 2) = 1
    simp only [SimplexCategory.toTopMap, Finset.sum_filter, stdSimplexPt]
    have hsum : ∀ (f : Fin 1 → NNReal),
        ∑ a : (forget SimplexCategory).obj (SimplexCategory.mk 0), f a = f 0 :=
      fun f => Fin.sum_univ_one f
    rw [hsum]
    simp only [↓reduceIte]
    have h0 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = (1 : Fin 2) := by decide
    split_ifs with h1
    · rfl
    · exact absurd h0 h1
  exact_mod_cast h

lemma faceMap_one_pt : ((faceMap (n := 0) 1 (stdSimplexPt 0)).1 (1 : Fin 2) : ℝ) = 0 := by
  have h : (faceMap (n := 0) 1 (stdSimplexPt 0)).1 (1 : Fin 2) = 0 := by
    change (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 2)) (stdSimplexPt 0)).1 (1 : Fin 2) = 0
    simp only [SimplexCategory.toTopMap, Finset.sum_filter, stdSimplexPt]
    have hsum : ∀ (f : Fin 1 → NNReal),
        ∑ a : (forget SimplexCategory).obj (SimplexCategory.mk 0), f a = f 0 :=
      fun f => Fin.sum_univ_one f
    rw [hsum]
    simp only [↓reduceIte]
    have h0 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) ≠ (1 : Fin 2) := by decide
    split_ifs with h1
    · exact absurd h1 h0
    · rfl
  exact_mod_cast h

/-- Convert a path `p : Path x y` into a singular 1-simplex `Δ¹ → X`. -/
noncomputable def pathToSimplex {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    SingSimplex X 1 where
  toFun t := p ⟨(t.1 (1 : Fin 2) : ℝ), NNReal.coe_nonneg _, by
    have hsum : ∑ i : Fin 2, t.1 i = 1 := t.2
    rw [Fin.sum_univ_two] at hsum
    have hle : t.1 (1 : Fin 2) ≤ 1 := by
      rw [← hsum]
      exact le_add_self
    exact_mod_cast hle⟩
  continuous_toFun := by
    refine p.continuous.comp (Continuous.subtype_mk ?_ _)
    exact NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)

/-- Every 0-simplex `σ : Δ⁰ → X` is determined by its value at `stdSimplexPt 0`. -/
lemma simplex_zero_eq_const {X : Type*} [TopologicalSpace X] (σ : SingSimplex X 0) :
    σ = ContinuousMap.const (StdSimplex 0) (σ (stdSimplexPt 0)) := by
  ext t
  have ht : t = stdSimplexPt 0 := by
    apply Subtype.ext
    funext (i : Fin 1)
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst hi
    have hsum : ∑ j : Fin 1, t.1 j = 1 := t.2
    simp only [Fin.sum_univ_one] at hsum
    change t.1 (0 : Fin 1) = (if (0 : Fin 1) = 0 then (1 : NNReal) else 0)
    simp [hsum]
  rw [ht]
  rfl

/-- A 0-cocycle is constant along any path. -/
lemma cocycle_zero_eq_of_joined {X : Type*} [TopologicalSpace X]
    (φ : LinearMap.ker (coboundary X 0)) {x y : X} (h : Joined x y) :
    φ.1 (ContinuousMap.const (StdSimplex 0) x) = φ.1 (ContinuousMap.const (StdSimplex 0) y) := by
  rcases h with ⟨p⟩
  have hcob := congrFun φ.2 (pathToSimplex p)
  change ∑ i : Fin 2, φ.1 ((pathToSimplex p).comp (faceMap i)) = 0 at hcob
  rw [Fin.sum_univ_two] at hcob
  have h0 : (pathToSimplex p).comp (faceMap 0) = ContinuousMap.const (StdSimplex 0) y := by
    rw [simplex_zero_eq_const ((pathToSimplex p).comp (faceMap 0))]
    congr 1
    exact (congrArg p (Subtype.ext faceMap_zero_pt)).trans p.target
  have h1 : (pathToSimplex p).comp (faceMap 1) = ContinuousMap.const (StdSimplex 0) x := by
    rw [simplex_zero_eq_const ((pathToSimplex p).comp (faceMap 1))]
    congr 1
    exact (congrArg p (Subtype.ext faceMap_one_pt)).trans p.source
  rw [h0, h1] at hcob
  have hadd := congrArg (· + φ.1 (ContinuousMap.const (StdSimplex 0) y)) hcob
  simpa [add_comm, add_left_comm, add_assoc, CharTwo.add_self_eq_zero] using hadd

/-- For a nonempty path-connected space `X`, `H⁰(X; ℤ₂) ≃ₗ ℤ₂`. -/
noncomputable def singCohomologyZeroEquivOfPathConnected {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    SingCohomology X 0 ≃ₗ[ZMod 2] ZMod 2 where
  toFun φ := φ.1 (ContinuousMap.const (StdSimplex 0) x₀)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun _ => c, by
    ext σ
    change ∑ _ : Fin 2, c = 0
    rw [Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero c⟩
  left_inv φ := by
    apply Subtype.ext
    ext σ
    rw [simplex_zero_eq_const σ]
    exact cocycle_zero_eq_of_joined φ (PathConnectedSpace.joined x₀ (σ (stdSimplexPt 0)))
  right_inv _ := rfl

theorem finrank_singCohomology_zero_of_pathConnected {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    Module.finrank (ZMod 2) (SingCohomology X 0) = 1 := by
  rw [(singCohomologyZeroEquivOfPathConnected x₀).finrank_eq, Module.finrank_self]

/-- For a nonempty subspace `A` of a path-connected space `X`, `i* : H⁰(X) → H⁰(A)` is injective. -/
theorem cohomologyMap_subtypeIncl_zero_injective {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (A : Set X) (a₀ : A) :
    Function.Injective (cohomologyMap (subtypeIncl A) 0) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  apply Subtype.ext
  ext σ
  rw [simplex_zero_eq_const σ]
  have ha : φ.1 (ContinuousMap.const (StdSimplex 0) a₀.1) = 0 := by
    have h := congrFun (congrArg Subtype.val hφ) (ContinuousMap.const (StdSimplex 0) a₀)
    simpa [cohomologyMap, cochainPullback, subtypeIncl] using h
  rw [← cocycle_zero_eq_of_joined φ (PathConnectedSpace.joined a₀.1 (σ (stdSimplexPt 0))), ha]
  rfl

/-- If `A` is path-connected with `a₀ : A`, then `i* : H⁰(X) → H⁰(A)` is surjective. -/
theorem cohomologyMap_subtypeIncl_zero_surjective {X : Type*} [TopologicalSpace X]
    (A : Set X) [PathConnectedSpace A] (a₀ : A) :
    Function.Surjective (cohomologyMap (subtypeIncl A) 0) := by
  intro ψ
  let c : ZMod 2 := ψ.1 (ContinuousMap.const (StdSimplex 0) a₀)
  refine ⟨⟨fun _ => c, by
    ext σ
    change ∑ _ : Fin 2, c = 0
    rw [Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero c⟩, ?_⟩
  apply Subtype.ext
  ext σ
  rw [simplex_zero_eq_const σ]
  exact cocycle_zero_eq_of_joined ψ (PathConnectedSpace.joined a₀ (σ (stdSimplexPt 0)))

/-! ### Cohomology of `S⁰` -/

/-- The positive point `(+1)` of `Sphere 0`. -/
noncomputable def s0Pos : Sphere 0 :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp⟩

/-- The negative point `(-1)` of `Sphere 0`. -/
noncomputable def s0Neg : Sphere 0 :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp⟩

lemma sphere_zero_coord_eq (x : Sphere 0) : x.1 0 = 1 ∨ x.1 0 = -1 := by
  have hx := x.2
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hx
  simpa [Fin.sum_univ_one] using hx

lemma sphere_zero_eq_pos_or_neg (x : Sphere 0) : x = s0Pos ∨ x = s0Neg := by
  rcases sphere_zero_coord_eq x with h | h
  · left; apply Subtype.ext; ext i; fin_cases i; simpa [s0Pos] using h
  · right; apply Subtype.ext; ext i; fin_cases i; simpa [s0Neg] using h

lemma s0Pos_ne_s0Neg : s0Pos ≠ s0Neg := by
  intro h
  have h0 : s0Pos.1 0 = s0Neg.1 0 := congrArg (fun x : Sphere 0 => x.1 0) h
  simp [s0Pos, s0Neg] at h0
  norm_num at h0

/-- Every `m`-simplex in `Sphere 0` is constant. -/
lemma sphere_zero_simplex_const (m : ℕ) (σ : SingSimplex (Sphere 0) m) :
    σ = ContinuousMap.const (StdSimplex m) (σ (stdSimplexPt m)) := by
  ext t i
  have hline : ∀ s : Set.Icc (0 : ℝ) 1,
      (fun j : Fin (m + 1) =>
        Real.toNNReal (1 - (s : ℝ)) * (stdSimplexPt m).1 j +
        Real.toNNReal (s : ℝ) * t.1 j) ∈
        (SimplexCategory.mk m).toTopObj := by
    intro s
    change ∑ j : Fin (m + 1),
      (Real.toNNReal (1 - (s : ℝ)) * (stdSimplexPt m).1 j +
       Real.toNNReal (s : ℝ) * t.1 j) = 1
    have hpt : ∑ j : Fin (m + 1), (stdSimplexPt m).1 j = 1 := (stdSimplexPt m).2
    have ht : ∑ j : Fin (m + 1), t.1 j = 1 := t.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpt, ht, mul_one, mul_one]
    ext
    simp [Real.coe_toNNReal, max_eq_left (sub_nonneg.mpr s.2.2), max_eq_left s.2.1]
  let seg : Set.Icc (0 : ℝ) 1 → StdSimplex m :=
    fun s => ⟨fun j : Fin (m + 1) =>
      Real.toNNReal (1 - (s : ℝ)) * (stdSimplexPt m).1 j +
      Real.toNNReal (s : ℝ) * t.1 j, hline s⟩
  have hseg_cont : Continuous seg := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have hc1 : Continuous (fun s : Set.Icc (0 : ℝ) 1 => Real.toNNReal (1 - (s : ℝ))) :=
      continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
    have hc2 : Continuous (fun s : Set.Icc (0 : ℝ) 1 => Real.toNNReal (s : ℝ)) :=
      continuous_real_toNNReal.comp continuous_subtype_val
    exact (hc1.mul continuous_const).add (hc2.mul continuous_const)
  let g : ℝ → ℝ := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then (σ (seg ⟨s, hs⟩)).1 0 else 0
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have hproj : Continuous (fun x : Sphere 0 => x.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val
    have hcomp : Continuous (fun s : Set.Icc (0 : ℝ) 1 => (σ (seg s)).1 0) :=
      hproj.comp (σ.continuous.comp hseg_cont)
    convert hcomp using 1
    ext s
    exact dif_pos s.2
  have hcoord : (σ t).1 0 = (σ (stdSimplexPt m)).1 0 := by
    by_contra hne
    have h0 : g 0 = (σ (stdSimplexPt m)).1 0 := by
      have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hseg0 : seg ⟨0, hmem⟩ = stdSimplexPt m := by
        apply Subtype.ext; funext j; ext; simp [seg]
      simp only [g, dif_pos hmem, hseg0]
    have h1 : g 1 = (σ t).1 0 := by
      have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hseg1 : seg ⟨1, hmem⟩ = t := by
        apply Subtype.ext; funext j; ext; simp [seg]
      simp only [g, dif_pos hmem, hseg1]
    have hzero : ∃ c ∈ Set.Icc (0 : ℝ) 1, g c = 0 := by
      rcases sphere_zero_coord_eq (σ (stdSimplexPt m)) with hA | hA <;>
      rcases sphere_zero_coord_eq (σ t) with hB | hB
      · exact absurd (hB.trans hA.symm) hne
      · have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
        exact hivt ⟨by rw [h1, hB]; norm_num, by rw [h0, hA]; norm_num⟩
      · have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont
        exact hivt ⟨by rw [h0, hA]; norm_num, by rw [h1, hB]; norm_num⟩
      · exact absurd (hB.trans hA.symm) hne
    rcases hzero with ⟨c, hc, hgc⟩
    simp only [g, dif_pos hc] at hgc
    rcases sphere_zero_coord_eq (σ (seg ⟨c, hc⟩)) with h | h <;> linarith
  fin_cases i
  exact hcoord

/-- `H⁰(S⁰; ℤ₂) ≃ₗ (Bool → ℤ₂)`, hence `finrank H⁰(S⁰) = 2`. -/
noncomputable def singCohomologySphereZeroZeroEquiv :
    SingCohomology (Sphere 0) 0 ≃ₗ[ZMod 2] (Bool → ZMod 2) := by
  classical
  exact
    { toFun := fun φ b => φ.1 (ContinuousMap.const (StdSimplex 0) (if b then s0Pos else s0Neg))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun σ => f (decide (σ (stdSimplexPt 0) = s0Pos)), by
        ext σ
        change ∑ i : Fin 2, f (decide ((σ.comp (faceMap i)) (stdSimplexPt 0) = s0Pos)) = 0
        have hconst := sphere_zero_simplex_const 1 σ
        have h0 : (σ.comp (faceMap 0)) (stdSimplexPt 0) = σ (stdSimplexPt 1) := by
          change σ (faceMap 0 (stdSimplexPt 0)) = _
          conv_lhs => rw [hconst]
          rfl
        have h1 : (σ.comp (faceMap 1)) (stdSimplexPt 0) = σ (stdSimplexPt 1) := by
          change σ (faceMap 1 (stdSimplexPt 0)) = _
          conv_lhs => rw [hconst]
          rfl
        rw [Fin.sum_univ_two, h0, h1]
        exact CharTwo.add_self_eq_zero _⟩
      left_inv := fun φ => by
        apply Subtype.ext
        ext σ
        rw [simplex_zero_eq_const σ]
        rcases sphere_zero_eq_pos_or_neg (σ (stdSimplexPt 0)) with h | h
        · simp [h]
        · simp [h, s0Pos_ne_s0Neg.symm]
      right_inv := fun f => by
        ext b
        cases b
        · simp [s0Pos_ne_s0Neg.symm]
        · simp }

theorem finrank_singCohomology_sphere_zero_zero :
    Module.finrank (ZMod 2) (SingCohomology (Sphere 0) 0) = 2 := by
  rw [singCohomologySphereZeroZeroEquiv.finrank_eq, Module.finrank_pi, Fintype.card_bool]

lemma coboundary_sphere_zero_apply (m : ℕ) (φ : SingCochain (Sphere 0) m)
    (σ : SingSimplex (Sphere 0) (m + 1)) :
    coboundary (Sphere 0) m φ σ =
      ((m + 2 : ℕ) : ZMod 2) *
        φ (ContinuousMap.const (StdSimplex m) (σ (stdSimplexPt (m + 1)))) := by
  change ∑ i : Fin (m + 2), φ (σ.comp (faceMap i)) = _
  have hconst := sphere_zero_simplex_const (m + 1) σ
  have hterm : ∀ i : Fin (m + 2),
      φ (σ.comp (faceMap i)) =
        φ (ContinuousMap.const (StdSimplex m) (σ (stdSimplexPt (m + 1)))) := by
    intro i
    congr 1
    ext t j
    have hpt : (σ.comp (faceMap i)) t = σ (stdSimplexPt (m + 1)) := by
      change σ (faceMap i t) = _
      conv_lhs => rw [hconst]
      rfl
    exact congrArg (fun x : Sphere 0 => x.1 j) hpt
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `H^{k+1}(S⁰; ℤ₂) = 0` for all `k : ℕ`. -/
theorem subsingleton_singCohomology_sphere_zero_succ (k : ℕ) :
    Subsingleton (SingCohomology (Sphere 0) (k + 1)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      suffices hzero : ∀ z : LinearMap.ker (coboundary (Sphere 0) (k + 1)),
          Submodule.Quotient.mk (p := LinearMap.range (coboundaryToKer (Sphere 0) k)) z = 0 by
        rw [hzero x, hzero y]
      intro z
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨0, ?_⟩
        rw [map_zero]
        apply Subtype.ext
        ext σ
        let x₀ := σ (stdSimplexPt (k + 1))
        have hz := congrFun z.2 (ContinuousMap.const (StdSimplex (k + 2)) x₀)
        rw [coboundary_sphere_zero_apply] at hz
        have hodd : ((k + 1 + 2 : ℕ) : ZMod 2) = 1 := by
          have : k + 1 + 2 = 2 * (r + 1) + 1 := by omega
          rw [this]
          simp [CharTwo.two_eq_zero]
        rw [hodd, one_mul] at hz
        rw [sphere_zero_simplex_const (k + 1) σ]
        exact hz.symm
      · refine ⟨fun σ => z.1 (ContinuousMap.const (StdSimplex (k + 1)) (σ (stdSimplexPt k))), ?_⟩
        apply Subtype.ext
        ext σ
        change coboundary (Sphere 0) k _ σ = z.1 σ
        rw [coboundary_sphere_zero_apply]
        have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
          have : k + 2 = 2 * (r + 1) + 1 := by omega
          rw [this]
          simp [CharTwo.two_eq_zero]
        rw [hodd, one_mul]
        rw [sphere_zero_simplex_const (k + 1) σ]
        rfl

end HopfInvariantOne.Impl.Cohomology.SphereCoho
