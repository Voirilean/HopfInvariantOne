import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph
import Mathlib.Topology.Homotopy.Basic
import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles

/-!
# Vanishing of `H^n(D^{2n}, S^{2n-1}; ℤ₂)` and `H^{n+1}(D^{2n}, S^{2n-1}; ℤ₂)` (`M3H2B`)

From the Eilenberg–Steenrod homotopy invariance, pair long exact sequence, and
sphere cohomology bundles (`hHI`, `hLES`, `hSPH`), this module proves
`DiskSphereRelVanishing n` for all `n ≥ 2`:

1. `H^{k+1}(PUnit; ℤ₂) = 0` for all `k : ℕ` by direct computation of the
   coboundary on the unique singular simplex of `PUnit`.
2. `ClosedBall d` is contractible via straight-line homotopy to `0`, so `hHI`
   implies `H^{k+1}(ClosedBall d; ℤ₂) = 0`.
3. `sphereToClosedBall (2 * n - 1)` induces a homeomorphism
   `Sphere (2 * n - 1) ≃ₜ ↑(diskBoundary n)`, transporting `hSPH` to
   `H^m(diskBoundary n; ℤ₂) = 0` for `m ∈ {n - 1, n}`.
4. The pair long exact sequence `hLES` gives
   `H^m(∂D^{2n}) →δ H^{m+1}(D^{2n}, ∂D^{2n}) → H^{m+1}(D^{2n})`,
   so both `H^n(D^{2n}, ∂D^{2n})` and `H^{n+1}(D^{2n}, ∂D^{2n})` vanish.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskRel

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.BottomClassAux

/-! ### Functoriality of `cohomologyMap` -/

private lemma cohomologyMap_id (X : Type) [TopologicalSpace X] (k : ℕ) :
    cohomologyMap (ContinuousMap.id X) k = LinearMap.id := by
  cases k with
  | zero =>
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext σ
    rfl
  | succ k =>
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ φ =>
      rfl

private lemma cohomologyMap_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) :
    cohomologyMap (g.comp f) k = (cohomologyMap f k).comp (cohomologyMap g k) := by
  cases k with
  | zero =>
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext σ
    rfl
  | succ k =>
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ φ =>
      rfl

/-! ### Vanishing of `H^{k+1}(PUnit; ℤ₂)` -/

private lemma punit_simplex_eq (k : ℕ) (σ : SingSimplex PUnit.{1} k) :
    σ = ContinuousMap.const (StdSimplex k) PUnit.unit := by
  ext t

private lemma coboundary_punit_apply (k : ℕ) (φ : SingCochain PUnit.{1} k)
    (σ : SingSimplex PUnit.{1} (k + 1)) :
    coboundary PUnit.{1} k φ σ = ((k + 2 : ℕ) : ZMod 2) * φ (ContinuousMap.const (StdSimplex k) PUnit.unit) := by
  change ∑ i : Fin (k + 2), φ (σ.comp (faceMap i)) = _
  have hterm : ∀ i : Fin (k + 2),
      φ (σ.comp (faceMap i)) = φ (ContinuousMap.const (StdSimplex k) PUnit.unit) := by
    intro i
    rw [punit_simplex_eq k (σ.comp (faceMap i))]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma zmod2_natCast_odd (m : ℕ) : (((2 * m + 1 : ℕ) : ZMod 2)) = 1 := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

private lemma singCohomology_punit_succ_subsingleton (k : ℕ) :
    Subsingleton (SingCohomology PUnit.{1} (k + 1)) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ x : SingCohomology PUnit.{1} (k + 1), x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ φ =>
      change Submodule.Quotient.mk φ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- `k + 1 = 2m` is even, so `k + 2 = 2m + 1` is odd; coboundary of constant `φ(σ)` hits `φ`.
        let c : ZMod 2 := φ.1 (ContinuousMap.const (StdSimplex (k + 1)) PUnit.unit)
        refine ⟨fun _ => c, ?_⟩
        apply Subtype.ext
        ext σ
        have hcb := coboundary_punit_apply k (fun _ => c) σ
        change coboundary PUnit.{1} k (fun _ => c) σ = φ.1 σ
        rw [hcb]
        have hodd : k + 2 = 2 * m + 1 := by omega
        have hcast : ((k + 2 : ℕ) : ZMod 2) = 1 := by rw [hodd]; exact zmod2_natCast_odd m
        rw [hcast, one_mul, punit_simplex_eq (k + 1) σ]
      · -- `k + 1 = 2m + 1` is odd, so `k + 3 = 2(m+1) + 1` is odd; cocycle condition forces `φ = 0`.
        refine ⟨0, ?_⟩
        apply Subtype.ext
        ext σ
        have hcoc := congrFun φ.2 (ContinuousMap.const (StdSimplex (k + 2)) PUnit.unit)
        rw [coboundary_punit_apply (k + 1) φ.1] at hcoc
        have hodd : k + 1 + 2 = 2 * (m + 1) + 1 := by omega
        have hcast : ((k + 1 + 2 : ℕ) : ZMod 2) = 1 := by
          rw [hodd]; exact zmod2_natCast_odd (m + 1)
        rw [hcast, one_mul] at hcoc
        rw [map_zero]
        change (0 : ZMod 2) = φ.1 σ
        rw [punit_simplex_eq (k + 1) σ, hcoc]
        rfl
  rw [hzero a, hzero b]

/-! ### Contractibility of `ClosedBall d` and vanishing of `H^{k+1}(ClosedBall d; ℤ₂)` -/

private noncomputable def closedBallContraction (d : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (ClosedBall d))
      ((ContinuousMap.const PUnit.{1}
          (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ClosedBall d)).comp
        (ContinuousMap.const (ClosedBall d) PUnit.unit)) where
  toFun p :=
    ⟨(1 - (p.1 : ℝ)) • p.2.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have h0 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have h1 : 1 - (p.1 : ℝ) ≤ 1 := by linarith [p.1.2.1]
      have hx : ‖p.2.1‖ ≤ 1 := by
        have h := p.2.2
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact h
      rw [abs_of_nonneg h0]
      nlinarith [norm_nonneg p.2.1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

private lemma singCohomology_closedBall_succ_subsingleton
    (hHI : HomotopyInvarianceBundle) (d k : ℕ) :
    Subsingleton (SingCohomology (ClosedBall d) (k + 1)) := by
  let p : C(ClosedBall d, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  let q : C(PUnit.{1}, ClosedBall d) :=
    ContinuousMap.const _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hmap : cohomologyMap (ContinuousMap.id (ClosedBall d)) (k + 1) =
      cohomologyMap (q.comp p) (k + 1) :=
    hHI.homotopy_invariance (closedBallContraction d) (k + 1)
  rw [cohomologyMap_id, cohomologyMap_comp] at hmap
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) :=
    singCohomology_punit_succ_subsingleton k
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ x : SingCohomology (ClosedBall d) (k + 1), x = 0 := by
    intro x
    have hx := LinearMap.congr_fun hmap x
    simp only [LinearMap.id_apply, LinearMap.comp_apply] at hx
    have hq0 : cohomologyMap q (k + 1) x = 0 := Subsingleton.elim _ _
    rw [hq0, map_zero] at hx
    exact hx
  rw [hzero a, hzero b]

/-! ### Homeomorphism `Sphere (2 * n - 1) ≃ₜ ↑(diskBoundary n)` -/

private instance instCompactSpaceSphere (m : ℕ) : CompactSpace (Sphere m) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

private noncomputable def sphereBoundaryHomeo (n : ℕ) :
    Sphere (2 * n - 1) ≃ₜ ↑(diskBoundary n) := by
  let f : Sphere (2 * n - 1) → ↑(diskBoundary n) :=
    fun x => ⟨sphereToClosedBall (2 * n - 1) x, Set.mem_range_self x⟩
  have hf_cont : Continuous f := (sphereToClosedBall (2 * n - 1)).continuous.subtype_mk _
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : sphereToClosedBall (2 * n - 1) x = sphereToClosedBall (2 * n - 1) y :=
      congrArg Subtype.val hxy
    exact Subtype.ext (congrArg (Subtype.val : ClosedBall (coneDiskDim n) → _) h1)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_cont

private lemma subsingleton_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) (hX : Subsingleton (SingCohomology X k)) :
    Subsingleton (SingCohomology Y k) := by
  haveI := hX
  have hcomp : (cohomologyMap (e.symm : C(Y, X)) k).comp (cohomologyMap (e : C(X, Y)) k) =
      LinearMap.id := by
    rw [← cohomologyMap_comp]
    have hid : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [hid, cohomologyMap_id]
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ y : SingCohomology Y k, y = 0 := by
    intro y
    have hy := LinearMap.congr_fun hcomp y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hy
    have hx : cohomologyMap (e : C(X, Y)) k y = 0 := Subsingleton.elim _ _
    rw [hx, map_zero] at hy
    exact hy.symm
  rw [hzero a, hzero b]

/-! ### Main Theorem (`M3H2B`) -/

private lemma rel_vanishing_step
    (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle)
    (hSPH : SphereCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm0 : m ≠ 0) (hmtop : m ≠ 2 * n - 1) :
    Subsingleton (RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) (m + 1)) := by
  obtain ⟨δ, hδ⟩ := hLES.long_exact_sequence_pair
  have hpair := (hδ (ClosedBall (coneDiskDim n)) (diskBoundary n)).2 m
  have hexact :
      LinearMap.range (δ (ClosedBall (coneDiskDim n)) (diskBoundary n) m) =
        LinearMap.ker (relToAbsMap (ClosedBall (coneDiskDim n)) (diskBoundary n) (m + 1)) :=
    hpair.2.2
  haveI hDisk : Subsingleton (SingCohomology (ClosedBall (coneDiskDim n)) (m + 1)) :=
    singCohomology_closedBall_succ_subsingleton hHI (coneDiskDim n) m
  have hSph : Subsingleton (SingCohomology (Sphere (2 * n - 1)) m) :=
    (hSPH.sphere (2 * n - 1) (by omega) m).2 hm0 hmtop
  haveI hBdry : Subsingleton (SingCohomology (↑(diskBoundary n)) m) :=
    subsingleton_of_homeo (sphereBoundaryHomeo n) m hSph
  refine ⟨fun a b => ?_⟩
  have hzero :
      ∀ z : RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) (m + 1), z = 0 := by
    intro z
    have hker : z ∈ LinearMap.ker
        (relToAbsMap (ClosedBall (coneDiskDim n)) (diskBoundary n) (m + 1)) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hexact] at hker
    rcases hker with ⟨w, rfl⟩
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw, map_zero]
  rw [hzero a, hzero b]

/-- For every `n ≥ 2`, the relative mod 2 singular cohomology groups
`H^n(D^{2n}, S^{2n-1}; ℤ₂)` and `H^{n+1}(D^{2n}, S^{2n-1}; ℤ₂)` vanish. -/
theorem vanishing
    (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle)
    (hSPH : SphereCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n) :
    DiskSphereRelVanishing n := by
  constructor
  · have hsub := rel_vanishing_step hHI hLES hSPH n hn (n - 1) (by omega) (by omega)
    have hEq : n - 1 + 1 = n := by omega
    exact hEq ▸ hsub
  · exact rel_vanishing_step hHI hLES hSPH n hn n (by omega) (by omega)

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskRel
