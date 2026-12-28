import HopfInvariantOne.Specs.HopfCupSquareAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.DiskProd
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell

/-!
# Disk model of the Hopf construction: relative homeomorphism `(D^n × D^n, ∂) → (M_f, S^n)`

This module proves `HopfInvariantOne.Specs.HopfCupSquareAux.HopfDiskModelBundle`
(H. Miller, *Vector Fields on Spheres, etc.*, pp. 5–6; course notes Lecture 15,
`C(X * Y) ≅ C₊X × C₋Y`, and the characteristic map `k : (C(X*Y), X*Y) → (C(j), ΣZ)`).

For every `n ≥ 2`, every unital multiplication `μ` on `S^{n-1}` and every Hopf
construction `f : S^{2n-1} → S^n` of `μ`, we produce a continuous map
`Φ : D^n × D^n → M_f` with

* `Φ(∂(D^n × D^n)) ⊆ S^n` (the bottom cell of `M_f`);
* `Φ(int(D^n × D^n)) ⊆ M_f \ S^n`;
* a continuous `Ψ : (M_f \ S^n) → int(D^n × D^n)` inverse to `Φ` on the interior.

## Construction

`Φ` is the characteristic map `mappingConeInl f : D^{2n} → M_f` of the top cell,
precomposed with the radial homeomorphism `H : D^n × D^n ≅ D^{n+n}`
(`DiskProd.exists_diskProd_pair`), which sends `∂(D^n × D^n)` onto `S^{2n-1}` and
`int(D^n × D^n)` onto `int(D^{n+n})`.  Its inverse on the interior is
`G ∘ openCellSection f`, where `openCellSection f` is the continuous section of
`mappingConeInl f` over the open cell (`OpenCell`).

The construction only uses that `M_f` is the mapping cone of `f`; the hypothesis
`IsHopfConstruction n μ f` guarantees that `f` is the Hopf construction of `μ`, which is
what makes the axial slices of `Φ` relevant in the sequel (`UnitalSliceBundle`).
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.DiskProd
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell

/-! ### The boundary of the disk product -/

lemma mem_diskProductBoundary_iff {n : ℕ} {p : ClosedBall n × ClosedBall n} :
    p ∈ diskProductBoundary n ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1 ∨ ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [diskProductBoundary, Metric.mem_sphere, dist_zero_right]

lemma not_mem_diskProductBoundary_iff {n : ℕ} {p : ClosedBall n × ClosedBall n} :
    p ∉ diskProductBoundary n ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ ≠ 1 ∧ ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ ≠ 1 := by
  rw [mem_diskProductBoundary_iff, not_or]

private lemma closedBall_norm_le {d : ℕ} (z : ClosedBall d) :
    ‖(z : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  have h := z.2
  rw [Metric.mem_closedBall] at h
  simpa [dist_zero_right] using h

/-! ### Interior and boundary of the top cell inside the mapping cone -/

/-- A boundary point of the top disk is identified with a point of the bottom cell. -/
lemma mk_inl_mem_range_of_norm_eq_one {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) {z : ClosedBall (p + 1)}
    (hz : ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1) :
    Quot.mk (MappingConeRel f) (Sum.inl z) ∈ Set.range (mappingConeInr f) := by
  have hmem : (z : EuclideanSpace ℝ (Fin (p + 1))) ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hz]
  have hzs : sphereToClosedBall p ⟨(z : EuclideanSpace ℝ (Fin (p + 1))), hmem⟩ = z :=
    Subtype.ext rfl
  have hglue := Quot.sound (MappingConeRel.glue (f := f) ⟨_, hmem⟩)
  rw [hzs] at hglue
  exact Set.mem_range.mpr ⟨f ⟨_, hmem⟩, hglue.symm⟩

/-- An interior point of the top disk is not identified with any bottom-cell point. -/
lemma mk_inl_not_mem_range_of_mem_openDisk {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) :
    Quot.mk (MappingConeRel f) (Sum.inl z) ∉ Set.range (mappingConeInr f) :=
  fun hy => mk_inl_ne_inr f hz hy rfl

/-! ### The main statement -/

/-- **Disk model of the Hopf construction** (Miller, pp. 5–6; Haynes Miller Lecture 15). -/
theorem bundle : HopfDiskModelBundle := by
  refine ⟨fun n hn μ f hf => ?_⟩
  obtain ⟨H, G, hHnorm, hHG, hGH, hGle⟩ :=
    exists_diskProd_pair n (2 * n - 1 + 1) (by omega)
  -- interior points of the disk product map into the open cell
  have hinterior : ∀ p : ClosedBall n × ClosedBall n, p ∉ diskProductBoundary n →
      ‖(H p : EuclideanSpace ℝ (Fin (2 * n - 1 + 1)))‖ < 1 := by
    intro p hp
    rw [not_mem_diskProductBoundary_iff] at hp
    rw [hHnorm]
    exact max_lt_iff.2 ⟨lt_of_le_of_ne (closedBall_norm_le p.1) hp.1,
      lt_of_le_of_ne (closedBall_norm_le p.2) hp.2⟩
  -- boundary points of the disk product map onto the bottom cell
  have hmapsTo : Set.MapsTo ((mappingConeInl f).comp H) (diskProductBoundary n)
      (bottomCell f) := by
    intro p hp
    rw [mem_diskProductBoundary_iff] at hp
    have hnorm : ‖(H p : EuclideanSpace ℝ (Fin (2 * n - 1 + 1)))‖ = 1 := by
      rw [hHnorm]
      rcases hp with h | h
      · rw [h, max_eq_left (closedBall_norm_le p.2)]
      · rw [h, max_eq_right (closedBall_norm_le p.1)]
    exact mk_inl_mem_range_of_norm_eq_one f hnorm
  have hmapsTo_compl : Set.MapsTo ((mappingConeInl f).comp H) (diskProductBoundary n)ᶜ
      (bottomCell f)ᶜ := by
    intro p hp
    have hp' : p ∉ diskProductBoundary n := hp
    exact mk_inl_not_mem_range_of_mem_openDisk f ((mem_openDisk_iff).mpr (hinterior p hp'))
  -- the inverse lands in the interior of the disk product
  have hinv_mem : ∀ y : { y : MappingCone f // y ∉ bottomCell f },
      G (openCellSection f y) ∉ diskProductBoundary n := by
    intro y
    rw [not_mem_diskProductBoundary_iff]
    obtain ⟨h1, h2⟩ := hGle (openCellSection f y)
    have hlt := (mem_openDisk_iff).mp (openCellSection_mem f y)
    exact ⟨fun hc => (lt_of_le_of_lt h1 hlt).ne hc, fun hc => (lt_of_le_of_lt h2 hlt).ne hc⟩
  refine ⟨(mappingConeInl f).comp H, hmapsTo, hmapsTo_compl, ?_⟩
  -- the continuous inverse on the complement of the bottom cell
  refine ⟨⟨fun y => ⟨G (openCellSection f y), hinv_mem y⟩, ?_⟩, ?_, ?_⟩
  · exact Continuous.subtype_mk (G.continuous.comp (openCellSection f).continuous) _
  · intro x
    have hmem : H (x : ClosedBall n × ClosedBall n) ∈ openDisk (2 * n - 1) :=
      (mem_openDisk_iff).mpr (hinterior x x.2)
    have hy : ((mappingConeInl f).comp H) (x : ClosedBall n × ClosedBall n) ∉ bottomCell f :=
      hmapsTo_compl x.2
    have hsec : openCellSection f
        ⟨((mappingConeInl f).comp H) (x : ClosedBall n × ClosedBall n), hy⟩ =
        H (x : ClosedBall n × ClosedBall n) :=
      openCellSection_mk_inl f hmem
    apply Subtype.ext
    show G (openCellSection f _) = (x : ClosedBall n × ClosedBall n)
    rw [hsec]
    exact hGH x
  · intro y
    have hsec := mk_inl_openCellSection f y
    show Quot.mk (MappingConeRel f) (Sum.inl (H (G (openCellSection f y)))) = (y : MappingCone f)
    rw [hHG, hsec]

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel
