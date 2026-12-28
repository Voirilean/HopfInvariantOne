import HopfInvariantOne.Specs.RPInfFinrankAux

/-!
# Basic topology of finite real projective spaces

We prove `RpBasicTopology` for the quotient model `RPFin n = S^n / (x ~ -x)`:

* `RPFin 0` is a point (`zero_homeo`).
* The equatorial embedding `RPFin n → RPFin (n+1)` induced by `v ↦ (v, 0)` is a closed
  embedding, and consequently its range `rpEquator n` with the subspace topology is
  homeomorphic to `RPFin n` (`equator_homeo`).
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux

noncomputable section

@[simp] lemma rpQuot_apply (n : ℕ) (x : EucSphere n) :
    rpQuot n x = Quotient.mk (rpFinSetoid n) x := rfl

@[simp] lemma rpEquatorEmbedding_apply (n : ℕ) (x : RPFin n) :
    rpEquatorEmbedding n x = rpEquatorFun n x := rfl

lemma rpEquatorFun_mk (n : ℕ) (x : EucSphere n) :
    rpEquatorFun n (Quotient.mk (rpFinSetoid n) x) =
      Quotient.mk (rpFinSetoid (n + 1)) (equatorSphereIncl n x) := by
  simp [rpEquatorFun]

/-! ### The zero-dimensional case -/

lemma eucSphere_zero_coord_sq (x : EucSphere 0) : (x.1 0 : ℝ) ^ 2 = 1 := by
  have hx : ‖x.1‖ = 1 := by
    have h := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have h := euclideanSpace_norm_sq' (d := 1) x.1
  rw [hx] at h
  rw [Fin.sum_univ_one] at h
  norm_num at h
  exact h.symm

lemma rpFin_zero_rel (x y : EucSphere 0) : rpFinSetoid 0 x y := by
  have hx : (x.1 0 : ℝ) = 1 ∨ (x.1 0 : ℝ) = -1 := sq_eq_one_iff.mp (eucSphere_zero_coord_sq x)
  have hy : (y.1 0 : ℝ) = 1 ∨ (y.1 0 : ℝ) = -1 := sq_eq_one_iff.mp (eucSphere_zero_coord_sq y)
  change (y.1 : EuclideanSpace ℝ (Fin 1)) = x.1 ∨
    (y.1 : EuclideanSpace ℝ (Fin 1)) = -(x.1)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    ext i
    rw [Fin.eq_zero i]
    simp [hx, hy]
  · right
    ext i
    rw [Fin.eq_zero i]
    simp [hx, hy]
  · right
    ext i
    rw [Fin.eq_zero i]
    simp [hx, hy]
  · left
    ext i
    rw [Fin.eq_zero i]
    simp [hx, hy]

lemma subsingleton_rpFin_zero : Subsingleton (RPFin 0) :=
  ⟨fun a b => Quotient.inductionOn a fun x => Quotient.inductionOn b fun y =>
    Quotient.sound (rpFin_zero_rel x y)⟩

def eucSphereZeroPoint : EucSphere 0 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single]
    norm_num⟩

lemma nonempty_rpFin_zero : Nonempty (RPFin 0) :=
  ⟨Quotient.mk (rpFinSetoid 0) eucSphereZeroPoint⟩

lemma rpFin_zero_homeo : Nonempty (RPFin 0 ≃ₜ PUnit.{1}) := by
  haveI hsub : Subsingleton (RPFin 0) := subsingleton_rpFin_zero
  obtain ⟨a⟩ := nonempty_rpFin_zero
  letI huniq : Unique (RPFin 0) := uniqueOfSubsingleton a
  exact ⟨Homeomorph.homeomorphOfUnique (X := RPFin 0) (Y := PUnit.{1})⟩

/-! ### The equatorial embedding -/

/-- Negation on the Euclidean sphere, `x ↦ -x`. -/
def negSphere (n : ℕ) (x : EucSphere n) : EucSphere n :=
  ⟨-x.1, by
    have h := x.2
    rw [Metric.mem_sphere, dist_zero_right] at h ⊢
    rw [norm_neg]
    exact h⟩

lemma rpQuot_neg (n : ℕ) (x : EucSphere n) :
    rpQuot n (negSphere n x) = rpQuot n x := by
  apply Quotient.sound
  change (x.1 : EuclideanSpace ℝ (Fin (n + 1))) = (negSphere n x).1 ∨
    (x.1 : EuclideanSpace ℝ (Fin (n + 1))) = -(negSphere n x).1
  right
  simp [negSphere]

lemma equatorVec_injective (n : ℕ) : Function.Injective (equatorVec n) := by
  intro v w h
  ext j
  have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z j.castSucc) h
  simpa using hj

lemma rpEquatorFun_injective (n : ℕ) : Function.Injective (rpEquatorFun n) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      rw [rpEquatorFun_mk, rpEquatorFun_mk] at hab
      have hrel := Quotient.exact hab
      change equatorVec n (y.1 : EuclideanSpace ℝ (Fin (n + 1))) =
          equatorVec n (x.1 : EuclideanSpace ℝ (Fin (n + 1))) ∨
        equatorVec n (y.1 : EuclideanSpace ℝ (Fin (n + 1))) =
          -equatorVec n (x.1 : EuclideanSpace ℝ (Fin (n + 1))) at hrel
      apply Quotient.sound
      change (y.1 : EuclideanSpace ℝ (Fin (n + 1))) = x.1 ∨
        (y.1 : EuclideanSpace ℝ (Fin (n + 1))) = -(x.1)
      rcases hrel with h | h
      · exact Or.inl (equatorVec_injective n h)
      · exact Or.inr (equatorVec_injective n (by rw [equatorVec_neg]; exact h))

lemma isClosedMap_rpEquatorFun (n : ℕ) : IsClosedMap (rpEquatorFun n) := by
  intro C hC
  have hq : Topology.IsQuotientMap (rpQuot (n + 1)) := by
    simpa [rpQuot] using (isQuotientMap_quotient_mk' (s := rpFinSetoid (n + 1)))
  rw [← hq.isClosed_preimage]
  have hpre : (rpQuot (n + 1)) ⁻¹' (rpEquatorFun n '' C) =
      equatorSphereIncl n '' (rpQuot n ⁻¹' C) := by
    ext y
    constructor
    · intro hy
      rcases hy with ⟨c, hcC, hcy⟩
      induction c using Quotient.inductionOn with
      | h x =>
        have hEq : Quotient.mk (rpFinSetoid (n + 1)) (equatorSphereIncl n x) =
            Quotient.mk (rpFinSetoid (n + 1)) y := by
          rw [rpEquatorFun_mk] at hcy
          rw [rpQuot_apply] at hcy
          exact hcy
        have hrel := Quotient.exact hEq
        change (y.1 : EuclideanSpace ℝ (Fin (n + 2))) =
            (equatorSphereIncl n x).1 ∨
          (y.1 : EuclideanSpace ℝ (Fin (n + 2))) = -(equatorSphereIncl n x).1 at hrel
        rcases hrel with h | h
        · refine ⟨x, ?_, ?_⟩
          · exact hcC
          · exact Subtype.ext h.symm
        · refine ⟨negSphere n x, ?_, ?_⟩
          · show rpQuot n (negSphere n x) ∈ C
            rw [rpQuot_neg]
            exact hcC
          · apply Subtype.ext
            rw [h]
            simp [negSphere, equatorSphereIncl, equatorVec_neg]
    · intro hy
      rcases hy with ⟨x, hxS, rfl⟩
      refine ⟨rpQuot n x, ?_, ?_⟩
      · exact hxS
      · simp [rpEquatorFun_mk]
  rw [hpre]
  exact ((hC.preimage (rpQuot n).continuous).isCompact.image
    (equatorSphereIncl n).continuous).isClosed

lemma rpEquatorEmbedding_isClosedEmbedding (n : ℕ) :
    Topology.IsClosedEmbedding (rpEquatorEmbedding n) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (rpEquatorEmbedding n).continuous (rpEquatorFun_injective n)
    (isClosedMap_rpEquatorFun n)

lemma rpEquator_homeo (n : ℕ) :
    Nonempty ({x : RPFin (n + 1) // x ∈ rpEquator n} ≃ₜ RPFin n) := by
  have hEmb : Topology.IsEmbedding (rpEquatorFun n) :=
    (rpEquatorEmbedding_isClosedEmbedding n).isEmbedding
  let e : RPFin n ≃ₜ Set.range (rpEquatorFun n) :=
    Homeomorph.ofIsEmbedding (rpEquatorFun n) hEmb
  refine ⟨?_⟩
  simpa [rpEquator, rpEquatorEmbedding] using e.symm

/-- Basic topological facts about the finite real projective spaces. -/
theorem basic_topology : RpBasicTopology where
  zero_homeo := rpFin_zero_homeo
  equator_homeo := fun n => rpEquator_homeo n

end

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic
