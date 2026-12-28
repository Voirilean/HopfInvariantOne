import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Topology
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Hemispheres
import Mathlib.Topology.Separation.Hausdorff

/-!
# Topology of the pair `(ℝP^{n+1}, ℝP^n)` and the one-cell mapping cone

We prove that the finite real projective spaces are compact Hausdorff, and construct the
homeomorphism of pairs between the mapping cone of the antipodal quotient
`rpQuot n : S^n → ℝP^n` and `(ℝP^{n+1}, ℝP^n)`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic

noncomputable section

open scoped Classical

/-! ### Compactness and Hausdorffness of `RPFin n` -/

lemma quot_mk_eq_iff (n : ℕ) (x y : EucSphere n) :
    (Quotient.mk (rpFinSetoid n) x : RPFin n) = Quotient.mk (rpFinSetoid n) y ↔
      y.1 = x.1 ∨ y.1 = -x.1 := by
  rw [Quotient.eq]
  rfl

lemma eucSphere_norm_eq_one (n : ℕ) (x : EucSphere n) : ‖x.1‖ = 1 := by
  simpa [Metric.mem_sphere, dist_eq_norm] using x.2

lemma eucSphere_ne_neg (n : ℕ) (x : EucSphere n) : x ≠ negSphere n x := by
  intro h
  have hv : x.1 = -(x.1) := congrArg Subtype.val h
  have h0 : x.1 = 0 := by
    ext i
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) hv
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hc ⊢
    linarith
  have hnorm := eucSphere_norm_eq_one n x
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

lemma negSphere_injective (n : ℕ) : Function.Injective (negSphere n) := by
  intro x y h
  apply Subtype.ext
  have hv : -x.1 = -y.1 := congrArg Subtype.val h
  exact neg_injective hv

lemma continuous_negSphere (n : ℕ) : Continuous (negSphere n) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_neg.comp continuous_subtype_val

lemma compactSpace_rpFin (n : ℕ) : CompactSpace (RPFin n) := by
  haveI : CompactSpace (EucSphere n) :=
    HopfInvariantOne.Impl.Cohomology.TwoCell.compactSpace_sphere n
  exact Quotient.compactSpace

instance instCompactSpaceRPFin (n : ℕ) : CompactSpace (RPFin n) := compactSpace_rpFin n

/-- In a Hausdorff space, four pairwise distinct points can be separated by pairwise
disjoint open neighborhoods. -/
lemma exists_disjoint_open_of_four {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ U V W Z : Set X, IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ IsOpen Z ∧
      a ∈ U ∧ b ∈ V ∧ c ∈ W ∧ d ∈ Z ∧
      Disjoint U V ∧ Disjoint U W ∧ Disjoint U Z ∧
      Disjoint V W ∧ Disjoint V Z ∧ Disjoint W Z := by
  let s : Set X := {a, b, c, d}
  have hs : s.Finite :=
    Set.Finite.ofFinset ({a, b, c, d} : Finset X) (by intro x; simp [s])
  obtain ⟨U, hU, hdisj⟩ := Set.Finite.t2_separation hs
  refine ⟨U a, U b, U c, U d, (hU a).2, (hU b).2, (hU c).2, (hU d).2,
    (hU a).1, (hU b).1, (hU c).1, (hU d).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdisj (by simp [s]) (by simp [s]) hab
  · exact hdisj (by simp [s]) (by simp [s]) hac
  · exact hdisj (by simp [s]) (by simp [s]) had
  · exact hdisj (by simp [s]) (by simp [s]) hbc
  · exact hdisj (by simp [s]) (by simp [s]) hbd
  · exact hdisj (by simp [s]) (by simp [s]) hcd

/-- The finite real projective space `ℝP^n` is Hausdorff. -/
lemma t2Space_rpFin (n : ℕ) : T2Space (RPFin n) := by
  refine ⟨fun a b hne => ?_⟩
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      have hxyn : ¬ (y.1 = x.1 ∨ y.1 = -x.1) := by
        intro h
        exact hne ((quot_mk_eq_iff n x y).2 h)
      have hxy : x ≠ y := by
        intro h; exact hxyn (Or.inl (congrArg Subtype.val h.symm))
      have hxn_y : negSphere n x ≠ y := by
        intro h; exact hxyn (Or.inr (by rw [← h]; rfl))
      have hx_ny : x ≠ negSphere n y := by
        intro h; exact hxyn (Or.inr (by rw [h]; simp [negSphere]))
      have hnxy : negSphere n x ≠ negSphere n y := by
        intro h
        exact hxy (negSphere_injective n h)
      obtain ⟨A, B, C, D, hAo, hBo, hCo, hDo, hxA, hxB, hyC, hyD, hAB, hAC, hAD,
        hBC, hBD, hCD⟩ :=
        exists_disjoint_open_of_four (a := x) (b := negSphere n x) (c := y) (d := negSphere n y)
          (eucSphere_ne_neg n x) hxy hx_ny hxn_y hnxy (eucSphere_ne_neg n y)
      -- collar neighborhoods of `x` and `y` that are symmetric under antipodal
      let O : Set (EucSphere n) := A ∩ negSphere n ⁻¹' B
      let P : Set (EucSphere n) := C ∩ negSphere n ⁻¹' D
      let W1s : Set (EucSphere n) := O ∪ negSphere n ⁻¹' O
      let W2s : Set (EucSphere n) := P ∪ negSphere n ⁻¹' P
      have hnO : IsOpen O := hAo.inter (hBo.preimage (continuous_negSphere n))
      have hnP : IsOpen P := hCo.inter (hDo.preimage (continuous_negSphere n))
      have hW1open : IsOpen W1s := hnO.union (hnO.preimage (continuous_negSphere n))
      have hW2open : IsOpen W2s := hnP.union (hnP.preimage (continuous_negSphere n))
      have hxW1 : x ∈ W1s := Or.inl ⟨hxA, hxB⟩
      have hyW2 : y ∈ W2s := Or.inl ⟨hyC, hyD⟩
      have hnegneg : ∀ z : EucSphere n, negSphere n (negSphere n z) = z := by
        intro z; apply Subtype.ext; simp [negSphere]
      have hsubO : O ⊆ A := fun _ h => h.1
      have hsubO' : negSphere n ⁻¹' O ⊆ B := by
        intro z hz
        have hz2 : negSphere n z ∈ negSphere n ⁻¹' B := hz.2
        change negSphere n (negSphere n z) ∈ B at hz2
        rwa [hnegneg z] at hz2
      have hsubP : P ⊆ C := fun _ h => h.1
      have hsubP' : negSphere n ⁻¹' P ⊆ D := by
        intro z hz
        have hz2 : negSphere n z ∈ negSphere n ⁻¹' D := hz.2
        change negSphere n (negSphere n z) ∈ D at hz2
        rwa [hnegneg z] at hz2
      have hW1W2 : Disjoint W1s W2s := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rcases hz1 with hz1 | hz1
        · rcases hz2 with hz2 | hz2
          · exact Set.disjoint_left.mp hAC (hsubO hz1) (hsubP hz2)
          · exact Set.disjoint_left.mp hAD (hsubO hz1) (hsubP' hz2)
        · rcases hz2 with hz2 | hz2
          · exact Set.disjoint_left.mp hBC (hsubO' hz1) (hsubP hz2)
          · exact Set.disjoint_left.mp hBD (hsubO' hz1) (hsubP' hz2)
      have hsat1 : ∀ z : EucSphere n, z ∈ W1s ↔ negSphere n z ∈ W1s := by
        intro z
        simp only [W1s, Set.mem_union, Set.mem_preimage]
        constructor
        · rintro (h | h)
          · exact Or.inr (by rw [hnegneg z]; exact h)
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (by rwa [hnegneg z] at h)
      have hsat2 : ∀ z : EucSphere n, z ∈ W2s ↔ negSphere n z ∈ W2s := by
        intro z
        simp only [W2s, Set.mem_union, Set.mem_preimage]
        constructor
        · rintro (h | h)
          · exact Or.inr (by rw [hnegneg z]; exact h)
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (by rwa [hnegneg z] at h)
      let V1 : Set (RPFin n) := Quotient.mk (rpFinSetoid n) '' W1s
      let V2 : Set (RPFin n) := Quotient.mk (rpFinSetoid n) '' W2s
      have hpre1 : (Quotient.mk (rpFinSetoid n)) ⁻¹' V1 = W1s := by
        ext z
        constructor
        · intro hz
          rcases hz with ⟨w, hw, hzw⟩
          have hrel := (quot_mk_eq_iff n w z).1 hzw
          rcases hrel with h | h
          · have : z = w := Subtype.ext h
            rw [this]; exact hw
          · have hzw' : z = negSphere n w := Subtype.ext h
            rw [hzw']; exact (hsat1 w).1 hw
        · intro hz
          exact ⟨z, hz, rfl⟩
      have hpre2 : (Quotient.mk (rpFinSetoid n)) ⁻¹' V2 = W2s := by
        ext z
        constructor
        · intro hz
          rcases hz with ⟨w, hw, hzw⟩
          have hrel := (quot_mk_eq_iff n w z).1 hzw
          rcases hrel with h | h
          · have : z = w := Subtype.ext h
            rw [this]; exact hw
          · have hzw' : z = negSphere n w := Subtype.ext h
            rw [hzw']; exact (hsat2 w).1 hw
        · intro hz
          exact ⟨z, hz, rfl⟩
      have hqmap : Topology.IsQuotientMap (Quotient.mk (rpFinSetoid n)) :=
        isQuotientMap_quotient_mk'
      have hV1open : IsOpen V1 := by
        rw [← hqmap.isOpen_preimage, hpre1]; exact hW1open
      have hV2open : IsOpen V2 := by
        rw [← hqmap.isOpen_preimage, hpre2]; exact hW2open
      have hmem1 : (Quotient.mk (rpFinSetoid n) x : RPFin n) ∈ V1 :=
        ⟨x, hxW1, rfl⟩
      have hmem2 : (Quotient.mk (rpFinSetoid n) y : RPFin n) ∈ V2 :=
        ⟨y, hyW2, rfl⟩
      have hdisjV : Disjoint V1 V2 := by
        rw [Set.disjoint_left]
        intro q hq1 hq2
        rcases hq1 with ⟨w1, hw1, hq1eq⟩
        rcases hq2 with ⟨w2, hw2, hq2eq⟩
        have hq : (Quotient.mk (rpFinSetoid n) w1 : RPFin n) =
            Quotient.mk (rpFinSetoid n) w2 := hq1eq.trans hq2eq.symm
        have hrel := (quot_mk_eq_iff n w1 w2).1 hq
        rcases hrel with h | h
        · have hw2' : w1 = w2 := Subtype.ext h.symm
          subst hw2'; exact Set.disjoint_left.mp hW1W2 hw1 hw2
        · have hw2' : w2 = negSphere n w1 := Subtype.ext h
          subst hw2'
          have h' : negSphere n w1 ∈ W1s := (hsat1 w1).1 hw1
          exact Set.disjoint_left.mp hW1W2 h' hw2
      exact ⟨V1, V2, hV1open, hV2open, hmem1, hmem2, hdisjV⟩

instance instT2SpaceRPFin (n : ℕ) : T2Space (RPFin n) := t2Space_rpFin n

namespace MappingConePair

open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-! ### The homeomorphism `MappingCone (rpQuot n) ≃ₜ ℝP^{n+1}` -/

lemma snoc_dropLast (n : ℕ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    snocVec n (dropLastVec n w) (w (Fin.last (n + 1))) = w := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocVec]
  · intro j
    simp [snocVec, dropLastVec]

lemma dropLast_snocVec (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) :
    dropLastVec n (snocVec n v c) = v := by
  ext j
  simp [dropLastVec]

lemma dropLast_negSphere (n : ℕ) (w : EucSphere (n + 1)) :
    dropLastVec n (negSphere (n + 1) w).1 = -dropLastVec n w.1 := by
  ext j
  simp [dropLastVec, negSphere]

lemma last_negSphere (n : ℕ) (w : EucSphere (n + 1)) :
    (negSphere (n + 1) w).1 (Fin.last (n + 1)) = - w.1 (Fin.last (n + 1)) := by
  simp [negSphere]

lemma norm_sq_dropLast_le_one (n : ℕ) (w : EucSphere (n + 1)) :
    ‖dropLastVec n w.1‖ ≤ 1 := by
  have h := norm_sq_dropLastVec n w
  have ht : 0 ≤ (w.1 (Fin.last (n + 1))) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (dropLastVec n w.1)]

noncomputable def snocToSphere (n : ℕ) (x : ClosedBall (n + 1)) : EucSphere (n + 1) :=
  ⟨snocVec n x.1 (Real.sqrt (1 - ‖x.1‖ ^ 2)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hx : ‖x.1‖ ≤ 1 := by
      have h := x.2
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
      exact h
    have hsq : 0 ≤ 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
    have hsq2 : ‖snocVec n x.1 (Real.sqrt (1 - ‖x.1‖ ^ 2))‖ ^ 2 = 1 := by
      rw [norm_sq_snocVec, Real.sq_sqrt hsq]
      ring
    nlinarith [norm_nonneg (snocVec n x.1 (Real.sqrt (1 - ‖x.1‖ ^ 2)))]⟩

lemma snocToSphere_val (n : ℕ) (x : ClosedBall (n + 1)) :
    (snocToSphere n x).1 = snocVec n x.1 (Real.sqrt (1 - ‖x.1‖ ^ 2)) := rfl

lemma continuous_snocToSphere (n : ℕ) : Continuous (snocToSphere n) := by
  refine Continuous.subtype_mk ?_ _
  have hsub : Continuous (fun x : ClosedBall (n + 1) => x.1) := continuous_subtype_val
  have hnorm : Continuous (fun x : ClosedBall (n + 1) => ‖x.1‖) :=
    continuous_norm.comp hsub
  have hsqrt : Continuous (fun x : ClosedBall (n + 1) => Real.sqrt (1 - ‖x.1‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hnorm.pow 2))
  exact (continuous_snocVec n).comp (hsub.prod_mk hsqrt)

lemma equatorVec_eq_snocVec (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorVec n v = snocVec n v 0 := rfl

lemma snocToSphere_sb (n : ℕ) (x : EucSphere n) :
    snocToSphere n (sphereToClosedBall n x) = equatorSphereIncl n x := by
  apply Subtype.ext
  have hx : ‖x.1‖ = 1 := eucSphere_norm_eq_one n x
  rw [snocToSphere_val]
  change snocVec n x.1 (Real.sqrt (1 - ‖x.1‖ ^ 2)) = equatorVec n x.1
  rw [hx, equatorVec_eq_snocVec]
  norm_num

noncomputable def forwardAux (n : ℕ) :
    ClosedBall (n + 1) ⊕ RPFin n → RPFin (n + 1) :=
  Sum.elim (fun x => Quotient.mk (rpFinSetoid (n + 1)) (snocToSphere n x))
    (fun y => rpEquatorFun n y)

lemma continuous_forwardAux (n : ℕ) : Continuous (forwardAux n) := by
  refine Continuous.sum_elim ?_ ?_
  · exact continuous_quotient_mk'.comp (continuous_snocToSphere n)
  · exact continuous_rpEquatorFun n

lemma forwardAux_rel (n : ℕ) {a b : ClosedBall (n + 1) ⊕ RPFin n}
    (h : MappingConeRel (rpQuot n) a b) : forwardAux n a = forwardAux n b := by
  cases h with
  | glue x =>
    show Quotient.mk (rpFinSetoid (n + 1))
        (snocToSphere n (sphereToClosedBall n x)) =
      rpEquatorFun n (rpQuot n x)
    rw [snocToSphere_sb]
    exact (rpEquatorFun_mk n x).symm

noncomputable def forwardMap (n : ℕ) :
    C(MappingCone (rpQuot n), RPFin (n + 1)) where
  toFun := Quot.lift (forwardAux n) (fun _ _ h => forwardAux_rel n h)
  continuous_toFun := continuous_quot_lift (fun _ _ h => forwardAux_rel n h)
    (continuous_forwardAux n)

lemma forwardMap_mk (n : ℕ) (a : ClosedBall (n + 1) ⊕ RPFin n) :
    forwardMap n (Quot.mk (MappingConeRel (rpQuot n)) a) = forwardAux n a := rfl

@[simp] lemma forwardMap_inl (n : ℕ) (x : ClosedBall (n + 1)) :
    forwardMap n (mappingConeInl (rpQuot n) x) =
      Quotient.mk (rpFinSetoid (n + 1)) (snocToSphere n x) := rfl

@[simp] lemma forwardMap_inr (n : ℕ) (y : RPFin n) :
    forwardMap n (mappingConeInr (rpQuot n) y) = rpEquatorFun n y := rfl

noncomputable def closedBallOfSphere (n : ℕ) (w : EucSphere (n + 1)) : ClosedBall (n + 1) :=
  ⟨dropLastVec n w.1, by
    have hle := norm_sq_dropLast_le_one n w
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact hle⟩

noncomputable def negClosedBall (n : ℕ) (x : ClosedBall (n + 1)) : ClosedBall (n + 1) :=
  ⟨-x.1, by
    have hx : ‖x.1‖ ≤ 1 := by
      have h := x.2
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
      exact h
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_neg]
    exact hx⟩

lemma closedBallOfSphere_val (n : ℕ) (w : EucSphere (n + 1)) :
    (closedBallOfSphere n w).1 = dropLastVec n w.1 := rfl

lemma negClosedBall_val (n : ℕ) (x : ClosedBall (n + 1)) :
    (negClosedBall n x).1 = -x.1 := rfl

lemma negClosedBall_negClosedBall (n : ℕ) (x : ClosedBall (n + 1)) :
    negClosedBall n (negClosedBall n x) = x := by
  apply Subtype.ext
  simp [negClosedBall]

lemma closedBallOfSphere_neg (n : ℕ) (w : EucSphere (n + 1)) :
    closedBallOfSphere n (negSphere (n + 1) w) =
      negClosedBall n (closedBallOfSphere n w) := by
  apply Subtype.ext
  simp [closedBallOfSphere, negClosedBall, dropLast_negSphere]

lemma last_snocToSphere (n : ℕ) (x : ClosedBall (n + 1)) :
    (snocToSphere n x).1 (Fin.last (n + 1)) = Real.sqrt (1 - ‖x.1‖ ^ 2) := by
  simp [snocToSphere_val]

lemma last_snocToSphere_nonneg (n : ℕ) (x : ClosedBall (n + 1)) :
    0 ≤ (snocToSphere n x).1 (Fin.last (n + 1)) := by
  rw [last_snocToSphere]
  exact Real.sqrt_nonneg _

lemma dropLast_snocToSphere (n : ℕ) (x : ClosedBall (n + 1)) :
    closedBallOfSphere n (snocToSphere n x) = x := by
  apply Subtype.ext
  exact dropLast_snocVec n x.1 _

lemma boundary_eq_of_last_zero (n : ℕ) (w : EucSphere (n + 1))
    (ht : w.1 (Fin.last (n + 1)) = 0) :
    mappingConeInl (rpQuot n) (closedBallOfSphere n w) =
      mappingConeInl (rpQuot n) (negClosedBall n (closedBallOfSphere n w)) := by
  have hv : ‖dropLastVec n w.1‖ = 1 := by
    have h := norm_sq_dropLastVec n w
    rw [ht, zero_pow two_ne_zero, add_zero] at h
    nlinarith [norm_nonneg (dropLastVec n w.1)]
  let s : EucSphere n := ⟨dropLastVec n w.1, by
    simpa [Metric.mem_sphere, dist_eq_norm] using hv⟩
  have hd : closedBallOfSphere n w = sphereToClosedBall n s := by
    apply Subtype.ext; rfl
  have hnd : negClosedBall n (closedBallOfSphere n w) = sphereToClosedBall n (negSphere n s) := by
    apply Subtype.ext; rfl
  rw [hnd, hd]
  have h1 := inl_boundary_eq_inr (rpQuot n) s
  have h2 := inl_boundary_eq_inr (rpQuot n) (negSphere n s)
  change Quot.mk (MappingConeRel (rpQuot n)) (Sum.inl (sphereToClosedBall n s)) =
    Quot.mk (MappingConeRel (rpQuot n)) (Sum.inl (sphereToClosedBall n (negSphere n s)))
  rw [h1, h2, rpQuot_neg]

noncomputable def invAux (n : ℕ) (w : EucSphere (n + 1)) : MappingCone (rpQuot n) :=
  if 0 ≤ w.1 (Fin.last (n + 1)) then
    mappingConeInl (rpQuot n) (closedBallOfSphere n w)
  else
    mappingConeInl (rpQuot n) (negClosedBall n (closedBallOfSphere n w))

lemma invAux_neg (n : ℕ) (w : EucSphere (n + 1)) :
    invAux n (negSphere (n + 1) w) = invAux n w := by
  unfold invAux
  rw [last_negSphere, closedBallOfSphere_neg]
  by_cases ht0 : w.1 (Fin.last (n + 1)) = 0
  · have h1 : 0 ≤ w.1 (Fin.last (n + 1)) := le_of_eq ht0.symm
    have h2 : 0 ≤ - w.1 (Fin.last (n + 1)) := le_of_eq (by linarith)
    rw [if_pos h2, if_pos h1]
    exact (boundary_eq_of_last_zero n w ht0).symm
  · by_cases ht : 0 ≤ w.1 (Fin.last (n + 1))
    · have hpos : 0 < w.1 (Fin.last (n + 1)) := lt_of_le_of_ne ht (Ne.symm ht0)
      have hneg : ¬ 0 ≤ - w.1 (Fin.last (n + 1)) := by linarith
      rw [if_neg hneg, if_pos ht, negClosedBall_negClosedBall]
    · have hlt : w.1 (Fin.last (n + 1)) < 0 := lt_of_not_ge ht
      have hpos : 0 ≤ - w.1 (Fin.last (n + 1)) := by linarith
      rw [if_pos hpos, if_neg ht]

noncomputable def invFun (n : ℕ) : RPFin (n + 1) → MappingCone (rpQuot n) :=
  Quotient.lift (invAux n) (by
    intro x y h
    rcases h with h | h
    · have hxy : y = x := Subtype.ext h
      rw [hxy]
    · have hxy : y = negSphere (n + 1) x := Subtype.ext h
      rw [hxy, invAux_neg])

@[simp] lemma invFun_mk (n : ℕ) (w : EucSphere (n + 1)) :
    invFun n (Quotient.mk (rpFinSetoid (n + 1)) w) = invAux n w := rfl

lemma forwardMap_invAux (n : ℕ) (w : EucSphere (n + 1)) :
    forwardMap n (invAux n w) = Quotient.mk (rpFinSetoid (n + 1)) w := by
  unfold invAux
  by_cases ht : 0 ≤ w.1 (Fin.last (n + 1))
  · rw [if_pos ht, forwardMap_inl]
    have hnorm := norm_sq_dropLastVec n w
    have hsq : 1 - ‖(closedBallOfSphere n w).1‖ ^ 2 =
        (w.1 (Fin.last (n + 1))) ^ 2 := by
      rw [closedBallOfSphere_val]; linarith
    have hsqrt : Real.sqrt (1 - ‖(closedBallOfSphere n w).1‖ ^ 2) =
        w.1 (Fin.last (n + 1)) := by
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
    have hspin : snocToSphere n (closedBallOfSphere n w) = w := by
      apply Subtype.ext
      rw [snocToSphere_val, hsqrt]
      exact snoc_dropLast n w.1
    change Quotient.mk (rpFinSetoid (n + 1))
      (snocToSphere n (closedBallOfSphere n w)) = _
    rw [hspin]
  · have htlt : w.1 (Fin.last (n + 1)) < 0 := lt_of_not_ge ht
    rw [if_neg ht, forwardMap_inl]
    have hsq : 1 - ‖(negClosedBall n (closedBallOfSphere n w)).1‖ ^ 2 =
        (w.1 (Fin.last (n + 1))) ^ 2 := by
      rw [negClosedBall_val, closedBallOfSphere_val, norm_neg]
      have hnorm := norm_sq_dropLastVec n w
      linarith
    have hsqrt : Real.sqrt (1 - ‖(negClosedBall n (closedBallOfSphere n w)).1‖ ^ 2) =
        - w.1 (Fin.last (n + 1)) := by
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_lt htlt)]
    have hnegvec : snocVec n (-dropLastVec n w.1) (- w.1 (Fin.last (n + 1))) =
        -(snocVec n (dropLastVec n w.1) (w.1 (Fin.last (n + 1)))) := by
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp [snocVec]
    have hspin : snocToSphere n (negClosedBall n (closedBallOfSphere n w)) =
        negSphere (n + 1) w := by
      apply Subtype.ext
      rw [snocToSphere_val, hsqrt, negClosedBall_val, closedBallOfSphere_val]
      change snocVec n (-dropLastVec n w.1) (- w.1 (Fin.last (n + 1))) =
        -(w.1)
      rw [hnegvec, snoc_dropLast]
    change Quotient.mk (rpFinSetoid (n + 1))
      (snocToSphere n (negClosedBall n (closedBallOfSphere n w))) = _
    rw [hspin]
    exact ((quot_mk_eq_iff (n + 1) w (negSphere (n + 1) w)).2 (Or.inr rfl)).symm

lemma invFun_forward_mk (n : ℕ) (a : ClosedBall (n + 1) ⊕ RPFin n) :
    invFun n (forwardMap n (Quot.mk (MappingConeRel (rpQuot n)) a)) =
      Quot.mk (MappingConeRel (rpQuot n)) a := by
  rw [forwardMap_mk]
  cases a with
  | inl x =>
      change invAux n (snocToSphere n x) =
        Quot.mk (MappingConeRel (rpQuot n)) (Sum.inl x)
      unfold invAux
      rw [if_pos (last_snocToSphere_nonneg n x), dropLast_snocToSphere]
      rfl
  | inr y =>
      induction y using Quotient.inductionOn with
      | h v =>
          have h1 : rpEquatorFun n (Quotient.mk (rpFinSetoid n) v) =
              Quotient.mk (rpFinSetoid (n + 1)) (equatorSphereIncl n v) :=
            rpEquatorFun_mk n v
          change invFun n (rpEquatorFun n (Quotient.mk (rpFinSetoid n) v)) =
            Quot.mk (MappingConeRel (rpQuot n)) (Sum.inr (Quotient.mk (rpFinSetoid n) v))
          rw [h1, invFun_mk]
          unfold invAux
          have hlast : (equatorSphereIncl n v).1 (Fin.last (n + 1)) = 0 := by
            simp [equatorSphereIncl, equatorVec]
          rw [if_pos (le_of_eq hlast.symm)]
          have hd : closedBallOfSphere n (equatorSphereIncl n v) =
              sphereToClosedBall n v := by
            apply Subtype.ext
            change dropLastVec n (equatorSphereIncl n v).1 = v.1
            have hvec : (equatorSphereIncl n v).1 = snocVec n v.1 0 := by
              change equatorVec n v.1 = snocVec n v.1 0
              rfl
            rw [hvec, dropLast_snocVec]
          rw [hd]
          exact inl_boundary_eq_inr (rpQuot n) v

lemma invFun_forward (n : ℕ) (z : MappingCone (rpQuot n)) :
    invFun n (forwardMap n z) = z := by
  induction z using Quot.inductionOn with
  | h a => exact invFun_forward_mk n a

lemma forwardMap_inv (n : ℕ) (w : RPFin (n + 1)) :
    forwardMap n (invFun n w) = w := by
  induction w using Quotient.inductionOn with
  | h v => exact forwardMap_invAux n v

lemma forwardMap_bijective (n : ℕ) : Function.Bijective (forwardMap n) := by
  constructor
  · intro z1 z2 h
    calc z1 = invFun n (forwardMap n z1) := (invFun_forward n z1).symm
      _ = invFun n (forwardMap n z2) := by rw [h]
      _ = z2 := invFun_forward n z2
  · intro w
    exact ⟨invFun n w, forwardMap_inv n w⟩

instance instCompactSpaceMappingConeRPQuot (n : ℕ) :
    CompactSpace (MappingCone (rpQuot n)) := by
  haveI : CompactSpace (ClosedBall (n + 1)) := compactSpace_closedBall n
  haveI : CompactSpace (RPFin n) := instCompactSpaceRPFin n
  change CompactSpace (Quot (MappingConeRel (rpQuot n)))
  exact Quot.compactSpace

noncomputable def homeoMappingConeRP (n : ℕ) :
    MappingCone (rpQuot n) ≃ₜ RPFin (n + 1) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (forwardMap n) (forwardMap_bijective n))
    (forwardMap n).continuous

@[simp] lemma homeoMappingConeRP_apply (n : ℕ) (z : MappingCone (rpQuot n)) :
    homeoMappingConeRP n z = forwardMap n z := rfl

lemma homeoMappingConeRP_mapsTo_Yset (n : ℕ) :
    Set.MapsTo (homeoMappingConeRP n).toContinuousMap (Yset (rpQuot n)) (rpEquator n) := by
  intro z hz
  rcases hz with ⟨y, rfl⟩
  change homeoMappingConeRP n (mappingConeInr (rpQuot n) y) ∈ rpEquator n
  rw [homeoMappingConeRP_apply, forwardMap_inr]
  exact ⟨y, rfl⟩

lemma homeoMappingConeRP_mapsTo_Yset_symm (n : ℕ) :
    Set.MapsTo (homeoMappingConeRP n).symm.toContinuousMap (rpEquator n)
      (Yset (rpQuot n)) := by
  intro y hy
  rcases hy with ⟨y0, rfl⟩
  change (homeoMappingConeRP n).symm (rpEquatorFun n y0) ∈ Yset (rpQuot n)
  have h1 : homeoMappingConeRP n (mappingConeInr (rpQuot n) y0) =
      rpEquatorFun n y0 := by
    rw [homeoMappingConeRP_apply, forwardMap_inr]
  rw [← h1, Homeomorph.symm_apply_apply]
  exact ⟨y0, rfl⟩

end MappingConePair

end

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel
