import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SimplexSphere

/-!
# Relative Cohomology of `(StdSimplex d, bdrySimplex d)` and Collar Invariance

Proves:
1. `RelSingCohomology (StdSimplex d) (bdrySimplex d) q` is `Subsingleton` for `q ≠ d` and
   has `finrank = 1` for `q = d`.
2. Collar invariance: `RelSingCohomology (StdSimplex d) (simplexCollar d c) q ≃ₗ
   RelSingCohomology (StdSimplex d) (bdrySimplex d) q` for `(d + 1) * c < 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision (barycenter stdVertex)
open scoped Classical

private abbrev hiB : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

private noncomputable def bdrySimplexOneHomeo : bdrySimplex 1 ≃ₜ DiscreteIdx Bool × PUnit.{1} where
  toFun t := (⟨decide (t.1.1 (0 : Fin 2) = 0)⟩, PUnit.unit)
  invFun p :=
    if p.1.val then
      ⟨stdVertex 1 1, ⟨(0 : Fin 2), by simp [stdVertex]⟩⟩
    else
      ⟨stdVertex 1 0, ⟨(1 : Fin 2), by simp [stdVertex]⟩⟩
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have htot : ∑ k : Fin 2, t.1.1 k = 1 := t.1.2
    rw [Fin.sum_univ_two] at htot
    obtain ⟨j, hj⟩ := t.2
    fin_cases j
    · have h0 : t.1.1 (0 : Fin 2) = 0 := hj
      simp only [h0, decide_true, ↓reduceIte]
      fin_cases i
      · simp [stdVertex, h0]
      · rw [h0, zero_add] at htot; simp [stdVertex, htot]
    · have h1 : t.1.1 (1 : Fin 2) = 0 := hj
      have h0 : t.1.1 (0 : Fin 2) = 1 := by rw [h1, add_zero] at htot; exact htot
      have hne : t.1.1 (0 : Fin 2) ≠ 0 := by rw [h0]; exact one_ne_zero
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      fin_cases i
      · simp [stdVertex, h0]
      · simp [stdVertex, h1]
  right_inv p := by
    rcases p with ⟨⟨b⟩, ⟨⟩⟩
    cases b <;> simp [stdVertex]
  continuous_toFun := by
    refine Continuous.prod_mk ?_ continuous_const
    rw [continuous_discrete_rng]
    intro b
    have heq : (fun t : bdrySimplex 1 => (⟨decide (t.1.1 (0 : Fin 2) = 0)⟩ : DiscreteIdx Bool)) ⁻¹' {b} =
        if b.val then {t : bdrySimplex 1 | t.1.1 (0 : Fin 2) < 1}
        else {t : bdrySimplex 1 | 0 < t.1.1 (0 : Fin 2)} := by
      ext t
      have htot : ∑ k : Fin 2, t.1.1 k = 1 := t.1.2
      rw [Fin.sum_univ_two] at htot
      have h01 : t.1.1 (0 : Fin 2) = 0 ∨ t.1.1 (0 : Fin 2) = 1 := by
        obtain ⟨j, hj⟩ := t.2
        fin_cases j
        · exact Or.inl hj
        · rw [show t.1.1 (1 : Fin 2) = 0 from hj, add_zero] at htot; exact Or.inr htot
      rcases b with ⟨b⟩
      cases b <;> rcases h01 with h | h <;> simp [h]
    rw [heq]
    have hcont : Continuous (fun t : bdrySimplex 1 => t.1.1 (0 : Fin 2)) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_subtype_val.comp continuous_subtype_val)
    split_ifs
    · exact isOpen_lt hcont continuous_const
    · exact isOpen_lt continuous_const hcont
  continuous_invFun := continuous_of_discreteTopology

lemma relCohomology_empty_equiv (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective (relToAbsMap X (∅ : Set X) q) := by
  have hempty : ∀ n, Subsingleton (SingCohomology (∅ : Set X) n) := fun n => by
    cases n with
    | zero =>
      constructor; intro a b; apply Subtype.ext; ext σ
      exact absurd (σ (barycenter 0)).2 (Set.not_mem_empty _)
    | succ n =>
      constructor; intro a b
      induction a using Submodule.Quotient.induction_on with
      | _ c =>
        induction b using Submodule.Quotient.induction_on with
        | _ d =>
          congr 1; apply Subtype.ext; ext σ
          exact absurd (σ (barycenter (n + 1))).2 (Set.not_mem_empty _)
  cases q with
  | zero =>
    refine ⟨relToAbsMap_zero_injective X ∅, fun y => ?_⟩
    have hmem : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl (∅ : Set X)) 0) := by
      rw [LinearMap.mem_ker]; exact @Subsingleton.elim _ (hempty 0) _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hmem; exact hmem
  | succ n =>
    constructor
    · intro x₁ x₂ hx
      have hsub : x₁ - x₂ ∈ LinearMap.ker (relToAbsMap X ∅ (n + 1)) := by
        rw [LinearMap.mem_ker, map_sub, hx, sub_self]
      rw [← range_connectingMap_eq_ker_relToAbsMap] at hsub
      obtain ⟨u, hu⟩ := hsub
      have hu0 : u = 0 := @Subsingleton.elim _ (hempty n) u 0
      rw [hu0, map_zero] at hu; exact sub_eq_zero.mp hu.symm
    · intro y
      have hmem : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl (∅ : Set X)) (n + 1)) := by
        rw [LinearMap.mem_ker]; exact @Subsingleton.elim _ (hempty (n + 1)) _ _
      rw [← range_relToAbsMap_eq_ker_pullback] at hmem; exact hmem

/-- `RelSingCohomology (StdSimplex d) (bdrySimplex d) q` is `Subsingleton` for `q ≠ d` and
has `finrank = 1` for `q = d`. -/
theorem relCohomology_simplex (d q : ℕ) :
    (q = d → Module.finrank (ZMod 2) (RelSingCohomology (StdSimplex d) (bdrySimplex d) q) = 1) ∧
    (q ≠ d → Subsingleton (RelSingCohomology (StdSimplex d) (bdrySimplex d) q)) := by
  have hS0 : Module.finrank (ZMod 2) (SingCohomology (StdSimplex d) 0) = 1 :=
    finrank_cohomology_zero_of_contractible hiB (StdSimplex d)
  have hSpos : ∀ k, 1 ≤ k → Subsingleton (SingCohomology (StdSimplex d) k) :=
    fun k hk => subsingleton_cohomology_of_contractible hiB (StdSimplex d) k hk
  cases d with
  | zero =>
    have hb0 : bdrySimplex 0 = ∅ := by
      ext t; simp only [bdrySimplex, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i
      have htot : ∑ k : Fin 1, t.1 k = 1 := t.2
      rw [Fin.sum_univ_one] at htot
      have hi : i = (0 : Fin 1) := Fin.eq_zero i
      rw [hi, htot]; exact one_ne_zero
    rw [hb0]
    let e := LinearEquiv.ofBijective (relToAbsMap (StdSimplex 0) ∅ q)
      (relCohomology_empty_equiv (StdSimplex 0) q)
    constructor
    · rintro rfl; rw [LinearEquiv.finrank_eq e]; exact hS0
    · intro hne; exact subsingleton_of_linearEquiv e (hSpos q (Nat.pos_of_ne_zero hne))
  | succ n =>
    have hb_ne : Nonempty (bdrySimplex (n + 1)) :=
      ⟨⟨stdVertex (n + 1) 1, ⟨(0 : Fin (n + 2)), by simp [stdVertex]⟩⟩⟩
    have hi0_inj : Function.Injective (cohomologyMap (subtypeIncl (bdrySimplex (n + 1))) 0) := by
      have hne : cohomologyMap (subtypeIncl (bdrySimplex (n + 1))) 0 (cohomologyOne (StdSimplex (n + 1))) ≠ 0 := by
        rw [cohomologyMap_zero_cohomologyOne]; exact cohomologyOne_ne_zero (bdrySimplex (n + 1))
      intro x y hxy
      by_contra hne_xy
      have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne_xy
      have hspan := (finrank_eq_one_iff_of_nonzero (x - y) hdiff).mp hS0
      have hmem : cohomologyOne (StdSimplex (n + 1)) ∈ Submodule.span (ZMod 2) {x - y} := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply hne; rw [← hc, map_smul, map_sub, hxy, sub_self, smul_zero]
    have hconn_bij : ∀ k, 1 ≤ k →
        Function.Bijective (connectingMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) k) := by
      intro k hk
      constructor
      · intro a b hab
        have hmem : a - b ∈ LinearMap.ker (connectingMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) k) := by
          rw [LinearMap.mem_ker, map_sub, hab, sub_self]
        rw [← range_pullback_eq_ker_connectingMap] at hmem
        obtain ⟨w, hw⟩ := hmem
        have hw0 : w = 0 := @Subsingleton.elim _ (hSpos k hk) w 0
        rw [hw0, map_zero] at hw; exact sub_eq_zero.mp hw.symm
      · intro y
        have hmem : y ∈ LinearMap.ker (relToAbsMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) (k + 1)) := by
          rw [LinearMap.mem_ker]; exact @Subsingleton.elim _ (hSpos (k + 1) (by omega)) _ _
        rw [← range_connectingMap_eq_ker_relToAbsMap] at hmem; exact hmem
    cases q with
    | zero =>
      refine ⟨fun h => absurd h (Nat.succ_ne_zero n).symm, fun _ => ⟨fun a b => ?_⟩⟩
      apply relToAbsMap_zero_injective; apply hi0_inj
      have ha : relToAbsMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) 0 a ∈
          LinearMap.ker (cohomologyMap (subtypeIncl (bdrySimplex (n + 1))) 0) := by
        rw [← range_relToAbsMap_eq_ker_pullback]; exact ⟨a, rfl⟩
      have hb : relToAbsMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) 0 b ∈
          LinearMap.ker (cohomologyMap (subtypeIncl (bdrySimplex (n + 1))) 0) := by
        rw [← range_relToAbsMap_eq_ker_pullback]; exact ⟨b, rfl⟩
      rw [LinearMap.mem_ker] at ha hb; rw [ha, hb]
    | succ k =>
      cases k with
      | zero =>
        have hsurj : Function.Surjective (connectingMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) 0) := by
          intro y
          have hmem : y ∈ LinearMap.ker (relToAbsMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) 1) := by
            rw [LinearMap.mem_ker]; exact @Subsingleton.elim _ (hSpos 1 le_rfl) _ _
          rw [← range_connectingMap_eq_ker_relToAbsMap] at hmem; exact hmem
        cases n with
        | zero =>
          have hb_equiv : SingCohomology (bdrySimplex 1) 0 ≃ₗ[ZMod 2] (Bool → ZMod 2) := by
            have hprod : (Set.univ ×ˢ (∅ : Set PUnit.{1}) : Set (DiscreteIdx Bool × PUnit.{1})) = ∅ := by
              ext x; simp
            let e0 := (LinearEquiv.ofBijective _
              (bijective_cohomologyMap_of_homeomorph hiB bdrySimplexOneHomeo 0)).symm
            let e1 := (LinearEquiv.ofBijective
              (relToAbsMap (DiscreteIdx Bool × PUnit.{1}) ∅ 0)
              (relCohomology_empty_equiv _ 0)).symm
            let e2 := relCohomologySigmaEquiv (I := Bool) (Y := PUnit.{1}) ∅ 0
            rw [hprod] at e2
            let e3 := LinearEquiv.piCongrRight (fun _ : Bool =>
              (LinearEquiv.ofBijective (relToAbsMap PUnit.{1} ∅ 0)
                (relCohomology_empty_equiv _ 0)).trans punitH0Equiv)
            exact (e0.trans e1).trans (e2.trans e3)
          have hb_fin : Module.finrank (ZMod 2) (SingCohomology (bdrySimplex 1) 0) = 2 := by
            rw [LinearEquiv.finrank_eq hb_equiv, Module.finrank_pi_fintype (R := ZMod 2)]
            simp [Module.finrank_self]
          haveI : FiniteDimensional (ZMod 2) (SingCohomology (bdrySimplex 1) 0) :=
            hb_equiv.symm.finiteDimensional
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hker_eq := range_pullback_eq_ker_connectingMap (StdSimplex 1) (bdrySimplex 1) 0
          have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker (connectingMap (StdSimplex 1) (bdrySimplex 1) 0)) = 1 := by
            rw [← hker_eq, LinearMap.finrank_range_of_inj hi0_inj, hS0]
          have hfin_ran : Module.finrank (ZMod 2) (LinearMap.range (connectingMap (StdSimplex 1) (bdrySimplex 1) 0)) =
              Module.finrank (ZMod 2) (RelSingCohomology (StdSimplex 1) (bdrySimplex 1) 1) := by
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
          have hdim := LinearMap.finrank_range_add_finrank_ker (connectingMap (StdSimplex 1) (bdrySimplex 1) 0)
          rw [hfin_ker, hfin_ran, hb_fin] at hdim
          change Module.finrank (ZMod 2) (RelSingCohomology (StdSimplex 1) (bdrySimplex 1) 1) = 1
          omega
        | succ m =>
          have hb_fin : Module.finrank (ZMod 2) (SingCohomology (bdrySimplex (m + 2)) 0) = 1 := by
            rw [homeomorph_finrank_eq hiB (bdrySimplexHomeoSphere (m + 1)) 0]
            exact (sphere_cohomology (m + 1) (by omega) 0).1 (Or.inl rfl)
          refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun a b => ?_⟩⟩
          obtain ⟨u, rfl⟩ := hsurj a; obtain ⟨v, rfl⟩ := hsurj b
          have hbij : Function.Bijective (cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0) :=
            bijective_of_finrank_one_of_ne_zero _ hS0 hb_fin (fun h0 => by
              have h1 := LinearMap.congr_fun h0 (cohomologyOne (StdSimplex (m + 2)))
              rw [LinearMap.zero_apply, cohomologyMap_zero_cohomologyOne] at h1
              exact cohomologyOne_ne_zero _ h1)
          obtain ⟨wu, rfl⟩ := hbij.2 u; obtain ⟨wv, rfl⟩ := hbij.2 v
          have hu0 : connectingMap (StdSimplex (m + 2)) (bdrySimplex (m + 2)) 0
              (cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0 wu) = 0 := by
            have hmem : cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0 wu ∈
                LinearMap.range (cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0) := ⟨wu, rfl⟩
            rw [range_pullback_eq_ker_connectingMap] at hmem; exact hmem
          have hv0 : connectingMap (StdSimplex (m + 2)) (bdrySimplex (m + 2)) 0
              (cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0 wv) = 0 := by
            have hmem : cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0 wv ∈
                LinearMap.range (cohomologyMap (subtypeIncl (bdrySimplex (m + 2))) 0) := ⟨wv, rfl⟩
            rw [range_pullback_eq_ker_connectingMap] at hmem; exact hmem
          rw [hu0, hv0]
      | succ k =>
        let e := LinearEquiv.ofBijective
          (connectingMap (StdSimplex (n + 1)) (bdrySimplex (n + 1)) (k + 1))
          (hconn_bij (k + 1) (by omega))
        cases n with
        | zero =>
          refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
          have hsub : Subsingleton (SingCohomology (bdrySimplex 1) (k + 1)) := by
            refine homeomorph_subsingleton hiB bdrySimplexOneHomeo (k + 1) ?_
            have hprod : (Set.univ ×ˢ (∅ : Set PUnit.{1}) : Set (DiscreteIdx Bool × PUnit.{1})) = ∅ := by
              ext x; simp
            let e1 := LinearEquiv.ofBijective
              (relToAbsMap (DiscreteIdx Bool × PUnit.{1}) ∅ (k + 1))
              (relCohomology_empty_equiv _ (k + 1))
            let e2 := relCohomologySigmaEquiv (I := Bool) (Y := PUnit.{1}) ∅ (k + 1)
            rw [hprod] at e2
            have hpi : Subsingleton (Bool → RelSingCohomology PUnit.{1} ∅ (k + 1)) := by
              have hpt : Subsingleton (RelSingCohomology PUnit.{1} ∅ (k + 1)) :=
                subsingleton_of_linearEquiv
                  (LinearEquiv.ofBijective (relToAbsMap PUnit.{1} ∅ (k + 1)) (relCohomology_empty_equiv _ (k + 1)))
                  (punit_H_subsingleton (k + 1) (by omega))
              infer_instance
            exact subsingleton_of_linearEquiv e1.symm (subsingleton_of_linearEquiv e2 hpi)
          exact subsingleton_of_linearEquiv e.symm hsub
        | succ m =>
          constructor
          · intro hq
            have hkm : k + 1 = m + 1 := by omega
            rw [← LinearEquiv.finrank_eq e, homeomorph_finrank_eq hiB (bdrySimplexHomeoSphere (m + 1)) (k + 1)]
            exact (sphere_cohomology (m + 1) (by omega) (k + 1)).1 (Or.inr hkm)
          · intro hq
            have hkm : k + 1 ≠ m + 1 := by omega
            exact subsingleton_of_linearEquiv e.symm
              (homeomorph_subsingleton hiB (bdrySimplexHomeoSphere (m + 1)) (k + 1)
                ((sphere_cohomology (m + 1) (by omega) (k + 1)).2 (by omega) hkm))

/-- `bdrySimplex d ⊆ simplexCollar d c` is a deformation retract, so it induces an isomorphism
on relative cohomology `H*(StdSimplex d, simplexCollar d c) → H*(StdSimplex d, bdrySimplex d)`. -/
theorem relCohomology_collar_bijective (d : ℕ) (c : NNReal)
    (hc : ((d + 1 : ℕ) : NNReal) * c < 1) (q : ℕ) :
    Function.Bijective
      (relCohomologyMap (A := bdrySimplex d) (B := simplexCollar d c) (ContinuousMap.id (StdSimplex d))
        (fun t ht => by
          change minCoord t ≤ c
          rw [(minCoord_eq_zero_iff t).mpr ht]
          exact zero_le c) q) := by
  have hsub : bdrySimplex d ⊆ simplexCollar d c := fun t ht => by
    rw [simplexCollar, Set.mem_setOf_eq, (minCoord_eq_zero_iff t).mpr ht]
    exact zero_le c
  refine relCohomologyMap_bijective_of_subspace_equiv hsub (fun n => ?_) q
  let incl : C(bdrySimplex d, simplexCollar d c) := restrictPairMap (ContinuousMap.id (StdSimplex d)) hsub
  let ret : C(simplexCollar d c, bdrySimplex d) :=
    ⟨fun t => ⟨collarRetractMap d c hc t, radialRetract_mem_bdry t.1 (ne_barycenter_of_mem_collar hc t.2)⟩,
      (collarRetractMap d c hc).continuous.subtype_mk _⟩
  refine bijective_cohomologyMap_of_homotopyEquiv hiB
    { toFun := incl
      invFun := ret
      left_inv := ⟨{
        toFun := fun p => p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun t => by
          apply Subtype.ext
          change t.1 = radialRetract t.1 (ne_barycenter_of_mem_collar hc (hsub t.2))
          exact (radialRetract_eq_self t.1 t.2 _).symm
        map_one_left := fun _ => rfl
      }⟩
      right_inv := ⟨{
        toFun := fun p => collarDefRetract d c hc (unitInterval.symm p.1, p.2)
        continuous_toFun := (collarDefRetract d c hc).continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prod_mk continuous_snd)
        map_zero_left := fun t => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change Real.toNNReal (1 - (1 - (0 : ℝ))) * t.1.1 i +
            Real.toNNReal (1 - (0 : ℝ)) * (collarRetractMap d c hc t).1 i =
            (collarRetractMap d c hc t).1 i
          simp
        map_one_left := fun t => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change Real.toNNReal (1 - (1 - (1 : ℝ))) * t.1.1 i +
            Real.toNNReal (1 - (1 : ℝ)) * (collarRetractMap d c hc t).1 i = t.1.1 i
          simp
      }⟩ } n

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
