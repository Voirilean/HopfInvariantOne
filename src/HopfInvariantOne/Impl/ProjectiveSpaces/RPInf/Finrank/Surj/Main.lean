import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj.Geom
import Mathlib.Topology.Order.IntermediateValue

/-!
# Surjectivity of `H^n(ℝP^{n+1}; ℤ₂) → H^n(ℝP^n; ℤ₂)` (Card M6C1C)

Proves `HopfInvariantOne.Specs.RPInfFinrankAux.RpStepSurj`:
for every `n : ℕ`, the restriction map `cohomologyMap (subtypeIncl (rpEquator n)) n`
is surjective.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic
open scoped Classical

noncomputable section

/-! ### 1. Naturality of `relToAbsMap` and `connectingMap` -/

private lemma relCohomologyMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relCohomologyMap f hf n = relCohomologyMap g hg n := by
  subst hfg; rfl

private lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : RelSingCohomology Y B n) :
    cohomologyMap f n (relToAbsMap Y B n x) =
      relToAbsMap X A n (relCohomologyMap f hf n x) := by
  cases n with
  | zero =>
      apply Subtype.ext; ext σ; rfl
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        rfl

private def restrictPairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) where
  toFun a := ⟨f a.1, hf a.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk (fun a => hf a.2)

private lemma connectingMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (x : SingCohomology B n) :
    relCohomologyMap f hf (n + 1) (connectingMap Y B n x) =
      connectingMap X A n (cohomologyMap (restrictPairMap f hf) n x) := by
  have hstep : ∀ ψ : LinearMap.ker (coboundary B n),
      relCohomologyMap f hf (n + 1) (connectingMap Y B n (toCohomologyClass n ψ)) =
        connectingMap X A n (toCohomologyClass n (cocyclePullback (restrictPairMap f hf) n ψ)) := by
    intro ψ
    let β : SingCochain Y n := extendCochain Y B n ψ.1
    have hβ_pull : cochainPullback (subtypeIncl A) n (cochainPullback f n β) =
        (cocyclePullback (restrictPairMap f hf) n ψ).1 := by
      ext τ
      have hcomp : f.comp ((subtypeIncl A).comp τ) =
          (subtypeIncl B).comp ((restrictPairMap f hf).comp τ) := by
        ext t; rfl
      change β (f.comp ((subtypeIncl A).comp τ)) = ψ.1 ((restrictPairMap f hf).comp τ)
      rw [hcomp]
      have hpb := congrFun (pullback_extendCochain Y B n ψ.1) ((restrictPairMap f hf).comp τ)
      exact hpb
    have hrel : coboundary X n (cochainPullback f n β) ∈ RelSingCochain X A (n + 1) := by
      rw [mem_relSingCochain_iff_pullback_eq_zero, ← coboundary_pullback, hβ_pull]
      exact (cocyclePullback (restrictPairMap f hf) n ψ).2
    have hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n (cochainPullback f n β), hrel⟩ = 0 := by
      apply Subtype.ext
      change ((coboundary X (n + 1)).comp (coboundary X n)) (cochainPullback f n β) = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [connectingMap_toCohomologyClass_eq_of_lift X A n
      (cocyclePullback (restrictPairMap f hf) n ψ) (cochainPullback f n β) hβ_pull hrel hcocyc]
    have hLHS : connectingMap Y B n (toCohomologyClass n ψ) =
        Submodule.Quotient.mk (connectingCocycle Y B n ψ) := by
      cases n <;> rfl
    rw [hLHS]
    change Submodule.Quotient.mk (relCocyclePullback f hf (n + 1) (connectingCocycle Y B n ψ)) = _
    congr 1
  cases n with
  | zero =>
      exact hstep x
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ ψ =>
        have h1 : toCohomologyClass (n + 1) ψ = Submodule.Quotient.mk ψ := rfl
        have h2 : cohomologyMap (restrictPairMap f hf) (n + 1) (Submodule.Quotient.mk ψ) =
            toCohomologyClass (n + 1) (cocyclePullback (restrictPairMap f hf) (n + 1) ψ) := by
          rw [cohomologyMap_succ_mk]; rfl
        rw [h2, ← h1]
        exact hstep ψ

/-! ### 2. Sign constancy on standard simplices & rank-1 `ℤ₂`-automorphisms -/

private def stdSimplexVertex0 (k : ℕ) : StdSimplex k :=
  ⟨fun i : Fin (k + 1) => if i = 0 then (1 : NNReal) else 0, by
    show ∑ i : Fin (k + 1), (if i = 0 then (1 : NNReal) else 0) = 1
    simp⟩

private lemma stdSimplex_sign_const {k : ℕ} (g : C(StdSimplex k, ℝ))
    (hne : ∀ t : StdSimplex k, g t ≠ 0) (t₁ t₂ : StdSimplex k) :
    0 < g t₁ ↔ 0 < g t₂ := by
  have hdir : ∀ u v : StdSimplex k, 0 < g u → 0 < g v := by
    intro u v hu
    by_contra hv
    have hv' : g v < 0 := lt_of_le_of_ne (not_lt.mp hv) (hne v)
    let γ : ℝ → StdSimplex k := fun s =>
      if hs : s ∈ Set.Icc (0 : ℝ) 1 then
        ⟨fun i : Fin (k + 1) =>
          Real.toNNReal (1 - s) * u.1 i + Real.toNNReal s * v.1 i, by
          show ∑ i : Fin (k + 1), (Real.toNNReal (1 - s) * u.1 i + Real.toNNReal s * v.1 i) = 1
          have hu2 : ∑ i : Fin (k + 1), u.1 i = 1 := u.2
          have hv2 : ∑ i : Fin (k + 1), v.1 i = 1 := v.2
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu2, hv2]
          apply NNReal.eq
          push_cast
          rw [Real.coe_toNNReal _ (by linarith [hs.2]), Real.coe_toNNReal _ hs.1]
          ring⟩
      else u
    have hcont : ContinuousOn (fun s => g (γ s)) (Set.Icc (0 : ℝ) 1) := by
      let γ' : C(unitInterval, StdSimplex k) :=
        ⟨fun s => ⟨fun i : Fin (k + 1) =>
            Real.toNNReal (1 - (s : ℝ)) * u.1 i + Real.toNNReal (s : ℝ) * v.1 i, by
            show ∑ i : Fin (k + 1),
              (Real.toNNReal (1 - (s : ℝ)) * u.1 i + Real.toNNReal (s : ℝ) * v.1 i) = 1
            have hu2 : ∑ i : Fin (k + 1), u.1 i = 1 := u.2
            have hv2 : ∑ i : Fin (k + 1), v.1 i = 1 := v.2
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu2, hv2]
            apply NNReal.eq
            push_cast
            rw [Real.coe_toNNReal _ (by linarith [s.2.2]), Real.coe_toNNReal _ s.2.1]
            ring⟩, by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          have hs : Continuous (fun s : unitInterval => Real.toNNReal (s : ℝ)) :=
            continuous_real_toNNReal.comp continuous_subtype_val
          have ht : Continuous (fun s : unitInterval => Real.toNNReal (1 - (s : ℝ))) :=
            continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
          exact (ht.mul continuous_const).add (hs.mul continuous_const)⟩
      rw [continuousOn_iff_continuous_restrict]
      have heq : Set.restrict (Set.Icc (0 : ℝ) 1) (fun s => g (γ s)) =
          fun s : unitInterval => g (γ' s) := by
        funext s
        change g (if hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 then _ else u) = g (γ' s)
        rw [dif_pos s.2]
        rfl
      rw [heq]
      exact g.continuous.comp γ'.continuous
    have h0 : g (γ 0) = g u := by
      have hγ0 : γ 0 = u := by
        change (if hs : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 then _ else u) = u
        rw [dif_pos (by constructor <;> norm_num)]
        apply Subtype.ext; ext i
        simp
      rw [hγ0]
    have h1 : g (γ 1) = g v := by
      have hγ1 : γ 1 = v := by
        change (if hs : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 then _ else u) = v
        rw [dif_pos (by constructor <;> norm_num)]
        apply Subtype.ext; ext i
        simp
      rw [hγ1]
    have h0mem : (0 : ℝ) ∈ Set.Icc (g (γ 1)) (g (γ 0)) := by
      rw [h0, h1]; exact ⟨le_of_lt hv', le_of_lt hu⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont h0mem
    exact hne (γ s) hs
  exact ⟨hdir t₁ t₂, hdir t₂ t₁⟩

private lemma linearMap_eq_id_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 1) (T : V →ₗ[ZMod 2] V) (hT : Function.Injective T)
    (x : V) : T x = x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have hspan : Submodule.span (ZMod 2) {x} = ⊤ :=
      (finrank_eq_one_iff_of_nonzero x hx).mp hV
    have hmem : T x ∈ Submodule.span (ZMod 2) {x} := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul] at hc
      have hx0 : x = 0 := hT (by rw [← hc, map_zero])
      exact absurd hx0 hx
    · simpa using hc.symm

/-! ### 3. Vanishing `H^k(ℝP^d; ℤ₂) = 0` for `k > d` -/

private lemma rpFin_cohomology_vanish :
    ∀ (d k : ℕ), d < k → Subsingleton (SingCohomology (RPFin d) k)
  | 0, k, hk => by
      obtain ⟨e⟩ := rpFin_zero_homeo
      have hbij := bijective_cohomologyMap_of_homeomorph hiBundle e k
      exact subsingleton_of_linearEquiv (R := ZMod 2)
        (LinearEquiv.ofBijective _ hbij).symm (punit_H_subsingleton k hk)
  | 1, k, hk => by
      have hbij := bijective_cohomologyMap_of_homeomorph hiBundle rp1HomeoSphere1 k
      have hSph : Subsingleton (SingCohomology (Sphere 1) k) :=
        (sphBundle.sphere 1 (by omega) k).2 (by omega) (by omega)
      exact subsingleton_of_linearEquiv (R := ZMod 2)
        (LinearEquiv.ofBijective _ hbij).symm hSph
  | d + 2, k, hk => by
      have hrel : Subsingleton (RelSingCohomology (RPFin (d + 2)) (rpThickEq (d + 1)) k) :=
        rel_rpThickEq_subsingleton (d + 1) (by omega) k (by omega)
      have hIH : Subsingleton (SingCohomology (RPFin (d + 1)) k) :=
        rpFin_cohomology_vanish (d + 1) k (by omega)
      have hA_bij := bijective_cohomologyMap_of_homotopyEquiv hiBundle
        (rpFinHomotopyEquivThickEq (d + 1)) k
      have hA : Subsingleton (SingCohomology (rpThickEq (d + 1)) k) :=
        subsingleton_of_linearEquiv (R := ZMod 2) (LinearEquiv.ofBijective _ hA_bij) hIH
      refine ⟨fun x y => ?_⟩
      have hdiff_ker : x - y ∈ LinearMap.ker (cohomologyMap (subtypeIncl (rpThickEq (d + 1))) k) := by
        rw [LinearMap.mem_ker]
        exact @Subsingleton.elim _ hA _ _
      rw [← range_relToAbsMap_eq_ker_pullback] at hdiff_ker
      obtain ⟨z, hz⟩ := hdiff_ker
      have hz0 : z = 0 := @Subsingleton.elim _ hrel z 0
      rw [hz0, map_zero] at hz
      exact sub_eq_zero.mp hz.symm

/-! ### 4. Vanishing of `q* : H^{m+1}(ℝP^{m+1}; ℤ₂) → H^{m+1}(S^{m+1}; ℤ₂)` -/

private lemma exists_half_split_of_nonzero_coord
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (q : C(X, Y)) (hq : Set.MapsTo q A B)
    (a : C(X, X)) (ha : Set.MapsTo a A A) (hqa : q.comp a = q)
    (coord : C(X, ℝ)) (hcoord_ne : ∀ x, coord x ≠ 0)
    (hcoord_neg : ∀ x, coord (a x) = -(coord x)) (m : ℕ) :
    ∃ H_half : RelSingCohomology Y B (m + 1) →ₗ[ZMod 2] RelSingCohomology X A (m + 1),
      ∀ y, relCohomologyMap q hq (m + 1) y =
        H_half y + relCohomologyMap a ha (m + 1) (H_half y) := by
  let halfCochain : ∀ k : ℕ, RelSingCochain Y B k →ₗ[ZMod 2] RelSingCochain X A k :=
    fun k =>
      { toFun := fun φ =>
          ⟨fun σ => if 0 < coord (σ (stdSimplexVertex0 k))
            then φ.1 (q.comp σ) else 0, by
            intro σ hσ
            dsimp only
            split_ifs
            · apply φ.2
              rintro _ ⟨t, rfl⟩
              exact hq (hσ ⟨t, rfl⟩)
            · rfl⟩
        map_add' := fun φ₁ φ₂ => by
          apply Subtype.ext; ext σ
          change (if 0 < _ then φ₁.1 (q.comp σ) + φ₂.1 (q.comp σ) else 0) =
            (if 0 < _ then φ₁.1 (q.comp σ) else 0) + (if 0 < _ then φ₂.1 (q.comp σ) else 0)
          split_ifs <;> simp
        map_smul' := fun r φ => by
          apply Subtype.ext; ext σ
          change (if 0 < _ then r * φ.1 (q.comp σ) else 0) =
            r * (if 0 < _ then φ.1 (q.comp σ) else 0)
          split_ifs <;> simp }
  have hhalf_cobdry : ∀ (k : ℕ) (φ : RelSingCochain Y B k),
      relCoboundary X A k (halfCochain k φ) =
        halfCochain (k + 1) (relCoboundary Y B k φ) := by
    intro k φ
    apply Subtype.ext; ext σ
    let g : C(StdSimplex (k + 1), ℝ) := coord.comp σ
    have hg_ne : ∀ t : StdSimplex (k + 1), g t ≠ 0 := fun t => hcoord_ne (σ t)
    have hface_sign : ∀ i : Fin (k + 2),
        (0 < coord ((σ.comp (faceMap i)) (stdSimplexVertex0 k))) ↔
        (0 < coord (σ (stdSimplexVertex0 (k + 1)))) := fun i =>
      stdSimplex_sign_const g hg_ne (faceMap i (stdSimplexVertex0 k)) (stdSimplexVertex0 (k + 1))
    change (∑ i : Fin (k + 2),
        if 0 < coord ((σ.comp (faceMap i)) (stdSimplexVertex0 k))
        then φ.1 (q.comp (σ.comp (faceMap i))) else 0) =
      if 0 < coord (σ (stdSimplexVertex0 (k + 1)))
      then ∑ i : Fin (k + 2), φ.1 ((q.comp σ).comp (faceMap i)) else 0
    by_cases hpos : 0 < coord (σ (stdSimplexVertex0 (k + 1)))
    · rw [if_pos hpos]
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos ((hface_sign i).mpr hpos)]
      rfl
    · rw [if_neg hpos]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h => hpos ((hface_sign i).mp h))]
  let halfCocycle : LinearMap.ker (relCoboundary Y B (m + 1)) →ₗ[ZMod 2]
      LinearMap.ker (relCoboundary X A (m + 1)) :=
    { toFun := fun φ => ⟨halfCochain (m + 1) φ.1, by
        change relCoboundary X A (m + 1) (halfCochain (m + 1) φ.1) = 0
        rw [hhalf_cobdry, φ.2, map_zero]⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp
      map_smul' := fun _ _ => by apply Subtype.ext; simp }
  let H_half : RelSingCohomology Y B (m + 1) →ₗ[ZMod 2]
      RelSingCohomology X A (m + 1) :=
    Submodule.liftQ (LinearMap.range (relCoboundaryToKer Y B m))
      ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A m))).comp halfCocycle)
      (by
        rintro x ⟨ψ, rfl⟩
        change Submodule.Quotient.mk (halfCocycle (relCoboundaryToKer Y B m ψ)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨halfCochain m ψ, ?_⟩
        apply Subtype.ext
        exact hhalf_cobdry m ψ)
  refine ⟨H_half, fun y => ?_⟩
  induction y using Submodule.Quotient.induction_on with
  | _ φ =>
    have hcoc : relCocyclePullback q hq (m + 1) φ =
        halfCocycle φ +
          (relCocyclePullback a ha (m + 1) (halfCocycle φ) :
            LinearMap.ker (relCoboundary X A (m + 1))) := by
      apply Subtype.ext; apply Subtype.ext; ext σ
      simp only [Submodule.coe_add, Pi.add_apply]
      have hne := hcoord_ne (σ (stdSimplexVertex0 (m + 1)))
      have ha_last : coord ((a.comp σ) (stdSimplexVertex0 (m + 1))) =
          -(coord (σ (stdSimplexVertex0 (m + 1)))) := hcoord_neg _
      have hqa_σ : q.comp (a.comp σ) = q.comp σ := by
        rw [← ContinuousMap.comp_assoc, hqa]
      have hL : (relCocyclePullback q hq (m + 1) φ).1.1 σ = φ.1.1 (q.comp σ) := rfl
      have hR1 : (halfCocycle φ).1.1 σ =
          if 0 < coord (σ (stdSimplexVertex0 (m + 1))) then φ.1.1 (q.comp σ) else 0 := rfl
      have hR2 : (relCocyclePullback a ha (m + 1) (halfCocycle φ)).1.1 σ =
          if 0 < coord ((a.comp σ) (stdSimplexVertex0 (m + 1)))
          then φ.1.1 (q.comp (a.comp σ)) else 0 := rfl
      rw [hL, hR1, hR2, ha_last, hqa_σ]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [if_neg (not_lt.mpr (le_of_lt hneg)), if_pos (neg_pos.mpr hneg), zero_add]
      · rw [if_pos hpos, if_neg (not_lt.mpr (le_of_lt (neg_neg_of_pos hpos))), add_zero]
    let mkS := Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A m))
    exact (congrArg mkS hcoc).trans (mkS.map_add _ _)

private lemma cohomologyMap_rpQuot_eq_zero (m : ℕ) :
    cohomologyMap (rpQuot (m + 1)) (m + 1) = 0 := by
  let U_RP : Set (RPFin (m + 1)) := rpOpenEq m
  let A_RP : Set (RPFin (m + 1)) := rpThickEq m
  let U_S : Set (EucSphere (m + 1)) := (rpQuot (m + 1)) ⁻¹' U_RP
  let A_S : Set (EucSphere (m + 1)) := (rpQuot (m + 1)) ⁻¹' A_RP
  have hcl_S : closure U_S ⊆ interior A_S := by
    calc closure U_S
        ⊆ (rpQuot (m + 1)) ⁻¹' closure U_RP :=
          (rpQuot (m + 1)).continuous.closure_preimage_subset U_RP
      _ ⊆ (rpQuot (m + 1)) ⁻¹' interior A_RP :=
          Set.preimage_mono (closure_rpOpenEq_subset_interior_rpThickEq m)
      _ ⊆ interior A_S :=
          interior_maximal (Set.preimage_mono interior_subset)
            (isOpen_interior.preimage (rpQuot (m + 1)).continuous)
  let X_RP := ↑(U_RPᶜ : Set (RPFin (m + 1)))
  let A_RP' : Set X_RP := { z : X_RP | (z : RPFin (m + 1)) ∈ A_RP }
  let X_S := ↑(U_Sᶜ : Set (EucSphere (m + 1)))
  let A_S' : Set X_S := { x : X_S | (x : EucSphere (m + 1)) ∈ A_S }
  let q_exc : C(X_S, X_RP) :=
    ⟨fun x => ⟨rpQuot (m + 1) x.1, x.2⟩,
      ((rpQuot (m + 1)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hq_exc_maps : Set.MapsTo q_exc A_S' A_RP' := fun _ hx => hx
  have ha_exc_mem : ∀ x : X_S, sphereNeg (m + 1) x.1 ∈ U_Sᶜ := by
    intro x
    change rpQuot (m + 1) (sphereNeg (m + 1) x.1) ∉ U_RP
    have hq : rpQuot (m + 1) (sphereNeg (m + 1) x.1) = rpQuot (m + 1) x.1 :=
      congrFun (congrArg DFunLike.coe (rpQuot_comp_sphereNegMap (m + 1))) x.1
    rw [hq]; exact x.2
  let a_exc : C(X_S, X_S) :=
    ⟨fun x => ⟨sphereNeg (m + 1) x.1, ha_exc_mem x⟩,
      ((sphereNegMap (m + 1)).continuous.comp continuous_subtype_val).subtype_mk ha_exc_mem⟩
  have ha_exc_maps : Set.MapsTo a_exc A_S' A_S' := by
    intro x hx
    change rpQuot (m + 1) (sphereNeg (m + 1) x.1) ∈ A_RP
    have hq : rpQuot (m + 1) (sphereNeg (m + 1) x.1) = rpQuot (m + 1) x.1 :=
      congrFun (congrArg DFunLike.coe (rpQuot_comp_sphereNegMap (m + 1))) x.1
    rw [hq]; exact hx
  have hq_comp_a_exc : q_exc.comp a_exc = q_exc := by
    ext x
    change rpQuot (m + 1) (sphereNeg (m + 1) x.1) = rpQuot (m + 1) x.1
    exact congrFun (congrArg DFunLike.coe (rpQuot_comp_sphereNegMap (m + 1))) x.1
  let coord : C(X_S, ℝ) :=
    ⟨fun x => x.1.1 (Fin.last (m + 1)),
      (EuclideanSpace.proj (Fin.last (m + 1))).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)⟩
  obtain ⟨H_half, hsplit_exc⟩ :=
    exists_half_split_of_nonzero_coord A_S' A_RP' q_exc hq_exc_maps a_exc ha_exc_maps
      hq_comp_a_exc coord (fun x => last_ne_zero_of_initNorm_le m x.1 (not_lt.mp x.2))
      (fun _ => rfl) m
  -- Transport back across excision
  have hq_maps : Set.MapsTo (rpQuot (m + 1)) A_S A_RP := fun _ hx => hx
  have hincRP : Set.MapsTo (subtypeIncl (U_RPᶜ : Set (RPFin (m + 1)))) A_RP' A_RP := fun _ hx => hx
  have hincS : Set.MapsTo (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))) A_S' A_S := fun _ hx => hx
  have ha_maps : Set.MapsTo (sphereNegMap (m + 1)) A_S A_S := by
    intro x hx
    change rpQuot (m + 1) (sphereNeg (m + 1) x) ∈ A_RP
    have hq : rpQuot (m + 1) (sphereNeg (m + 1) x) = rpQuot (m + 1) x :=
      congrFun (congrArg DFunLike.coe (rpQuot_comp_sphereNegMap (m + 1))) x
    rw [hq]; exact hx
  have hExcS : Function.Bijective (relCohomologyMap (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1))))
      hincS (m + 1)) := excBundle.excision U_S A_S hcl_S (m + 1)
  let eExcS : RelSingCohomology (EucSphere (m + 1)) A_S (m + 1) ≃ₗ[ZMod 2]
      RelSingCohomology X_S A_S' (m + 1) :=
    LinearEquiv.ofBijective _ hExcS
  have hExcRP_map : ∀ α : RelSingCohomology (RPFin (m + 1)) A_RP (m + 1),
      eExcS (relCohomologyMap (rpQuot (m + 1)) hq_maps (m + 1) α) =
        relCohomologyMap q_exc hq_exc_maps (m + 1)
          (relCohomologyMap (subtypeIncl (U_RPᶜ : Set (RPFin (m + 1)))) hincRP (m + 1) α) := by
    intro α
    change relCohomologyMap (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))) hincS (m + 1)
        (relCohomologyMap (rpQuot (m + 1)) hq_maps (m + 1) α) = _
    rw [← LinearMap.comp_apply, ← relCohomologyMap_comp, ← LinearMap.comp_apply,
      ← relCohomologyMap_comp]
    have hcomp : (rpQuot (m + 1)).comp (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))) =
        (subtypeIncl (U_RPᶜ : Set (RPFin (m + 1)))).comp q_exc := by
      ext x; rfl
    exact LinearMap.congr_fun (relCohomologyMap_congr hcomp _ _ (m + 1)) α
  have hExcS_a : ∀ β : RelSingCohomology (EucSphere (m + 1)) A_S (m + 1),
      eExcS (relCohomologyMap (sphereNegMap (m + 1)) ha_maps (m + 1) β) =
        relCohomologyMap a_exc ha_exc_maps (m + 1) (eExcS β) := by
    intro β
    change relCohomologyMap (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))) hincS (m + 1)
        (relCohomologyMap (sphereNegMap (m + 1)) ha_maps (m + 1) β) =
      relCohomologyMap a_exc ha_exc_maps (m + 1)
        (relCohomologyMap (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))) hincS (m + 1) β)
    rw [← LinearMap.comp_apply, ← relCohomologyMap_comp, ← LinearMap.comp_apply,
      ← relCohomologyMap_comp]
    have hcomp : (sphereNegMap (m + 1)).comp (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))) =
        (subtypeIncl (U_Sᶜ : Set (EucSphere (m + 1)))).comp a_exc := by
      ext x; rfl
    exact LinearMap.congr_fun (relCohomologyMap_congr hcomp _ _ (m + 1)) β
  -- `a* = id` on `H^{m+1}(S^{m+1}; ℤ₂)`
  have ha_id : ∀ x : SingCohomology (EucSphere (m + 1)) (m + 1),
      cohomologyMap (sphereNegMap (m + 1)) (m + 1) x = x := by
    have hfin : Module.finrank (ZMod 2) (SingCohomology (EucSphere (m + 1)) (m + 1)) = 1 :=
      (sphBundle.sphere (m + 1) (by omega) (m + 1)).1 (Or.inr rfl)
    have hinj : Function.Injective (cohomologyMap (sphereNegMap (m + 1)) (m + 1)) := by
      intro u v huv
      have hcomp : (cohomologyMap (sphereNegMap (m + 1)) (m + 1)).comp
          (cohomologyMap (sphereNegMap (m + 1)) (m + 1)) = LinearMap.id := by
        rw [← cohomologyMap_comp, sphereNegMap_comp_self, cohomologyMap_id]
      have hu := LinearMap.congr_fun hcomp u
      have hv := LinearMap.congr_fun hcomp v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hu hv
      rw [← hu, ← hv, huv]
    exact linearMap_eq_id_of_finrank_one hfin _ hinj
  -- Surjectivity of `relToAbsMap (RPFin (m + 1)) A_RP (m + 1)`
  have hj_surj : Function.Surjective (relToAbsMap (RPFin (m + 1)) A_RP (m + 1)) := by
    intro u
    have hA_bij := bijective_cohomologyMap_of_homotopyEquiv hiBundle
      (rpFinHomotopyEquivThickEq m) (m + 1)
    have hA_sub : Subsingleton (SingCohomology A_RP (m + 1)) :=
      subsingleton_of_linearEquiv (R := ZMod 2) (LinearEquiv.ofBijective _ hA_bij)
        (rpFin_cohomology_vanish m (m + 1) (by omega))
    have hker : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl A_RP) (m + 1)) := by
      rw [LinearMap.mem_ker]
      exact @Subsingleton.elim _ hA_sub _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hker
    exact hker
  -- Conclude `cohomologyMap (rpQuot (m + 1)) (m + 1) = 0`
  apply LinearMap.ext
  intro u
  obtain ⟨α, rfl⟩ := hj_surj u
  let y := relCohomologyMap (subtypeIncl (U_RPᶜ : Set (RPFin (m + 1)))) hincRP (m + 1) α
  let β := eExcS.symm (H_half y)
  have hrel_eq : relCohomologyMap (rpQuot (m + 1)) hq_maps (m + 1) α =
      β + relCohomologyMap (sphereNegMap (m + 1)) ha_maps (m + 1) β := by
    apply eExcS.injective
    rw [map_add, hExcRP_map, hExcS_a, eExcS.apply_symm_apply]
    exact hsplit_exc y
  rw [relToAbsMap_natural (rpQuot (m + 1)) hq_maps (m + 1) α, hrel_eq, map_add,
    ← relToAbsMap_natural (sphereNegMap (m + 1)) ha_maps (m + 1) β, ha_id,
    LinearMap.zero_apply, ← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]

/-! ### 5. Main theorem: `RpStepSurj` -/

/-- Card `M6C1C`: for every `n : ℕ`, the restriction map
`H^n(ℝP^{n+1}; ℤ₂) → H^n(rpEquator n; ℤ₂)` is surjective. -/
theorem restrict_surjective : RpStepSurj := by
  intro n
  cases n with
  | zero =>
      let y0 : rpEquator 0 := ⟨rpEquatorEmbedding 0 (rpQuot 0 eucSphereZeroPoint), ⟨_, rfl⟩⟩
      let r : C(RPFin 1, rpEquator 0) := ContinuousMap.const (RPFin 1) y0
      have hsub : Subsingleton (rpEquator 0) := by
        refine ⟨fun a b => ?_⟩
        rcases a with ⟨a, za, rfl⟩
        rcases b with ⟨b, zb, rfl⟩
        apply Subtype.ext
        have hzab : za = zb := @Subsingleton.elim _ subsingleton_rpFin_zero za zb
        rw [hzab]
      have hcomp : r.comp (subtypeIncl (rpEquator 0)) = ContinuousMap.id (rpEquator 0) := by
        ext x
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub _ _)
      intro u
      refine ⟨cohomologyMap r 0 u, ?_⟩
      have h := LinearMap.congr_fun (cohomologyMap_comp (subtypeIncl (rpEquator 0)) r 0).symm u
      rw [hcomp, cohomologyMap_id] at h
      simpa using h
  | succ m =>
      -- Factor `subtypeIncl (rpEquator (m + 1))` through `rpThickEq (m + 1)`
      have hfac : subtypeIncl (rpEquator (m + 1)) =
          (subtypeIncl (rpThickEq (m + 1))).comp (inclEqToThick (m + 1)) := by
        ext x; rfl
      rw [hfac, cohomologyMap_comp]
      have hEqBij : Function.Bijective (cohomologyMap (inclEqToThick (m + 1)) (m + 1)) :=
        bijective_cohomologyMap_of_homotopyEquiv hiBundle
          (rpEquatorHomotopyEquivThickEq (m + 1)) (m + 1)
      -- Suffices to show `cohomologyMap (subtypeIncl (rpThickEq (m + 1))) (m + 1)` is surjective
      suffices hsurj : Function.Surjective
          (cohomologyMap (subtypeIncl (rpThickEq (m + 1))) (m + 1)) by
        exact hEqBij.2.comp hsurj
      -- Equivalently, `connectingMap (RPFin (m + 2)) (rpThickEq (m + 1)) (m + 1) = 0`
      suffices hdelta : connectingMap (RPFin (m + 2)) (rpThickEq (m + 1)) (m + 1) = 0 by
        intro u
        have hker : u ∈ LinearMap.ker (connectingMap (RPFin (m + 2)) (rpThickEq (m + 1)) (m + 1)) := by
          rw [LinearMap.mem_ker, hdelta]; rfl
        rw [← range_pullback_eq_ker_connectingMap] at hker
        exact hker
      -- Excision + homeomorphism to `(DbSet (m + 1) (3 / 4), Ann)`
      let B : Set (DbSet (m + 1) (3 / 4)) := { v | (1 / 2 : ℝ) ≤ ‖v.1.1‖ }
      let f_symm : C(DbSet (m + 1) (3 / 4), ↑((rpOpenEq (m + 1))ᶜ : Set (RPFin (m + 2)))) :=
        (excisedHomeo (m + 1)).symm
      let f_pair : C(DbSet (m + 1) (3 / 4), RPFin (m + 2)) :=
        (subtypeIncl ((rpOpenEq (m + 1))ᶜ : Set (RPFin (m + 2)))).comp f_symm
      have hf_maps : Set.MapsTo f_pair B (rpThickEq (m + 1)) := by
        intro v hv
        change (1 / 2 : ℝ) ≤ initNorm (m + 1) ((excisedHomeo (m + 1)).symm v).1
        rw [← excisedHomeo_norm (m + 1) ((excisedHomeo (m + 1)).symm v),
          (excisedHomeo (m + 1)).apply_symm_apply]
        exact hv
      have hf_bij : Function.Bijective (relCohomologyMap f_pair hf_maps (m + 2)) := by
        have hExc := excBundle.excision (rpOpenEq (m + 1)) (rpThickEq (m + 1))
          (closure_rpOpenEq_subset_interior_rpThickEq (m + 1)) (m + 2)
        have hA : Set.MapsTo (excisedHomeo (m + 1) : C(_, _))
            {x : ↑((rpOpenEq (m + 1))ᶜ : Set (RPFin (m + 2))) |
              (x : RPFin (m + 2)) ∈ rpThickEq (m + 1)} B := by
          intro z hz
          change (1 / 2 : ℝ) ≤ ‖(excisedHomeo (m + 1) z).1.1‖
          rw [excisedHomeo_norm]; exact hz
        have hB : Set.MapsTo f_symm B
            {x : ↑((rpOpenEq (m + 1))ᶜ : Set (RPFin (m + 2))) |
              (x : RPFin (m + 2)) ∈ rpThickEq (m + 1)} := hf_maps
        have hH := bijective_relCohomologyMap_of_homeomorph hiBundle
          (excisedHomeo (m + 1)).symm hB hA (m + 2)
        have hcomp_rel : relCohomologyMap f_pair hf_maps (m + 2) =
            (relCohomologyMap f_symm hB (m + 2)).comp
              (relCohomologyMap (subtypeIncl ((rpOpenEq (m + 1))ᶜ : Set (RPFin (m + 2))))
                (fun _ hx => hx) (m + 2)) :=
          relCohomologyMap_comp f_symm (subtypeIncl ((rpOpenEq (m + 1))ᶜ : Set (RPFin (m + 2))))
            hB (fun _ hx => hx) (m + 2)
        rw [hcomp_rel]
        exact hH.comp hExc
      -- Factor `retractThickEq (m + 1) ∘ restrictPairMap f_pair hf_maps = rpQuot (m + 1) ∘ r_B`
      let r_B : C(B, EucSphere (m + 1)) :=
        ⟨fun v => ⟨(‖v.1.1.1‖)⁻¹ • v.1.1.1, by
            have hv : (1 / 2 : ℝ) ≤ ‖v.1.1.1‖ := v.2
            have hpos : 0 < ‖v.1.1.1‖ := by linarith
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]⟩, by
          refine Continuous.subtype_mk ?_ _
          have hv : Continuous (fun v : B => v.1.1.1) :=
            continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
          have hne : ∀ v : B, ‖v.1.1.1‖ ≠ 0 := fun v => by
            have h : (1 / 2 : ℝ) ≤ ‖v.1.1.1‖ := v.2
            linarith
          exact ((continuous_norm.comp hv).inv₀ hne).smul hv⟩
      have hfactor : (retractThickEq (m + 1)).comp (restrictPairMap f_pair hf_maps) =
          (rpQuot (m + 1)).comp r_B := by
        ext v
        have hv : (1 / 2 : ℝ) ≤ ‖v.1.1.1‖ := v.2
        have hnorm : ‖initVec (m + 1) (dbToSphere (m + 1) v.1).1‖ = ‖v.1.1.1‖ := by
          change ‖initVec (m + 1) (appendLast (m + 1) v.1.1.1 _)‖ = ‖v.1.1.1‖
          rw [initVec_appendLast]
        have hxge : (1 / 2 : ℝ) ≤ ‖initVec (m + 1) (dbToSphere (m + 1) v.1).1‖ := by linarith
        change retractThickEqFun (m + 1)
            ⟨rpQuot (m + 2) (dbToSphere (m + 1) v.1), hf_maps v.2⟩ =
          rpQuot (m + 1) (r_B v)
        rw [retractThickEqFun_mk (m + 1) (dbToSphere (m + 1) v.1) hxge]
        congr 1
        apply Subtype.ext
        change (‖initVec (m + 1) (appendLast (m + 1) v.1.1.1 _)‖)⁻¹ •
            initVec (m + 1) (appendLast (m + 1) v.1.1.1 _) = (‖v.1.1.1‖)⁻¹ • v.1.1.1
        rw [initVec_appendLast]
      have hpull_zero : cohomologyMap (restrictPairMap f_pair hf_maps) (m + 1) = 0 := by
        have hret_bij : Function.Bijective (cohomologyMap (retractThickEq (m + 1)) (m + 1)) :=
          bijective_cohomologyMap_of_homotopyEquiv hiBundle
            (rpFinHomotopyEquivThickEq (m + 1)).symm (m + 1)
        apply LinearMap.ext
        intro u
        obtain ⟨w, rfl⟩ := hret_bij.2 u
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hfactor, cohomologyMap_comp,
          LinearMap.comp_apply, cohomologyMap_rpQuot_eq_zero m, LinearMap.zero_apply, map_zero]
        rfl
      -- By naturality of `connectingMap` and injectivity of `relCohomologyMap f_pair`, `δ = 0`
      apply LinearMap.ext
      intro u
      apply hf_bij.1
      rw [connectingMap_natural f_pair hf_maps (m + 1) u, hpull_zero, LinearMap.zero_apply,
        map_zero, LinearMap.zero_apply, map_zero]

end

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj
