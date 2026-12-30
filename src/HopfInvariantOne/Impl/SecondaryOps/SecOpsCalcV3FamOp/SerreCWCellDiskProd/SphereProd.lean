import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.SplitExact

/-!
# Suspension Induction for `prodKernel p F q`

Computes `prodKernel p F q := LinearMap.ker (cohomologyMap (ptIncl p F) q)` for every
`p : ℕ`, topological space `F`, and degree `q : ℕ`:
- `q < p → Subsingleton (prodKernel p F q)`
- `p ≤ q → Nonempty (prodKernel p F q ≃ₗ[ZMod 2] SingCohomology F (q - p))`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-- Step 1: `H^q(S^n × F, upperBand n × F) ≃ₗ prodKernel n F q`. -/
private theorem relUpperBandProdEquiv (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (n : ℕ) (F : Type) [TopologicalSpace F] (q : ℕ) :
    Nonempty (RelSingCohomology (Sphere n × F) (upperBand n ×ˢ (Set.univ : Set F)) q ≃ₗ[ZMod 2]
      prodKernel n F q) := by
  let A : Set (Sphere n × F) := upperBand n ×ˢ (Set.univ : Set F)
  let jA : C(↥A, Sphere n × F) := subtypeIncl A
  let toF : C(↥A, F) := ContinuousMap.snd.comp jA
  let fromF : C(F, ↥A) :=
    ⟨fun f => ⟨(northPole n, f), ⟨(upperBandNorth n).2, trivial⟩⟩,
      (continuous_const.prod_mk continuous_id).subtype_mk _⟩
  have hcomp : jA.comp fromF = ptIncl n F := by ext f <;> rfl
  have htf : toF.comp fromF = ContinuousMap.id F := by ext f; rfl
  have hft : ContinuousMap.Homotopy (fromF.comp toF) (ContinuousMap.id ↥A) :=
    { toFun := fun tx =>
        let h := upperBandContractible n (tx.1, ⟨tx.2.1.1, tx.2.2.1⟩)
        ⟨(h.1, tx.2.1.2), ⟨h.2, trivial⟩⟩
      continuous_toFun := by
        have h1 : Continuous (fun tx : unitInterval × ↥A =>
            (upperBandContractible n (tx.1, ⟨tx.2.1.1, tx.2.2.1⟩)).1) :=
          continuous_subtype_val.comp ((upperBandContractible n).continuous.comp
            (continuous_fst.prod_mk
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
        have h2 : Continuous (fun tx : unitInterval × ↥A => tx.2.1.2) :=
          continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
        exact (h1.prod_mk h2).subtype_mk _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val ((upperBandContractible n).map_zero_left ⟨x.1.1, x.2.1⟩)
        · rfl
      map_one_left := fun x => by
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val ((upperBandContractible n).map_one_left ⟨x.1.1, x.2.1⟩)
        · rfl }
  have hsurj : ∀ k : ℕ, Function.Surjective (cohomologyMap jA k) := by
    intro k
    let e := cohomologyEquivOfHomotopyEquiv hHI fromF toF hft
      (by rw [htf]; exact ContinuousMap.Homotopy.refl _) k
    have hpt_surj : Function.Surjective (cohomologyMap (ptIncl n F) k) := by
      intro y
      refine ⟨cohomologyMap ContinuousMap.snd k y, ?_⟩
      change ((cohomologyMap (ptIncl n F) k).comp (cohomologyMap ContinuousMap.snd k)) y = y
      rw [← cohomologyMap_comp]
      have hid : ContinuousMap.snd.comp (ptIncl n F) = ContinuousMap.id F := by ext f; rfl
      rw [hid, cohomologyMap_id]; rfl
    intro a
    rcases hpt_surj (e a) with ⟨x, hx⟩
    refine ⟨x, e.injective ?_⟩
    change cohomologyMap fromF k (cohomologyMap jA k x) = e a
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomp]
    exact hx
  rcases relEquivOfSurj hLES A hsurj q with ⟨eRel⟩
  let eFrom := cohomologyEquivOfHomotopyEquiv hHI fromF toF hft
    (by rw [htf]; exact ContinuousMap.Homotopy.refl _) q
  have hker : LinearMap.ker (cohomologyMap jA q) = prodKernel n F q := by
    ext x
    simp only [LinearMap.mem_ker, prodKernel]
    rw [← hcomp, cohomologyMap_comp, LinearMap.comp_apply]
    exact ⟨fun h => by rw [h, map_zero],
      fun h => eFrom.injective (by rw [map_zero]; exact h)⟩
  exact ⟨eRel.trans (LinearEquiv.ofEq _ _ hker)⟩

/-- Step 2: Hemisphere excision and suspension for `prodKernel`. -/
theorem prodKernel_succ_equiv (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) (m : ℕ) (F : Type) [TopologicalSpace F] :
    Subsingleton (prodKernel (m + 1) F 0) ∧
      ∀ r : ℕ, Nonempty (prodKernel (m + 1) F (r + 1) ≃ₗ[ZMod 2] prodKernel m F r) := by
  let U : Set (Sphere (m + 1) × F) := openNorth (m + 1) ×ˢ (Set.univ : Set F)
  let A : Set (Sphere (m + 1) × F) := upperBand (m + 1) ×ˢ (Set.univ : Set F)
  have hUA : closure U ⊆ interior A := by
    rw [closure_prod_eq, interior_prod_eq, closure_univ, interior_univ]
    exact Set.prod_mono (closure_openNorth_subset_interior_upperBand (m + 1)) Set.Subset.rfl
  let B : Set (southHemi (m + 1) × F) := equatorBand (m + 1) ×ˢ (Set.univ : Set F)
  let eHomeo : ↥(Uᶜ) ≃ₜ southHemi (m + 1) × F :=
    { toFun := fun x => (⟨x.1.1, fun hx => x.2 ⟨hx, trivial⟩⟩, x.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), fun h => p.1.2 h.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).subtype_mk _ }
  have hex : ∀ q : ℕ, Nonempty (prodKernel (m + 1) F q ≃ₗ[ZMod 2]
      RelSingCohomology (southHemi (m + 1) × F) B q) := by
    intro q
    rcases relUpperBandProdEquiv hHI hLES (m + 1) F q with ⟨e1⟩
    let e2 := LinearEquiv.ofBijective _ (hEXC.excision U A hUA q)
    let e3 := relCohomologyEquivOfHomeomorph
      (A := B) (B := { x : ↥(Uᶜ) | (x : Sphere (m + 1) × F) ∈ A }) eHomeo.symm
      (fun _ hx => ⟨hx.1, trivial⟩) (fun _ hx => ⟨hx.1, trivial⟩) q
    exact ⟨e1.symm.trans (e2.trans e3)⟩
  let jB : C(↥B, southHemi (m + 1) × F) := subtypeIncl B
  let πS : C(southHemi (m + 1) × F, F) := ContinuousMap.snd
  let ιS : C(F, southHemi (m + 1) × F) :=
    ⟨fun f => (southHemiSouth (m + 1), f), continuous_const.prod_mk continuous_id⟩
  have hπSιS : πS.comp ιS = ContinuousMap.id F := by ext f; rfl
  have hιSπS : ContinuousMap.Homotopy (ιS.comp πS) (ContinuousMap.id (southHemi (m + 1) × F)) :=
    prodIdHomotopy (southHemiContractible (m + 1))
  let secB : C(F, ↥B) :=
    ⟨fun f => ⟨((equatorBandPt m).1, f), ⟨(equatorBandPt m).2, trivial⟩⟩,
      (continuous_const.prod_mk continuous_id).subtype_mk _⟩
  let rMap : ∀ k : ℕ, SingCohomology ↥B k →ₗ[ZMod 2] SingCohomology (southHemi (m + 1) × F) k :=
    fun k => (cohomologyMap πS k).comp (cohomologyMap secB k)
  have hr : ∀ k : ℕ, (rMap k).comp (cohomologyMap jB k) = LinearMap.id := by
    intro k
    let eS := cohomologyEquivOfHomotopyEquiv hHI πS ιS
      (by rw [hπSιS]; exact ContinuousMap.Homotopy.refl _) hιSπS k
    ext x
    have hsec : (πS.comp jB).comp secB = ContinuousMap.id F := by ext f; rfl
    have h1 : cohomologyMap secB k (cohomologyMap jB k (eS (eS.symm x))) = eS.symm x := by
      change ((cohomologyMap secB k).comp ((cohomologyMap jB k).comp (cohomologyMap πS k)))
        (eS.symm x) = eS.symm x
      rw [← cohomologyMap_comp, ← cohomologyMap_comp, hsec, cohomologyMap_id]; rfl
    change eS (cohomologyMap secB k (cohomologyMap jB k x)) = x
    conv_lhs => rw [← eS.apply_symm_apply x]
    rw [h1, eS.apply_symm_apply]
  rcases relZeroAndSuccOfSplitInj hLES B rMap hr with ⟨hsub0, hsucc⟩
  constructor
  · rcases hex 0 with ⟨e0⟩
    exact e0.injective.subsingleton
  · intro r
    rcases hex (r + 1) with ⟨e1⟩
    rcases hsucc r with ⟨e2⟩
    let eS := cohomologyEquivOfHomotopyEquiv hHI πS ιS
      (by rw [hπSιS]; exact ContinuousMap.Homotopy.refl _) hιSπS r
    have hkerEq : LinearMap.ker (rMap r) = LinearMap.ker (cohomologyMap secB r) := by
      ext x
      simp only [LinearMap.mem_ker, rMap, LinearMap.comp_apply]
      exact ⟨fun h => eS.injective (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩
    let inclProd : C(Sphere m × F, ↥B) :=
      ⟨fun p => ⟨((equatorIncl m p.1).1, p.2), ⟨(equatorIncl m p.1).2, trivial⟩⟩,
        (((continuous_subtype_val.comp ((equatorIncl m).continuous.comp continuous_fst))).prod_mk
          continuous_snd).subtype_mk _⟩
    let retProd : C(↥B, Sphere m × F) :=
      ⟨fun b => (equatorRetract m ⟨b.1.1, b.2.1⟩, b.1.2),
        ((equatorRetract m).continuous.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prod_mk
          (continuous_snd.comp continuous_subtype_val)⟩
    have hri : retProd.comp inclProd = ContinuousMap.id (Sphere m × F) := by
      ext p i
      · exact congrArg (fun g : C(Sphere m, Sphere m) => (g p.1).1 i)
          (equatorRetract_comp_equatorIncl m)
      · rfl
    have hir : ContinuousMap.Homotopy (inclProd.comp retProd) (ContinuousMap.id ↥B) :=
      { toFun := fun tb =>
          let h := equatorHomotopy m (tb.1, ⟨tb.2.1.1, tb.2.2.1⟩)
          ⟨(h.1, tb.2.1.2), ⟨h.2, trivial⟩⟩
        continuous_toFun := by
          have h1 : Continuous (fun tb : unitInterval × ↥B =>
              (equatorHomotopy m (tb.1, ⟨tb.2.1.1, tb.2.2.1⟩)).1) :=
            continuous_subtype_val.comp ((equatorHomotopy m).continuous.comp
              (continuous_fst.prod_mk
                ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
          have h2 : Continuous (fun tb : unitInterval × ↥B => tb.2.1.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
          exact (h1.prod_mk h2).subtype_mk _
        map_zero_left := fun b => by
          apply Subtype.ext; apply Prod.ext
          · exact congrArg Subtype.val ((equatorHomotopy m).map_zero_left ⟨b.1.1, b.2.1⟩)
          · rfl
        map_one_left := fun b => by
          apply Subtype.ext; apply Prod.ext
          · exact congrArg Subtype.val ((equatorHomotopy m).map_one_left ⟨b.1.1, b.2.1⟩)
          · rfl }
    let eEq := cohomologyEquivOfHomotopyEquiv hHI inclProd retProd hir
      (by rw [hri]; exact ContinuousMap.Homotopy.refl _) r
    have hsecEq : inclProd.comp (ptIncl m F) = secB := by ext f <;> rfl
    let eKer : LinearMap.ker (cohomologyMap secB r) ≃ₗ[ZMod 2] prodKernel m F r :=
      { toFun := fun x => ⟨eEq x.1, by
          change cohomologyMap (ptIncl m F) r (cohomologyMap inclProd r x.1) = 0
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hsecEq]
          exact x.2⟩
        map_add' := fun x y => Subtype.ext (map_add eEq x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul eEq c x.1)
        invFun := fun y => ⟨eEq.symm y.1, by
          change cohomologyMap secB r (eEq.symm y.1) = 0
          rw [← hsecEq, cohomologyMap_comp, LinearMap.comp_apply]
          have hact : cohomologyMap inclProd r (eEq.symm y.1) = y.1 := eEq.apply_symm_apply y.1
          rw [hact]
          exact y.2⟩
        left_inv := fun x => Subtype.ext (eEq.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eEq.apply_symm_apply y.1) }
    exact ⟨e1.trans (e2.trans ((LinearEquiv.ofEq _ _ hkerEq).trans eKer))⟩

/-- Full computation of `prodKernel p F q` by induction on `p`. -/
theorem prodKernel_equiv (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) :
    ∀ (p : ℕ) (F : Type) [TopologicalSpace F] (q : ℕ),
      (q < p → Subsingleton (prodKernel p F q)) ∧
      (p ≤ q → Nonempty (prodKernel p F q ≃ₗ[ZMod 2] SingCohomology F (q - p))) := by
  intro p
  induction p with
  | zero =>
    intro F _ q
    exact ⟨fun h => absurd h (Nat.not_lt_zero q), fun _ => ⟨prodKernelZeroEquiv F q⟩⟩
  | succ m ih =>
    intro F _ q
    rcases prodKernel_succ_equiv hHI hLES hEXC m F with ⟨h0, hsucc⟩
    cases q with
    | zero =>
      exact ⟨fun _ => h0, fun h => by omega⟩
    | succ r =>
      rcases hsucc r with ⟨e⟩
      rcases ih F r with ⟨hvan, heq⟩
      constructor
      · intro hlt
        haveI := hvan (by omega)
        exact e.injective.subsingleton
      · intro hle
        rcases heq (by omega) with ⟨e'⟩
        have hsub : r - m = r + 1 - (m + 1) := by omega
        rw [← hsub]
        exact ⟨e.trans e'⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd
