import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.SimpCupI
import HopfInvariantOne.Impl.SteenrodSquares.Basic.Main
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Main
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic

/-!
# Fundamental Class Steenrod Squares and Cup Square in Simplicial Cohomology

Identifies `geomRealUnitCohom` of `Sq^m (ι_{m+1})` with the simplicial cohomology class
of `τ_{m+1} ⌣₁ τ_{m+1}`, and `geomRealUnitCohom` of `ι₂ ⌣ ι₂` with `τ₂ ⌣ τ₂`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.FundSq

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SteenrodSquares.CupI
open HopfInvariantOne.Impl.SteenrodSquares.Coboundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.SimpCupI

noncomputable section

/-- `α ⌣₁ α` is a cocycle whenever `α` is a cocycle of degree `m + 1`. -/
lemma simpCupI_one_self_cocycle (S : SimpSet) (m : ℕ)
    (α : SimpCochain S (m + 1)) (hα : simpCoboundary S (m + 1) α = 0) :
    simpCoboundary S (2 * m + 1) (simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)
      (simpCupI S 1 (m + 1) (m + 1) α α)) = 0 := by
  rw [simpCoboundary_simpCast]
  have h := simpCupI_coboundary_one S (m + 1) (m + 1) (by omega) α α
  rw [hα, map_zero, LinearMap.zero_apply, map_zero, simpCast_zero, simpCast_zero,
      zero_add, zero_add] at h
  have hcancel : simpCup S (m + 1) (m + 1) α α +
      simpCast (by omega : (m + 1) + (m + 1) = (m + 1) + (m + 1))
        (simpCup S (m + 1) (m + 1) α α) = 0 := by
    ext σ; change simpCup S (m + 1) (m + 1) α α σ + simpCup S (m + 1) (m + 1) α α σ = 0
    exact CharTwo.add_self_eq_zero _
  rw [hcancel] at h
  have h' : simpCoboundary S ((m + 1) + (m + 1) - 1) (simpCupI S 1 (m + 1) (m + 1) α α) = 0 := by
    have := congrArg (simpCast (by omega : (m + 1) + (m + 1) = (m + 1) + (m + 1) - 1 + 1)) h
    simpa only [simpCast_comp, simpCast_zero] using this
  rw [h', simpCast_zero]

/-- Adding a coboundary `dγ` to a cocycle `α` changes `α ⌣₁ α` by an explicit coboundary. -/
lemma simpCupI_one_sq_add_coboundary (S : SimpSet) (m : ℕ)
    (α : SimpCochain S (m + 1)) (hα : simpCoboundary S (m + 1) α = 0)
    (γ : SimpCochain S m) :
    ∃ η : SimpCochain S (2 * m),
      simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)
        (simpCupI S 1 (m + 1) (m + 1) (α + simpCoboundary S m γ) (α + simpCoboundary S m γ)) +
      simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)
        (simpCupI S 1 (m + 1) (m + 1) α α) =
      simpCoboundary S (2 * m) η := by
  let dγ := simpCoboundary S m γ
  have hddγ : simpCoboundary S (m + 1) dγ = 0 :=
    LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S m) γ
  let t1 : SimpCochain S (2 * m) :=
    simpCast (by omega : (m + 1) + m - 1 = 2 * m) (simpCupI S 1 (m + 1) m α γ)
  let t2 : SimpCochain S (2 * m) :=
    simpCast (by omega : m + (m + 1) - 1 = 2 * m) (simpCupI S 1 m (m + 1) γ α)
  let t3 : SimpCochain S (2 * m) :=
    simpCast (by omega : m + (m + 1) - 1 = 2 * m) (simpCupI S 1 m (m + 1) γ dγ)
  let t4 : SimpCochain S (2 * m) :=
    simpCast (by omega : m + m = 2 * m) (simpCup S m m γ γ)
  refine ⟨t1 + t2 + t3 + t4, ?_⟩
  have h1 := simpCupI_coboundary_one S (m + 1) m (by omega) α γ
  rw [hα, map_zero, LinearMap.zero_apply, simpCast_zero, zero_add] at h1
  have h2 := simpCupI_coboundary_one S m (m + 1) (by omega) γ α
  rw [hα, map_zero, simpCast_zero, add_zero] at h2
  have h3 := simpCupI_coboundary_one S m (m + 1) (by omega) γ dγ
  rw [hddγ, map_zero, simpCast_zero, add_zero] at h3
  have h4 := (simpSkelFiltDGA (SimpMap.mk (fun _ x => x) (fun _ _ => rfl) : SimpMap S S)).d_mul m m γ γ
  have ht1 : simpCoboundary S (2 * m) t1 =
      simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1) (simpCupI S 1 (m + 1) (m + 1) α dγ) +
      simpCast (by omega : (m + 1) + m = 2 * m + 1) (simpCup S (m + 1) m α γ) +
      simpCast (by omega : m + (m + 1) = 2 * m + 1) (simpCup S m (m + 1) γ α) := by
    dsimp only [t1]; rw [simpCoboundary_simpCast]
    have := congrArg (simpCast (by omega : (m + 1) + m = 2 * m + 1)) h1
    simpa only [simpCast_comp, simpCast_add] using this
  have ht2 : simpCoboundary S (2 * m) t2 =
      simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1) (simpCupI S 1 (m + 1) (m + 1) dγ α) +
      simpCast (by omega : m + (m + 1) = 2 * m + 1) (simpCup S m (m + 1) γ α) +
      simpCast (by omega : (m + 1) + m = 2 * m + 1) (simpCup S (m + 1) m α γ) := by
    dsimp only [t2]; rw [simpCoboundary_simpCast]
    have := congrArg (simpCast (by omega : m + (m + 1) = 2 * m + 1)) h2
    simpa only [simpCast_comp, simpCast_add] using this
  have ht3 : simpCoboundary S (2 * m) t3 =
      simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1) (simpCupI S 1 (m + 1) (m + 1) dγ dγ) +
      simpCast (by omega : m + (m + 1) = 2 * m + 1) (simpCup S m (m + 1) γ dγ) +
      simpCast (by omega : (m + 1) + m = 2 * m + 1) (simpCup S (m + 1) m dγ γ) := by
    dsimp only [t3]; rw [simpCoboundary_simpCast]
    have := congrArg (simpCast (by omega : m + (m + 1) = 2 * m + 1)) h3
    simpa only [simpCast_comp, simpCast_add] using this
  have ht4 : simpCoboundary S (2 * m) t4 =
      simpCast (by omega : (m + 1) + m = 2 * m + 1) (simpCup S (m + 1) m dγ γ) +
      simpCast (by omega : m + (m + 1) = 2 * m + 1) (simpCup S m (m + 1) γ dγ) := by
    dsimp only [t4]; rw [simpCoboundary_simpCast]
    have hd4 : simpCoboundary S (m + m) (simpCup S m m γ γ) =
        simpCast (by omega : (m + 1) + m = (m + m) + 1) (simpCup S (m + 1) m dγ γ) +
        simpCast (by omega : m + (m + 1) = (m + m) + 1) (simpCup S m (m + 1) γ dγ) := h4
    rw [hd4, simpCast_add, simpCast_comp, simpCast_comp]
  rw [map_add (simpCoboundary S (2 * m)), map_add (simpCoboundary S (2 * m)),
      map_add (simpCoboundary S (2 * m)), ht1, ht2, ht3, ht4]
  simp only [map_add, LinearMap.add_apply, simpCast_add]
  ext σ
  simp only [Pi.add_apply]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- Every `SteenrodSquareOperations` satisfying `SteenrodSquaresAxioms` agrees with `cupI`. -/
lemma sqAgreesWithCupI_of_axioms (S : SteenrodSquareOperations)
    (hS : SteenrodSquaresAxioms S) :
    SqAgreesWithCupI cupICoboundaryBundle S := by
  obtain ⟨S₀, hbasic, hS₀⟩ :=
    HopfInvariantOne.Impl.SteenrodSquares.Basic.basic_steenrodSquares
      cupIBasicBundle cupICoboundaryBundle
  have hax₀ : SteenrodSquaresAxioms S₀ :=
    SteenrodSquaresAxioms.mk' hbasic
      (HopfInvariantOne.Impl.SteenrodSquares.Cartan.cartan_formula
        cupIBasicBundle cupICoboundaryBundle S₀ hS₀)
      (HopfInvariantOne.Impl.SteenrodSquares.Adem.adem_relations
        cupIBasicBundle cupICoboundaryBundle S₀ hS₀)
  have hEq : S = S₀ := steenrodSquaresUnique S S₀ hS hax₀
  rw [hEq]
  exact hS₀

private lemma cohomologyCast_toCohomologyClass_gen {X : Type} [TopologicalSpace X]
    {a b : ℕ} (h : a = b) (c : LinearMap.ker (coboundary X a)) :
    cohomologyCast h (toCohomologyClass a c) =
      toCohomologyClass b ⟨cochainCast h c.1, by subst h; exact c.2⟩ := by
  subst h; rfl

private lemma cupI_idx_eq {X : Type} [TopologicalSpace X] {i₁ i₂ p q n : ℕ}
    (hi : i₁ = i₂) (h1 : p + q - i₁ = n) (h2 : p + q - i₂ = n)
    (α : SingCochain X p) (β : SingCochain X q) :
    cochainCast h1 (cupI i₁ p q α β) = cochainCast h2 (cupI i₂ p q α β) := by
  subst hi; rfl

private lemma cochainCast_comp_eq {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCochain X a) :
    cochainCast h2 (cochainCast h1 u) = cochainCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

/-- `geomRealUnitCohom` sends `Sq^m (ι_{m+1})` to the simplicial class of `τ_{m+1} ⌣₁ τ_{m+1}`. -/
lemma geomRealUnitCohom_sq_one_fund (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (m : ℕ) :
    geomRealUnitCohom (emSimpSet (m + 1)) (2 * m + 1)
      (cohomologyCast (by omega : (m + 1) + m = 2 * m + 1) (S.sq m (m + 1) (ι.ι (m + 1)))) =
      simpToCohomologyClass (emSimpSet (m + 1)) (2 * m + 1)
        ⟨simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)
          (simpCupI (emSimpSet (m + 1)) 1 (m + 1) (m + 1)
            (emFundSimpCocycle (m + 1)).1 (emFundSimpCocycle (m + 1)).1),
         simpCupI_one_self_cocycle (emSimpSet (m + 1)) m
           (emFundSimpCocycle (m + 1)).1 (emFundSimpCocycle (m + 1)).2⟩ := by
  have hAg := sqAgreesWithCupI_of_axioms S hS
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (ι.ι (m + 1))
  change toCohomologyClass (m + 1) α = ι.ι (m + 1) at hα
  rw [← hα, hAg.2 m (m + 1) (by omega) α]
  have hpull : geomRealUnitCohom (emSimpSet (m + 1)) (m + 1) (toCohomologyClass (m + 1) α) =
      emFundSimpClass (m + 1) := by
    rw [hα]; exact ι.hι (m + 1)
  let α_simp : LinearMap.ker (simpCoboundary (emSimpSet (m + 1)) (m + 1)) :=
    ⟨simpCochainPullback (geomRealUnit (emSimpSet (m + 1))) (m + 1) α.1, by
      rw [LinearMap.mem_ker, simpCoboundary_pullback]
      have h0 : simpCoboundary (singSimpSet (emSpace (m + 1))) (m + 1) α.1 = 0 := α.2
      rw [h0, map_zero]⟩
  have hdiff : simpToCohomologyClass (emSimpSet (m + 1)) (m + 1) α_simp =
      simpToCohomologyClass (emSimpSet (m + 1)) (m + 1) (emFundSimpCocycle (m + 1)) := hpull
  have hcob : α_simp - emFundSimpCocycle (m + 1) ∈
      LinearMap.range (simpCoboundaryToKer (emSimpSet (m + 1)) m) :=
    (Submodule.Quotient.eq _).mp hdiff
  rcases hcob with ⟨γ, hγ⟩
  have hα_eq : α_simp.1 = (emFundSimpCocycle (m + 1)).1 + simpCoboundary (emSimpSet (m + 1)) m γ := by
    have hsub := congrArg Subtype.val hγ
    change simpCoboundary (emSimpSet (m + 1)) m γ = α_simp.1 - (emFundSimpCocycle (m + 1)).1 at hsub
    ext σ
    have := congrFun hsub σ
    simp only [Pi.sub_apply] at this
    calc α_simp.1 σ = (emFundSimpCocycle (m + 1)).1 σ + (α_simp.1 σ - (emFundSimpCocycle (m + 1)).1 σ) := by ring
      _ = (emFundSimpCocycle (m + 1)).1 σ + simpCoboundary (emSimpSet (m + 1)) m γ σ := by rw [this]
  have hLHS : geomRealUnitCohom (emSimpSet (m + 1)) (2 * m + 1)
      (cohomologyCast (by omega : (m + 1) + m = 2 * m + 1)
        (toCohomologyClass ((m + 1) + m) (cupISqCocycle cupICoboundaryBundle (m + 1) m (by omega) α))) =
      simpToCohomologyClass (emSimpSet (m + 1)) (2 * m + 1)
        ⟨simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)
          (simpCupI (emSimpSet (m + 1)) 1 (m + 1) (m + 1) α_simp.1 α_simp.1),
         simpCupI_one_self_cocycle (emSimpSet (m + 1)) m α_simp.1 α_simp.2⟩ := by
    rw [cohomologyCast_toCohomologyClass_gen]
    apply congrArg (simpToCohomologyClass (emSimpSet (m + 1)) (2 * m + 1))
    apply Subtype.ext; ext σ
    change cochainCast (by omega : (m + 1) + m = 2 * m + 1)
        (cochainCast (by omega : (m + 1) + (m + 1) - ((m + 1) - m) = (m + 1) + m)
          (cupI ((m + 1) - m) (m + 1) (m + 1) α.1 α.1))
        ((geomRealUnit (emSimpSet (m + 1))).toFun (2 * m + 1) σ) =
      simpCast (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)
        (simpCupI (emSimpSet (m + 1)) 1 (m + 1) (m + 1) α_simp.1 α_simp.1) σ
    rw [cochainCast_comp_eq, cupI_idx_eq (by omega : (m + 1) - m = 1) _
        (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)]
    rw [simpCast_apply, cochainCast_apply_toTop]
    have hnat := (geomRealUnit (emSimpSet (m + 1))).naturality
      (eqToHom (congrArg SimplexCategory.mk (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1))) σ
    rw [show ((geomRealUnit (emSimpSet (m + 1))).toFun (2 * m + 1) σ).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk
          (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1)))) =
      (geomRealUnit (emSimpSet (m + 1))).toFun ((m + 1) + (m + 1) - 1)
        ((emSimpSet (m + 1)).map (eqToHom (congrArg SimplexCategory.mk
          (by omega : (m + 1) + (m + 1) - 1 = 2 * m + 1))) σ) from hnat.symm]
    exact congrFun (simpCupI_geomRealUnit (emSimpSet (m + 1)) 1 (m + 1) (m + 1) α.1 α.1) _
  rw [hLHS]
  apply (Submodule.Quotient.eq _).mpr
  obtain ⟨η, hη⟩ := simpCupI_one_sq_add_coboundary (emSimpSet (m + 1)) m
    (emFundSimpCocycle (m + 1)).1 (emFundSimpCocycle (m + 1)).2 γ
  refine ⟨η, ?_⟩
  apply Subtype.ext
  change simpCoboundary (emSimpSet (m + 1)) (2 * m) η = _
  rw [← hη, ← hα_eq]
  ext σ; simp only [Pi.add_apply, Submodule.coe_sub, Pi.sub_apply]
  exact (CharTwo.sub_eq_add _ _).symm

private lemma simpCup_em2_cocycle (c : LinearMap.ker (simpCoboundary (emSimpSet 2) 2)) :
    simpCoboundary (emSimpSet 2) 4 (simpCup (emSimpSet 2) 2 2 c.1 c.1) = 0 := by
  have h := (simpSkelFiltDGA (SimpMap.mk (fun _ x => x) (fun _ _ => rfl) :
      SimpMap (emSimpSet 2) (emSimpSet 2))).d_mul 2 2 c.1 c.1
  change simpCoboundary (emSimpSet 2) 4 (simpCup (emSimpSet 2) 2 2 c.1 c.1) =
    simpCup (emSimpSet 2) 3 2 (simpCoboundary (emSimpSet 2) 2 c.1) c.1 +
    simpCup (emSimpSet 2) 2 3 c.1 (simpCoboundary (emSimpSet 2) 2 c.1) at h
  rw [h, c.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- `geomRealUnitCohom` sends `ι₂ ⌣ ι₂` to the simplicial class of `τ₂ ⌣ τ₂`. -/
lemma geomRealUnitCohom_cup_self_fund2 (ι : EMFundClasses) :
    geomRealUnitCohom (emSimpSet 2) 4 (cupProduct 2 2 (ι.ι 2) (ι.ι 2)) =
      simpToCohomologyClass (emSimpSet 2) 4
        ⟨simpCup (emSimpSet 2) 2 2 (emFundSimpCocycle 2).1 (emFundSimpCocycle 2).1,
         simpCup_em2_cocycle (emFundSimpCocycle 2)⟩ := by
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (ι.ι 2)
  change toCohomologyClass 2 α = ι.ι 2 at hα
  let α_simp : LinearMap.ker (simpCoboundary (emSimpSet 2) 2) :=
    ⟨simpCochainPullback (geomRealUnit (emSimpSet 2)) 2 α.1, by
      rw [LinearMap.mem_ker, simpCoboundary_pullback]
      have h0 : simpCoboundary (singSimpSet (emSpace 2)) 2 α.1 = 0 := α.2
      rw [h0, map_zero]⟩
  have hcob : α_simp - emFundSimpCocycle 2 ∈
      LinearMap.range (simpCoboundaryToKer (emSimpSet 2) 1) := by
    apply (Submodule.Quotient.eq _).mp
    change geomRealUnitCohom (emSimpSet 2) 2 (toCohomologyClass 2 α) = emFundSimpClass 2
    rw [hα]; exact ι.hι 2
  rcases hcob with ⟨γ, hγ⟩
  have hα_eq : α_simp.1 = (emFundSimpCocycle 2).1 + simpCoboundary (emSimpSet 2) 1 γ := by
    have hsub := congrArg Subtype.val hγ
    change simpCoboundary (emSimpSet 2) 1 γ = α_simp.1 - (emFundSimpCocycle 2).1 at hsub
    ext σ; have := congrFun hsub σ; simp only [Pi.sub_apply] at this
    calc α_simp.1 σ = (emFundSimpCocycle 2).1 σ + (α_simp.1 σ - (emFundSimpCocycle 2).1 σ) := by ring
      _ = (emFundSimpCocycle 2).1 σ + simpCoboundary (emSimpSet 2) 1 γ σ := by rw [this]
  have hLHS : geomRealUnitCohom (emSimpSet 2) 4 (cupProduct 2 2 (ι.ι 2) (ι.ι 2)) =
      simpToCohomologyClass (emSimpSet 2) 4
        ⟨simpCup (emSimpSet 2) 2 2 α_simp.1 α_simp.1, simpCup_em2_cocycle α_simp⟩ := by
    rw [← hα]
    apply congrArg (simpToCohomologyClass (emSimpSet 2) 4)
    apply Subtype.ext
    have h0 := simpCupI_geomRealUnit (emSimpSet 2) 0 2 2 α.1 α.1
    rw [cupIBasicBundle.aw 2 2 α.1 α.1, simpCupI_zero] at h0
    exact h0
  rw [hLHS]
  apply (Submodule.Quotient.eq _).mpr
  let z2 := (emFundSimpCocycle 2).1
  let dγ := simpCoboundary (emSimpSet 2) 1 γ
  have hddγ : simpCoboundary (emSimpSet 2) 2 dγ = 0 :=
    LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emSimpSet 2) 1) γ
  let idDGA := simpSkelFiltDGA (SimpMap.mk (fun _ x => x) (fun _ _ => rfl) :
    SimpMap (emSimpSet 2) (emSimpSet 2))
  let η : SimpCochain (emSimpSet 2) 3 :=
    simpCup (emSimpSet 2) 1 2 γ z2 +
    simpCast (by omega : 2 + 1 = 3) (simpCup (emSimpSet 2) 2 1 z2 γ) +
    simpCup (emSimpSet 2) 1 2 γ dγ
  refine ⟨η, ?_⟩
  apply Subtype.ext
  change simpCoboundary (emSimpSet 2) 3 η = simpCup (emSimpSet 2) 2 2 α_simp.1 α_simp.1 - simpCup (emSimpSet 2) 2 2 z2 z2
  have hd1 := idDGA.d_mul 1 2 γ z2
  have hd2 := idDGA.d_mul 2 1 z2 γ
  have hd3 := idDGA.d_mul 1 2 γ dγ
  change simpCoboundary (emSimpSet 2) 3 (simpCup (emSimpSet 2) 1 2 γ z2) =
    simpCup (emSimpSet 2) 2 2 dγ z2 +
    simpCup (emSimpSet 2) 1 3 γ (simpCoboundary (emSimpSet 2) 2 z2) at hd1
  change simpCoboundary (emSimpSet 2) 3 (simpCup (emSimpSet 2) 2 1 z2 γ) =
    simpCup (emSimpSet 2) 3 1 (simpCoboundary (emSimpSet 2) 2 z2) γ +
    simpCup (emSimpSet 2) 2 2 z2 dγ at hd2
  change simpCoboundary (emSimpSet 2) 3 (simpCup (emSimpSet 2) 1 2 γ dγ) =
    simpCup (emSimpSet 2) 2 2 dγ dγ +
    simpCup (emSimpSet 2) 1 3 γ (simpCoboundary (emSimpSet 2) 2 dγ) at hd3
  rw [(emFundSimpCocycle 2).2, map_zero] at hd1
  rw [(emFundSimpCocycle 2).2, map_zero, LinearMap.zero_apply] at hd2
  rw [hddγ, map_zero] at hd3
  dsimp only [η]
  rw [map_add, map_add, simpCoboundary_simpCast, hd1, hd2, hd3, hα_eq]
  simp only [map_add, LinearMap.add_apply, simpCast_add, simpCast_zero, add_zero, zero_add]
  ext σ
  simp only [Pi.add_apply, Pi.sub_apply]
  change simpCup (emSimpSet 2) 2 2 dγ z2 σ + simpCup (emSimpSet 2) 2 2 z2 dγ σ +
    simpCup (emSimpSet 2) 2 2 dγ dγ σ =
    (simpCup (emSimpSet 2) 2 2 z2 z2 σ + simpCup (emSimpSet 2) 2 2 dγ z2 σ) +
    (simpCup (emSimpSet 2) 2 2 z2 dγ σ + simpCup (emSimpSet 2) 2 2 dγ dγ σ) -
    simpCup (emSimpSet 2) 2 2 z2 z2 σ
  ring

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.FundSq
