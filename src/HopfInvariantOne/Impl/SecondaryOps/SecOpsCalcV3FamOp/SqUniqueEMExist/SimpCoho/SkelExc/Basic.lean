import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.SigmaCoho
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.SkelRetract

/-!
# Skeletal Relative Cohomology Excision Product Isomorphism on `|S|`

Proves `skelRelProdIso : SkelRelProdIsoStatement`:
for every simplicial set `S` and all `k, m : ℕ`, the pullback
`skelRelPullback S k m : H^m(Sk_{k+1} |S|, Sk_k |S|; ℤ₂) → ∏_{x ∈ NonDeg S k} H^m(Δ^k, ∂Δ^k; ℤ₂)`
is bijective.

## Proof structure
Combine the thickening isomorphism (`thickenMap`) for `(Sk_{k+1} |S|, Sk_k |S|) ↪ (Sk_{k+1} |S|, skelCollar S k)`,
excision of `Sk_k |S|`, the homeomorphism `skelExcisedHomeo S k` onto the disjoint union of
punctured `k`-cells, disjoint-union additivity (`relCohomologySigma_bijective`), and the
cellwise excision and thickening isomorphisms on `(Δ^k, cellCollar k)` and `(Δ^k, ∂Δ^k)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

private lemma thickenMap_bijective_of_deformRetract {X : Type} [TopologicalSpace X]
    {A B : Set X} (hDR : IsDeformRetract A B) (hAB : A ⊆ B) (m : ℕ) :
    Function.Bijective (thickenMap (X := X) hAB m) := by
  have hCB : CohoInclBijective A B :=
    CohoInclBijective.of_deformRetract hDR HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  have hsub0 : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b :=
    relCohomology_subOf_eq hCB HopfInvariantOne.Impl.Cohomology.PairLES.bundle 0
  have hsubS : ∀ (n : ℕ) (a b : RelSingCohomology ↥B (subOf A B) (n + 1)), a = b :=
    fun n => relCohomology_subOf_eq hCB HopfInvariantOne.Impl.Cohomology.PairLES.bundle (n + 1)
  exact ⟨thickenMap_injective hAB hsub0 hsubS m, thickenMap_surjective hAB hsub0 hsubS m⟩

/-- Pulling back along characteristic maps of non-degenerate `k`-simplices gives a bijection
`H^m(skel S (k+1), skelSub S k; ℤ₂) ≃ ∏_{x : NonDeg S k} H^m(Δ^k, ∂Δ^k; ℤ₂)`. -/
theorem skelRelProdIso : SkelRelProdIsoStatement := by
  intro S k m
  let X := ↥(skel S (k + 1))
  let U : Set X := skelSub S k
  let B : Set X := skelCollar S k
  let hUB : U ⊆ B := skelSub_subset_skelCollar S k
  let hbdCol : stdSimplexBdry k ⊆ cellCollar k := stdSimplexBdry_subset_cellCollar k
  -- 1. Thickening on (X, U) ↪ (X, B)
  let thX : RelSingCohomology X B m → RelSingCohomology X U m := thickenMap hUB m
  have hthX : Function.Bijective thX :=
    thickenMap_bijective_of_deformRetract (isDeformRetract_skelCollar S k) hUB m
  -- 2. Excision of U from (X, B)
  let excX : RelSingCohomology X B m →
      RelSingCohomology ↥(Uᶜ : Set X) { p : ↥(Uᶜ : Set X) | (p : X) ∈ B } m :=
    relCohomologyMap (subtypeIncl (Uᶜ : Set X)) (fun _ hp => hp) m
  have hexcX : Function.Bijective excX :=
    HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision U B
      (closure_skelSub_subset_interior_skelCollar S k) m
  -- 3. Homeomorphism (Σ x, (∂Δ^k)ᶜ) ≃ₜ Uᶜ
  let A_cell : Set ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) :=
    { t | t.1 ∈ cellCollar k }
  let homeoX : RelSingCohomology ↥(Uᶜ : Set X) { p : ↥(Uᶜ : Set X) | (p : X) ∈ B } m →
      RelSingCohomology (Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)))
        { p | p.2 ∈ A_cell } m :=
    relCohomologyMap (skelExcisedHomeo S k : C(_, _))
      (fun p hp => (skelExcisedHomeo_mem_collar_iff S k p).mpr hp) m
  have hhomeoX : Function.Bijective homeoX :=
    relCohomologyMap_bijective_of_homeomorph (skelExcisedHomeo S k)
      (skelExcisedHomeo_mem_collar_iff S k) m
  -- 4. Disjoint-union additivity
  let sigX := relCohomologySigma (fun _ : NonDeg S k => A_cell) m
  have hsigX : Function.Bijective sigX := relCohomologySigma_bijective _ m
  -- 5. Cellwise excision and thickening
  let excCell : RelSingCohomology (StdSimplex k) (cellCollar k) m →
      RelSingCohomology ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) A_cell m :=
    relCohomologyMap (subtypeIncl ((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) (fun _ ht => ht) m
  have hexcCell : Function.Bijective excCell :=
    HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision (stdSimplexBdry k) (cellCollar k)
      (closure_stdSimplexBdry_subset_interior_cellCollar k) m
  let thCell : RelSingCohomology (StdSimplex k) (cellCollar k) m →
      RelSingCohomology (StdSimplex k) (stdSimplexBdry k) m :=
    thickenMap hbdCol m
  have hthCell : Function.Bijective thCell :=
    thickenMap_bijective_of_deformRetract (isDeformRetract_cellCollar k) hbdCol m
  -- 6. Pullback along characteristic maps at the collar level
  let fCol : RelSingCohomology X B m →
      (NonDeg S k → RelSingCohomology (StdSimplex k) (cellCollar k) m) :=
    fun c x => relCohomologyMap (charMapInSkel S k x.1)
      (fun t ht => (charMapInSkel_mem_skelCollar_iff S x t).mpr ht) m c
  -- 7. Commutativity: (fun g x => excCell (g x)) ∘ fCol = sigX ∘ homeoX ∘ excX
  have hcomm1 : (fun g : NonDeg S k → RelSingCohomology (StdSimplex k) (cellCollar k) m =>
      fun x => excCell (g x)) ∘ fCol = sigX ∘ homeoX ∘ excX := by
    funext c x
    dsimp only [Function.comp_apply, fCol, excCell, sigX, homeoX, excX, relCohomologySigma,
      LinearMap.coe_mk, AddHom.coe_mk]
    let eHomeo : C((Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))), ↥Uᶜ) :=
      (skelExcisedHomeo S k : C(_, _))
    have h1 := relCohomologyMap_comp
      (charMapInSkel S k x.1) (fun t ht => (charMapInSkel_mem_skelCollar_iff S x t).mpr ht)
      (subtypeIncl (stdSimplexBdry k)ᶜ) (fun _ ht => ht) m c
    have h2 := relCohomologyMap_comp
      (subtypeIncl Uᶜ) (fun _ hp => hp)
      eHomeo (fun p hp => (skelExcisedHomeo_mem_collar_iff S k p).mpr hp) m c
    have h3 := relCohomologyMap_comp
      ((subtypeIncl Uᶜ).comp eHomeo)
      (fun p hp => (skelExcisedHomeo_mem_collar_iff S k p).mpr hp)
      (sigmaInl x) (fun _ ht => ht) m c
    have h4 : relCohomologyMap ((charMapInSkel S k x.1).comp (subtypeIncl (stdSimplexBdry k)ᶜ))
        (fun t ht => (charMapInSkel_mem_skelCollar_iff S x t.1).mpr ht) m c =
        relCohomologyMap (((subtypeIncl Uᶜ).comp eHomeo).comp (sigmaInl x))
        (fun t ht => (skelExcisedHomeo_mem_collar_iff S k ⟨x, t⟩).mpr ht) m c :=
      relCohomologyMap_congr (by ext t; rfl) _ _ m c
    exact h1.symm.trans (h4.trans (h3.trans (congrArg _ h2)))
  have hexccell_pi : Function.Bijective
      (fun g : NonDeg S k → RelSingCohomology (StdSimplex k) (cellCollar k) m =>
        fun x => excCell (g x)) := by
    constructor
    · intro g₁ g₂ h; funext x; exact hexcCell.1 (congrFun h x)
    · intro h
      refine ⟨fun x => Classical.choose (hexcCell.2 (h x)), ?_⟩
      funext x; exact Classical.choose_spec (hexcCell.2 (h x))
  have hfCol : Function.Bijective fCol := by
    have hcomp : Function.Bijective (sigX ∘ homeoX ∘ excX) :=
      hsigX.comp (hhomeoX.comp hexcX)
    rw [← hcomm1] at hcomp
    exact (Function.Bijective.of_comp_iff' hexccell_pi fCol).mp hcomp
  -- 8. Commutativity: skelRelPullback S k m ∘ thX = (fun g x => thCell (g x)) ∘ fCol
  have hcomm2 : (skelRelPullback S k m) ∘ thX =
      (fun g : NonDeg S k → RelSingCohomology (StdSimplex k) (cellCollar k) m =>
        fun x => thCell (g x)) ∘ fCol := by
    funext c x
    exact relCohomologyMap_thickenMap hbdCol hUB (charMapInSkel S k x.1)
      (charMapInSkel_mapsTo_bdry S k x.1)
      (fun t ht => (charMapInSkel_mem_skelCollar_iff S x t).mpr ht) m c
  have hthcell_pi : Function.Bijective
      (fun g : NonDeg S k → RelSingCohomology (StdSimplex k) (cellCollar k) m =>
        fun x => thCell (g x)) := by
    constructor
    · intro g₁ g₂ h; funext x; exact hthCell.1 (congrFun h x)
    · intro h
      refine ⟨fun x => Classical.choose (hthCell.2 (h x)), ?_⟩
      funext x; exact Classical.choose_spec (hthCell.2 (h x))
  have hcomp2 : Function.Bijective ((skelRelPullback S k m) ∘ thX) := by
    rw [hcomm2]
    exact hthcell_pi.comp hfCol
  exact (Function.Bijective.of_comp_iff (skelRelPullback S k m) hthX).mp hcomp2

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.Basic
