import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
import HopfInvariantOne.Impl.SteenrodSquares.Basic.Main
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Main
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.CupIRel
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.RelSqDef

/-!
# Relative Steenrod squares and commutation with `pairConnectingMap` (`M10M_STEP23_EM16_KUDO_REL_SQ`)

Proves commutation of the cup-`i` relative Steenrod squares `relSq` with the pair connecting
homomorphism `pairConnectingMap X A q : H^q(A; ℤ₂) → H^{q+1}(X, A; ℤ₂)` for any
`SteenrodSquareOperations` satisfying `SteenrodSquaresAxioms` (using `steenrodSquaresUnique`),
and assembles `relSteenrodSquaresConnecting`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Impl.SteenrodSquares.CupI
open HopfInvariantOne.Impl.SteenrodSquares.Coboundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.CupIRel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.RelSqDef

/-- Every `SteenrodSquareOperations` satisfying `SteenrodSquaresAxioms` agrees with the
explicit `cupI` construction (by Steenrod–Epstein uniqueness `steenrodSquaresUnique`). -/
private lemma sqAgreesWithCupI_of_axioms (S : SteenrodSquareOperations)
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

/-- Evaluating `pairConnectingMap` on any cocycle `ψ` using an arbitrary cochain lift `β` on `X`. -/
private lemma pairConnectingMap_eq_of_lift (X : Type) [TopologicalSpace X] (A : Set X)
    (n : ℕ) (ψ : LinearMap.ker (coboundary A n)) (β : SingCochain X n)
    (hβ : cochainPullback (subtypeIncl A) n β = ψ.1)
    (hrel : coboundary X n β ∈ RelSingCochain X A (n + 1))
    (hcocyc : relCoboundary X A (n + 1) ⟨coboundary X n β, hrel⟩ = 0) :
    pairConnectingMap X A n (toCohomologyClass n ψ) =
      Submodule.Quotient.mk (⟨⟨coboundary X n β, hrel⟩, hcocyc⟩ :
        LinearMap.ker (relCoboundary X A (n + 1))) := by
  have hmk : pairConnectingMap X A n (toCohomologyClass n ψ) =
      Submodule.Quotient.mk (pairConnectingCocycle X A n ψ) := by
    cases n <;> rfl
  rw [hmk, Submodule.Quotient.eq]
  have hdiff : pairExtendCochain X A n ψ.1 - β ∈ RelSingCochain X A n := by
    rw [mem_relSingCochain_iff_pullback_eq_zero', map_sub, pullback_pairExtendCochain, hβ, sub_self]
  refine ⟨⟨pairExtendCochain X A n ψ.1 - β, hdiff⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  change coboundary X n (pairExtendCochain X A n ψ.1 - β) =
    coboundary X n (pairExtendCochain X A n ψ.1) - coboundary X n β
  rw [map_sub]

/-- Commutation of `relSq` with `pairConnectingMap`. -/
private lemma relSq_pairConnectingMap (S : SteenrodSquareOperations)
    (hS : SteenrodSquaresAxioms S)
    (k : ℕ) {X : Type} [TopologicalSpace X] (A : Set X)
    (q : ℕ) (x : SingCohomology A q) :
    relSq k A (q + 1) (pairConnectingMap X A q x) =
      relCohomologyCast (by omega : (q + k) + 1 = (q + 1) + k)
        (pairConnectingMap X A (q + k) (S.sq k q x)) := by
  have hAg := sqAgreesWithCupI_of_axioms S hS
  by_cases hgt : q + 1 < k
  · have hS0 : S.sq k q x = 0 := hAg.1 k q (by omega) x
    rw [hS0, map_zero, relCohomologyCast_zero, relSq_succ_of_gt k A q hgt]
  · have hkle : k ≤ q + 1 := by omega
    have hx_rep : ∃ ψ : LinearMap.ker (coboundary A q), x = toCohomologyClass q ψ := by
      cases q with
      | zero => exact ⟨x, rfl⟩
      | succ m =>
        induction x using Submodule.Quotient.induction_on with
        | _ ψ => exact ⟨ψ, rfl⟩
    rcases hx_rep with ⟨ψ, rfl⟩
    set φ : SingCochain X q := pairExtendCochain X A q ψ.1 with hφ_def
    have hδφ_rel : coboundary X q φ ∈ RelSingCochain X A (q + 1) :=
      (pairConnectingCocycle X A q ψ).1.2
    have hconn : pairConnectingMap X A q (toCohomologyClass q ψ) =
        Submodule.Quotient.mk (pairConnectingCocycle X A q ψ) := by
      cases q <;> rfl
    have hdeg : (q + k) + 1 = (q + 1) + k := by omega
    rw [hconn, relSq_succ_mk, dif_pos hkle, toRelClass_eq_cast_mk A hdeg]
    congr 1
    set z : LinearMap.ker (relCoboundary X A ((q + k) + 1)) :=
      ⟨⟨cochainCast hdeg.symm
          (relCupISqCocycle A (q + 1) k hkle (pairConnectingCocycle X A q ψ)).1.1,
        cochainCast_mem_rel hdeg.symm
          (relCupISqCocycle A (q + 1) k hkle (pairConnectingCocycle X A q ψ)).1.2⟩, by
        apply Subtype.ext
        have hz : coboundary X ((q + 1) + k)
            (relCupISqCocycle A (q + 1) k hkle (pairConnectingCocycle X A q ψ)).1.1 = 0 :=
          congrArg Subtype.val
            (relCupISqCocycle A (q + 1) k hkle (pairConnectingCocycle X A q ψ)).2
        change coboundary X ((q + k) + 1) (cochainCast hdeg.symm _) = 0
        rw [coboundary_cochainCast, hz, map_zero]⟩
    change Submodule.Quotient.mk z = pairConnectingMap X A (q + k) (S.sq k q (toCohomologyClass q ψ))
    by_cases hkeq : k = q + 1
    · -- Case `k = q + 1`: RHS = 0, LHS = [δφ ⌣_0 δφ] = [δ(φ ⌣_0 δφ)] = 0
      have hS0 : S.sq k q (toCohomologyClass q ψ) = 0 := hAg.1 k q (by omega) _
      have hrhs : pairConnectingMap X A (q + k) (S.sq k q (toCohomologyClass q ψ)) = 0 := by
        rw [hS0, map_zero]
      rw [hrhs, Submodule.Quotient.mk_eq_zero]
      let γ : SingCochain X (q + k) :=
        cochainCast (by omega : q + (q + 1) - 0 = q + k) (cupI 0 q (q + 1) φ (coboundary X q φ))
      have hγ : γ ∈ RelSingCochain X A (q + k) :=
        cochainCast_mem_rel _ (cupI_mem_rel_right 0 q (q + 1) φ (coboundary X q φ) hδφ_rel)
      refine ⟨⟨γ, hγ⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change coboundary X (q + k) γ =
        cochainCast hdeg.symm (cochainCast (cupISqDeg hkle)
          (cupI ((q + 1) - k) (q + 1) (q + 1) (coboundary X q φ) (coboundary X q φ)))
      have hi0 : (q + 1) - k = 0 := by omega
      rw [cochainCast_trans, coboundary_cochainCast]
      have h0 := cupI_zero_coboundary_self q φ
      have h0' := congrArg (cochainCast (by omega : (q + 1) + (q + 1) - 0 = (q + k) + 1)) h0
      rw [cochainCast_trans] at h0'
      exact h0'.symm.trans (cochainCast_cupI_congr hi0.symm _ _ _ _)
    · -- Case `k ≤ q`: use `i = q - k` and `cupI_succ_coboundary_self`
      have hkq : k ≤ q := by omega
      have hSsq : S.sq k q (toCohomologyClass q ψ) =
          toCohomologyClass (q + k) (cupISqCocycle cupICoboundaryBundle q k hkq ψ) :=
        hAg.2 k q hkq ψ
      rw [hSsq]
      set ψsq : LinearMap.ker (coboundary A (q + k)) := cupISqCocycle cupICoboundaryBundle q k hkq ψ
      set i := q - k with hi_def
      let β : SingCochain X (q + k) := cochainCast (cupISqDeg hkq) (cupI i q q φ φ)
      have hβ_pull : cochainPullback (subtypeIncl A) (q + k) β = ψsq.1 := by
        change cochainPullback (subtypeIncl A) (q + k) (cochainCast (cupISqDeg hkq) (cupI i q q φ φ)) =
          cochainCast (cupISqDeg hkq) (cupI i q q ψ.1 ψ.1)
        rw [cochainPullback_cochainCast, ← cupIBasicBundle.natural, pullback_pairExtendCochain]
      have hβ_rel : coboundary X (q + k) β ∈ RelSingCochain X A ((q + k) + 1) := by
        rw [mem_relSingCochain_iff_pullback_eq_zero', ← coboundary_pullback, hβ_pull]
        exact ψsq.2
      have hβ_cocyc : relCoboundary X A ((q + k) + 1) ⟨coboundary X (q + k) β, hβ_rel⟩ = 0 := by
        apply Subtype.ext; exact coboundary_coboundary_zero (q + k) β
      rw [pairConnectingMap_eq_of_lift X A (q + k) ψsq β hβ_pull hβ_rel hβ_cocyc,
        Submodule.Quotient.eq]
      let γ : SingCochain X (q + k) :=
        cochainCast (by omega : q + (q + 1) - (i + 1) = q + k)
          (cupI (i + 1) q (q + 1) φ (coboundary X q φ))
      have hγ : γ ∈ RelSingCochain X A (q + k) :=
        cochainCast_mem_rel _ (cupI_mem_rel_right (i + 1) q (q + 1) φ (coboundary X q φ) hδφ_rel)
      refine ⟨⟨γ, hγ⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change coboundary X (q + k) γ =
        cochainCast hdeg.symm (cochainCast (cupISqDeg hkle)
          (cupI ((q + 1) - k) (q + 1) (q + 1) (coboundary X q φ) (coboundary X q φ))) -
        coboundary X (q + k) β
      have hi1 : (q + 1) - k = i + 1 := by omega
      have hs := cupI_succ_coboundary_self i q (by omega) φ
      have hs' := congrArg (cochainCast (by omega : q + (q + 1) - i = (q + k) + 1)) hs
      simp only [map_add, cochainCast_trans] at hs'
      rw [cochainCast_trans, coboundary_cochainCast, coboundary_cochainCast,
        cochainCast_cupI_congr hi1 _ (by omega : (q + 1) + (q + 1) - (i + 1) = (q + k) + 1)]
      have hsub : ∀ (a b c : SingCochain X ((q + k) + 1)), a = b + c → b = a - c := by
        intro a b c h; subst h; ext σ; simp only [Pi.add_apply, Pi.sub_apply]; ring
      exact hsub _ _ _ hs'

/-- Card `M10M_STEP23_EM16_KUDO_REL_SQ` target: relative Steenrod squares natural under maps
of pairs and commuting with `pairConnectingMap`. -/
theorem relSteenrodSquaresConnecting : RelSteenrodSquaresConnecting := by
  intro S hS
  exact ⟨relSq, relSq_natural, relSq_pairConnectingMap S hS⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.RelSq.Basic
