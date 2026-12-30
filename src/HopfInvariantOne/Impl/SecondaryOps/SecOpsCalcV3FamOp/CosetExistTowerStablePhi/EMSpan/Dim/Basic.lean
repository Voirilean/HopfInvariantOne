import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

private lemma list_pos_len_le_sum :
    ∀ {l : List ℕ}, (∀ a ∈ l, 0 < a) → l.length ≤ l.sum
  | [], _ => Nat.le_refl 0
  | a :: rest, h => by
    have ha : 0 < a := h a (List.mem_cons_self _ _)
    have hrest : rest.length ≤ rest.sum :=
      list_pos_len_le_sum (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma isAdmissible_pos :
    ∀ {l : List ℕ}, IsAdmissible l → ∀ a ∈ l, 0 < a
  | [], _, _, h => nomatch h
  | [a], h, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact h
  | a :: b :: rest, h, x, hx => by
    have htail : ∀ y ∈ b :: rest, 0 < y := isAdmissible_pos h.2
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hb : 0 < b := htail b (List.mem_cons_self _ _)
      have hab : 2 * b ≤ x := h.1
      omega
    · exact htail x hx'

private lemma finite_admissibleSeq (q : ℕ) : Finite (AdmissibleSeq q) := by
  let emb : AdmissibleSeq q → { v : List (Fin (q + 1)) // v.length ≤ q } := fun I =>
    ⟨I.1.attach.map (fun x => ⟨x.1, by
      have hle : x.1 ≤ I.1.sum := List.le_sum_of_mem x.2
      have hsum : I.1.sum = q := I.2.2
      omega⟩), by
      simp only [List.length_map, List.length_attach]
      calc I.1.length ≤ I.1.sum := list_pos_len_le_sum (isAdmissible_pos I.2.1)
        _ = q := I.2.2⟩
  have hemb : Function.Injective emb := by
    intro I J h
    apply Subtype.ext
    have hmap : I.1.map (fun a => a) = J.1.map (fun a => a) := by
      have hv := congrArg (fun p => p.1.map Fin.val) h
      simpa [emb, List.map_map, Function.comp_def] using hv
    simpa using hmap
  haveI : Finite { v : List (Fin (q + 1)) // v.length ≤ q } := by
    haveI : Finite (Σ k : Fin (q + 1), Fin k.1 → Fin (q + 1)) := inferInstance
    let toVec : { v : List (Fin (q + 1)) // v.length ≤ q } →
        (Σ k : Fin (q + 1), Fin k.1 → Fin (q + 1)) := fun v =>
      ⟨⟨v.1.length, Nat.lt_succ_of_le v.2⟩, fun i => v.1.get i⟩
    refine Finite.of_injective toVec ?_
    intro u v h
    apply Subtype.ext
    have hlen : u.1.length = v.1.length := by
      have := congrArg (fun p => p.1.1) h
      exact this
    apply List.ext_get hlen
    intro i hi₁ hi₂
    have h' : HEq (fun j : Fin u.1.length => u.1.get j) (fun j : Fin v.1.length => v.1.get j) := by
      have hheq : HEq (toVec u).2 (toVec v).2 := by
        rw [h]
      exact hheq
    have hfun : ∀ (n m : ℕ) (hnm : n = m) (f : Fin n → Fin (q + 1)) (g : Fin m → Fin (q + 1)),
        HEq f g → ∀ (i : ℕ) (hi1 : i < n) (hi2 : i < m), f ⟨i, hi1⟩ = g ⟨i, hi2⟩ := by
      intro n m hnm f g hfg i hi1 hi2
      subst hnm
      cases hfg
      rfl
    exact hfun u.1.length v.1.length hlen _ _ h' i hi₁ hi₂
  exact Finite.of_injective emb hemb

theorem stableEMThresholdDimBound : StableEMThresholdDimBound := by
  intro q hq
  classical
  haveI : Finite (AdmissibleSeq q) := finite_admissibleSeq q
  letI : Fintype (AdmissibleSeq q) := Fintype.ofFinite (AdmissibleSeq q)
  have eSing : SingCohomology (emSpace (q + 1)) (2 * q + 1) ≃ₗ[ZMod 2]
      SimpCohomology (emSimpSet (q + 1)) (2 * q + 1) :=
    LinearEquiv.ofBijective
      (geomRealUnitCohom (emSimpSet (q + 1)) (2 * q + 1))
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (emSimpSet (q + 1)) (2 * q + 1))
  obtain ⟨fCartan, hfCartan⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic.emSimpCartanDimBound
      (q + 1) (by omega) (2 * q + 1)
  obtain ⟨eComb⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Comb.Basic.cartanThresholdMonomialEquiv
      q hq
  let eFun : (CartanMonomial (q + 1) (2 * q + 1) → ZMod 2) ≃ₗ[ZMod 2] (AdmissibleSeq q → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eComb.symm
  let b : Basis (AdmissibleSeq q) (ZMod 2) (steenrodDegreePiece q) :=
    Basis.mk
      (HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_linearIndependent q)
      (HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_span q).ge
  let eSteenrod : (AdmissibleSeq q → ZMod 2) ≃ₗ[ZMod 2] steenrodDegreePiece q :=
    b.equivFun.symm
  refine ⟨eSteenrod.toLinearMap.comp (eFun.toLinearMap.comp (fCartan.comp eSing.toLinearMap)), ?_⟩
  exact eSteenrod.injective.comp (eFun.injective.comp (hfCartan.comp eSing.injective))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Basic
