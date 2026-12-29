import HopfInvariantOne.Specs.SecondaryOpsCore
import HopfInvariantOne.Specs.Chapter4RelationSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.SecOps.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsCore
open HopfInvariantOne.Specs.Chapter4RelationSplit

theorem chapter4RelationStatement : Chapter4RelationStatement := by
  intro S hS α hα σ hσ
  have ⟨hAlg, hCPDom⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.Alg.algebraicReductionStatement
  obtain ⟨sys, hsys⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.SecOps.secOpsLinearityAndEvalStatement
      S hS α hα σ hσ
  obtain ⟨⟨CP, hCP⟩, _⟩ :=
    HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS
  refine ⟨sys, ?_⟩
  intro k hk
  obtain ⟨Z, hN, hcut, hz, hrel, a, ha, hlin, hN1, hQ, c, hc, hcong, hnonvan⟩ := hsys k hk
  obtain ⟨lam, hlam⟩ := hAlg k hk c hc S α hα
  -- Show `lam = 1` by evaluating on `y^{2^k} ∈ H^{2·2^k}(ℂP^∞; ℤ₂)`.
  have hlam1 : lam = 1 := by
    let hp0 : PairIdx k := ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by simp; omega⟩
    have hmCP : 1 ≤ 2 * 2 ^ k := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hdomCP : ∀ p : PairIdx k, InDomain S p.1.2.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) :=
      fun p => hCPDom S CP hCP k hk p
    have hmemCP := hcong (X := CP.space) (2 * 2 ^ k) hmCP (cupPowEven CP.y (2 ^ k)) hdomCP
    have hactCP : α.act (2 ^ (k + 1)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        lam • S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) :=
      hlam (X := CP.space) (2 * 2 ^ k) hmCP (cupPowEven CP.y (2 ^ k)) (hdomCP hp0)
    rw [hactCP] at hmemCP
    fin_cases lam
    · exfalso
      simp only [Fin.zero_eta, Fin.isValue, zero_smul, map_zero, zero_sub] at hmemCP
      exact hnonvan CP hCP ((Submodule.neg_mem_iff _).mp hmemCP)
    · rfl
  refine ⟨Z, hN, hcut, hz, hrel, a, ha, hlin, hN1, hQ, ?_⟩
  intro X _hX m hm u hdom
  let hp0 : PairIdx k := ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by simp; omega⟩
  have hact := hlam (X := X) m hm u (hdom hp0)
  rw [hlam1, one_smul] at hact
  have hmem := hcong (X := X) m hm u hdom
  rwa [hact] at hmem

end HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation
