import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Specs.MayFiltration
import HopfInvariantOne.Impl.ExtCobar.MayDescent.Main
import HopfInvariantOne.Impl.ExtCobar.MayE2Vanishing.Main

/-!
# Reduction of `M2E3C`: Nonvanishing of `h_k h_j h_i` in `H^3(A)` for `j ≥ i + 3`

Assembles `MayDescentBundle` (`M2E3C1`) and `MayE2VanishingBundle` (`M2E3C2`)
by strong induction on the May filtration weight `p` of a hypothetical 2-cochain
cobounding `tripleCocycle t`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseC

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.MayFiltration

private theorem tripleClass_eq_zero_iff (t : TripleIdx) :
    tripleClass t = 0 ↔ ∃ w : CobarTerm 2, cobarDiff 2 w = tripleCocycle t := by
  have hmul :
      cobarMul 1 2 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2)
        (cobarMul 1 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1)
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.1)) = tripleCocycle t := by
    change (((((1 : ZMod 2) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2)) ⊗ₜ[ZMod 2]
        xiOnePowTwo t.1.2.1) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.1) : CobarTerm 3) = _
    rw [one_smul]
    rfl
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hval := congrArg Subtype.val hw
    change cobarDiff 2 w =
      cobarMul 1 2 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2)
        (cobarMul 1 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1)
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.1)) at hval
    exact hval.trans hmul
  · rintro ⟨w, hw⟩
    refine ⟨w, Subtype.ext ?_⟩
    change cobarDiff 2 w =
      cobarMul 1 2 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2)
        (cobarMul 1 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1)
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.1))
    exact hw.trans hmul.symm

private theorem exists_mayFiltAug (x : milnorAugIdeal) :
    ∃ p : ℕ, x ∈ mayFiltAug p := by
  refine ⟨x.1.support.sup mayWeightMon, ?_⟩
  intro e he
  exact Finset.le_sup (f := mayWeightMon) he

private theorem mayFiltAug_mono {p q : ℕ} (h : p ≤ q) :
    mayFiltAug p ≤ mayFiltAug q := by
  intro x hx e he
  exact le_trans (hx e he) h

private theorem mayFiltTerm2_mono {p q : ℕ} (h : p ≤ q) :
    mayFiltTerm2 p ≤ mayFiltTerm2 q := by
  apply Submodule.span_mono
  rintro z ⟨a, b, pa, pb, hpab, ha, hb, rfl⟩
  exact ⟨a, b, pa, pb, le_trans hpab h, ha, hb, rfl⟩

private theorem exists_mayFiltTerm2 (w : CobarTerm 2) :
    ∃ p : ℕ, w ∈ mayFiltTerm2 p := by
  induction w using TensorProduct.induction_on with
  | zero =>
      exact ⟨0, Submodule.zero_mem _⟩
  | tmul u b =>
      induction u using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.zero_tmul]
          exact ⟨0, Submodule.zero_mem _⟩
      | tmul c a =>
          rcases exists_mayFiltAug a with ⟨pa, ha⟩
          rcases exists_mayFiltAug b with ⟨pb, hb⟩
          refine ⟨pa + pb, ?_⟩
          have hgen :
              (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) ∈
                mayFiltTerm2 (pa + pb) :=
            Submodule.subset_span ⟨a, b, pa, pb, le_rfl, ha, hb, rfl⟩
          have hsmul :
              ((c ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
                c • (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) := by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hsmul]
          exact Submodule.smul_mem _ c hgen
      | add u₁ u₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨p₁, hp₁⟩
          rcases ih₂ with ⟨p₂, hp₂⟩
          refine ⟨max p₁ p₂, ?_⟩
          rw [TensorProduct.add_tmul]
          exact Submodule.add_mem _
            (mayFiltTerm2_mono (le_max_left p₁ p₂) hp₁)
            (mayFiltTerm2_mono (le_max_right p₁ p₂) hp₂)
  | add w₁ w₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨p₁, hp₁⟩
      rcases ih₂ with ⟨p₂, hp₂⟩
      refine ⟨max p₁ p₂, ?_⟩
      exact Submodule.add_mem _
        (mayFiltTerm2_mono (le_max_left p₁ p₂) hp₁)
        (mayFiltTerm2_mono (le_max_right p₁ p₂) hp₂)

private theorem no_coboundary_of_weight
    (hD : MayDescentBundle) (hV : MayE2VanishingBundle)
    (t : TripleIdx) (hji : t.1.1 + 3 ≤ t.1.2.1) :
    ∀ p : ℕ, ∀ w : CobarTerm 2, w ∈ mayFiltTerm2 p → cobarDiff 2 w ≠ tripleCocycle t := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro w hw hdiff
      by_cases hp3 : p ≤ 3
      · exact hD.no_coboundary_le3 t w (mayFiltTerm2_mono hp3 hw) hdiff
      · by_cases hp4 : p = 4
        · subst hp4
          rcases hD.weight4_to_mayD1 t w hw hdiff with ⟨z, hz_wt, hz_eq⟩
          exact hV.not_mem_range_weight4 t hji z hz_wt hz_eq
        · have hp5 : 5 ≤ p := by omega
          rcases hD.descent_ge5 t p hp5 w hw hdiff with ⟨z, hz_supp, hz_ker, hdesc⟩
          have hexact := hV.exact_at_weight_ge5 t hji p hp5 z hz_supp hz_ker
          rcases hdesc hexact with ⟨w', hw'_filt, hw'_diff⟩
          exact ih (p - 1) (by omega) w' hw'_filt hw'_diff

/-- Adams (1960), Theorem 2.5.1(3) (case `j ≥ i + 3`): `tripleClass t ≠ 0` in `H^3(A)`. -/
theorem theorem_caseC :
    ∀ t : TripleIdx, t.1.1 + 3 ≤ t.1.2.1 → tripleClass t ≠ 0 := by
  intro t hji hzero
  rcases (tripleClass_eq_zero_iff t).mp hzero with ⟨w, hw⟩
  rcases exists_mayFiltTerm2 w with ⟨p, hp⟩
  exact no_coboundary_of_weight
    HopfInvariantOne.Impl.ExtCobar.MayDescent.Main.bundle
    HopfInvariantOne.Impl.ExtCobar.MayE2Vanishing.Main.bundle
    t hji p w hp hw

end HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseC
