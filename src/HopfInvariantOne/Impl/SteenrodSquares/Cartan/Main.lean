import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Specs.SteenrodSquaresCartan
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.Main

/-!
# Reduction of the Cartan formula for Steenrod squares (`M4C`)

Given `hb : CupIBasicBundle`, `hc : CupICoboundaryBundle`, `S` and
`hS : SqAgreesWithCupI hc S`, this file reduces the Cartan formula
`SteenrodCartanAxiom S` to the cochain-level Cartan coboundary existence
statement `CartanCoboundaryStatement` (proved in the flat child `M4C1`),
following Medina-Mardones, *An effective proof of the Cartan formula: the
even prime*, J. Pure Appl. Algebra 224 (2020), arXiv:1907.12113.
-/

set_option maxHeartbeats 2000000

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

private lemma cochainCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ} (h : n = n)
    (φ : SingCochain X n) : cochainCast h φ = φ := rfl

private lemma cochainCast_coboundary {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : SingCochain X m) :
    cochainCast (congrArg (· + 1) h) (coboundary X m φ) =
      coboundary X n (cochainCast h φ) := by
  subst h; rfl

private lemma cohomologyCast_toCohomologyClass {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (c : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m c) =
      toCohomologyClass n ⟨cochainCast h c.1, by
        change coboundary X n (cochainCast h c.1) = 0
        rw [← cochainCast_coboundary h c.1, c.2, map_zero]⟩ := by
  subst h
  rfl

private lemma toCohomologyClass_surjective {X : Type} [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (toCohomologyClass (X := X) n) := by
  cases n with
  | zero => exact Function.surjective_id
  | succ m => exact Submodule.mkQ_surjective _

private lemma cupProduct_toCohomologyClass {X : Type} [TopologicalSpace X] (p q : ℕ)
    (α : LinearMap.ker (coboundary X p)) (β : LinearMap.ker (coboundary X q)) :
    cupProduct p q (toCohomologyClass p α) (toCohomologyClass q β) =
      toCohomologyClass (p + q) ⟨cupCochain p q α.1 β.1, by
        change coboundary X (p + q) (cupCochain p q α.1 β.1) = 0
        rw [coboundary_cupCochain, α.2, β.2, map_zero, LinearMap.zero_apply,
          map_zero, map_zero, add_zero]⟩ := by
  cases p <;> cases q <;> rfl

private lemma toCohomologyClass_eq_zero_of_coboundary {X : Type} [TopologicalSpace X]
    (e : ℕ) (c : LinearMap.ker (coboundary X (e + 1)))
    (γ : SingCochain X e) (hγ : c.1 = coboundary X e γ) :
    toCohomologyClass (e + 1) c = 0 := by
  change Submodule.Quotient.mk c = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨γ, Subtype.ext hγ.symm⟩

private lemma toCohomologyClass_eq_zero_of_cast_coboundary {X : Type} [TopologicalSpace X]
    {m : ℕ} (hm : 0 < m) (c : LinearMap.ker (coboundary X m))
    (D : SingCochain X (m - 1))
    (h : cochainCast (by omega : (m - 1) + 1 = m) (coboundary X (m - 1) D) = c.1) :
    toCohomologyClass m c = 0 := by
  cases m with
  | zero => omega
  | succ m' =>
      have hcoe : cochainCast (by omega : (m' + 1 - 1) + 1 = m' + 1)
          (coboundary X (m' + 1 - 1) D) = coboundary X m' D := by
        have hh : (by omega : (m' + 1 - 1) + 1 = m' + 1) = rfl := Subsingleton.elim _ _
        rw [hh]
        rfl
      rw [hcoe] at h
      exact toCohomologyClass_eq_zero_of_coboundary m' c D h.symm


private lemma cartanDefect_zero (hb : CupIBasicBundle) {X : Type} [TopologicalSpace X]
    (hK : 0 ≤ 0 + 0)
    (α : LinearMap.ker (coboundary X 0)) (β : LinearMap.ker (coboundary X 0)) :
    cartanDefect 0 0 0 hK α β = 0 := by
  unfold cartanDefect
  simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, zero_le, dif_pos, true_and,
    Finset.sum_range_one]
  change cupI 0 0 0 (cupI 0 0 0 α.1 β.1) (cupI 0 0 0 α.1 β.1) +
      cupCochain 0 0 (cupI 0 0 0 α.1 α.1) (cupI 0 0 0 β.1 β.1) = 0
  have h1 : cupI 0 0 0 (cupI 0 0 0 α.1 β.1) (cupI 0 0 0 α.1 β.1) = cupI 0 0 0 α.1 β.1 :=
    hb.sq_zero_cochain 0 (cupI 0 0 0 α.1 β.1)
  have h2 : cupI 0 0 0 α.1 α.1 = α.1 := hb.sq_zero_cochain 0 α.1
  have h3 : cupI 0 0 0 β.1 β.1 = β.1 := hb.sq_zero_cochain 0 β.1
  rw [h1, h2, h3, ← hb.aw 0 0 α.1 β.1]
  ext σ
  exact CharTwo.add_self_eq_zero _


private lemma cupCochain_cocycle {X : Type} [TopologicalSpace X] {p q : ℕ}
    (φ : SingCochain X p) (ψ : SingCochain X q)
    (hφ : coboundary X p φ = 0) (hψ : coboundary X q ψ = 0) :
    coboundary X (p + q) (cupCochain p q φ ψ) = 0 := by
  rw [coboundary_cupCochain, hφ, hψ, map_zero, LinearMap.zero_apply,
    map_zero, map_zero, add_zero]

private lemma cochainCast_cocycle {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : SingCochain X m) (hφ : coboundary X m φ = 0) :
    coboundary X n (cochainCast h φ) = 0 := by
  rw [← cochainCast_coboundary h φ, hφ, map_zero]

private lemma neg_eq_self_of_zmod_two {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x := by
  have h1 : (-1 : ZMod 2) • x = -x := neg_one_smul (ZMod 2) x
  have h2 : (-1 : ZMod 2) = 1 := by decide
  rw [h2, one_smul] at h1
  exact h1.symm

theorem cartan_of_coboundary (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S)
    (hcartan : CartanCoboundaryStatement) : SteenrodCartanAxiom S := by
  intro K X _ p q x y
  rcases toCohomologyClass_surjective p x with ⟨α, rfl⟩
  rcases toCohomologyClass_surjective q y with ⟨β, rfl⟩
  by_cases hK : K ≤ p + q
  · -- main case: K ≤ p + q
    let γ : LinearMap.ker (coboundary X (p + q)) :=
      ⟨cupCochain p q α.1 β.1, by
        change coboundary X (p + q) (cupCochain p q α.1 β.1) = 0
        rw [coboundary_cupCochain, α.2, β.2, map_zero, LinearMap.zero_apply,
          map_zero, map_zero, add_zero]⟩
    have hγeq : γ.1 = cupI 0 p q α.1 β.1 := (hb.aw p q α.1 β.1).symm
    let L : SingCochain X (p + q + K) :=
      cochainCast (cupISqDeg hK)
        (cupI (p + q - K) (p + q) (p + q)
          (cupI 0 p q α.1 β.1) (cupI 0 p q α.1 β.1))
    have hLcoc : coboundary X (p + q + K) L = 0 := by
      have h := (cupISqCocycle hc (p + q) K hK γ).2
      change coboundary X (p + q + K)
        (cochainCast (cupISqDeg hK)
          (cupI (p + q - K) (p + q) (p + q) γ.1 γ.1)) = 0 at h
      rw [hγeq] at h
      exact h
    let term : ℕ → SingCochain X (p + q + K) := fun a =>
      if haK : a ≤ K then
        if ha : a ≤ p ∧ K - a ≤ q then
          cochainCast (by omega : (p + a) + (q + (K - a)) = p + q + K)
            (cupCochain (p + a) (q + (K - a))
              (cochainCast (cupISqDeg ha.1) (cupI (p - a) p p α.1 α.1))
              (cochainCast (cupISqDeg ha.2) (cupI (q - (K - a)) q q β.1 β.1)))
        else 0
      else 0
    have hterm_coc : ∀ a, coboundary X (p + q + K) (term a) = 0 := by
      intro a
      dsimp only [term]
      split_ifs with haK ha
      · exact cochainCast_cocycle (by omega : (p + a) + (q + (K - a)) = p + q + K) _
          (cupCochain_cocycle _ _
            (cupISqCocycle hc p a ha.1 α).2
            (cupISqCocycle hc q (K - a) ha.2 β).2)
      · rw [map_zero]
      · rw [map_zero]
    let z : ℕ → LinearMap.ker (coboundary X (p + q + K)) := fun a =>
      if haK : a ≤ K then
        if ha : a ≤ p ∧ K - a ≤ q then
          ⟨term a, hterm_coc a⟩
        else 0
      else 0
    -- cocycle proof of the full defect
    have hdefcoc : coboundary X (p + q + K) (cartanDefect p q K hK α β) = 0 := by
      by_cases hpos : 0 < p + q + K
      · rcases hcartan hb hc p q K hK hpos α β with ⟨D, hD⟩
        have hδδ : coboundary X ((p + q + K - 1) + 1)
            (coboundary X (p + q + K - 1) D) = 0 :=
          LinearMap.congr_fun (coboundary_comp_coboundary X (p + q + K - 1)) D
        rw [show cartanDefect p q K hK α β =
          cochainCast (by omega : (p + q + K - 1) + 1 = p + q + K)
            (coboundary X (p + q + K - 1) D) from hD.symm]
        rw [← cochainCast_coboundary (by omega : (p + q + K - 1) + 1 = p + q + K)
          (coboundary X (p + q + K - 1) D), hδδ, map_zero]
      · have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        have hK0 : K = 0 := by omega
        subst hp; subst hq; subst hK0
        rw [cartanDefect_zero hb hK α β]
        exact map_zero _
    have hclass : toCohomologyClass (p + q + K)
        ⟨cartanDefect p q K hK α β, hdefcoc⟩ = 0 := by
      by_cases hpos : 0 < p + q + K
      · exact toCohomologyClass_eq_zero_of_cast_coboundary hpos _ _ (hcartan hb hc p q K hK hpos α β).choose_spec
      · have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        have hK0 : K = 0 := by omega
        subst hp; subst hq; subst hK0
        change (⟨cartanDefect 0 0 0 hK α β, hdefcoc⟩ :
          LinearMap.ker (coboundary X (0 + 0 + 0))) = 0
        apply Subtype.ext
        show cartanDefect 0 0 0 hK α β = 0
        exact cartanDefect_zero hb hK α β
    -- the two sides
    have hlhs :
        S.sq K (p + q) (cupProduct p q (toCohomologyClass p α) (toCohomologyClass q β)) =
          toCohomologyClass (p + q + K) ⟨L, hLcoc⟩ := by
      rw [cupProduct_toCohomologyClass p q α β]
      change S.sq K (p + q) (toCohomologyClass (p + q) γ) =
        toCohomologyClass (p + q + K) ⟨L, hLcoc⟩
      rw [hS.2 K (p + q) hK γ]
      have hsub : cupISqCocycle hc (p + q) K hK γ = ⟨L, hLcoc⟩ := by
        apply Subtype.ext
        show cochainCast (cupISqDeg hK)
          (cupI (p + q - K) (p + q) (p + q) γ.1 γ.1) = L
        dsimp only [L]
        rw [show γ.1 = cupI 0 p q α.1 β.1 from (hb.aw p q α.1 β.1).symm]
      rw [hsub]
    have hrhs :
        (∑ i ∈ Finset.range (K + 1),
          if hi : i ≤ K then
            cohomologyCast (by omega : (p + i) + (q + (K - i)) = (p + q) + K)
              (cupProduct (p + i) (q + (K - i))
                (S.sq i p (toCohomologyClass p α))
                (S.sq (K - i) q (toCohomologyClass q β)))
          else 0) =
        ∑ a ∈ Finset.range (K + 1),
          toCohomologyClass (p + q + K) (z a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [dif_pos haK]
      by_cases hgood : a ≤ p ∧ K - a ≤ q
      · have hz : z a = ⟨term a, hterm_coc a⟩ := by
          dsimp only [z]
          rw [dif_pos haK, dif_pos hgood]
        rw [hz]
        have hterm_eq : term a = cochainCast (by omega : (p + a) + (q + (K - a)) = p + q + K)
            (cupCochain (p + a) (q + (K - a))
              (cochainCast (cupISqDeg hgood.1) (cupI (p - a) p p α.1 α.1))
              (cochainCast (cupISqDeg hgood.2) (cupI (q - (K - a)) q q β.1 β.1))) := by
          dsimp only [term]
          rw [dif_pos haK, dif_pos hgood]
        rw [hS.2 a p hgood.1 α, hS.2 (K - a) q hgood.2 β]
        rw [cupProduct_toCohomologyClass (p + a) (q + (K - a))
          (cupISqCocycle hc p a hgood.1 α) (cupISqCocycle hc q (K - a) hgood.2 β)]
        rw [cohomologyCast_toCohomologyClass]
        apply congrArg (toCohomologyClass (p + q + K))
        apply Subtype.ext
        show cochainCast (by omega : (p + a) + (q + (K - a)) = p + q + K)
            (cupCochain (p + a) (q + (K - a))
              (↑(cupISqCocycle hc p a hgood.1 α))
              (↑(cupISqCocycle hc q (K - a) hgood.2 β))) = term a
        rw [hterm_eq]
        rfl
      · have hz : z a = 0 := by
          dsimp only [z]
          rw [dif_pos haK, dif_neg hgood]
        rw [hz, map_zero]
        symm
        rcases not_and_or.mp hgood with hle | hle
        · have hlt : p < a := Nat.lt_of_not_ge hle
          rw [hS.1 a p hlt (toCohomologyClass p α)]
          simp
        · have hlt : q < K - a := Nat.lt_of_not_ge hle
          rw [hS.1 (K - a) q hlt (toCohomologyClass q β)]
          simp
    -- assemble
    have hsum_coc : coboundary X (p + q + K)
        (∑ a ∈ Finset.range (K + 1), term a) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero (fun a _ => hterm_coc a)
    have hfac : cartanDefect p q K hK α β = L + ∑ a ∈ Finset.range (K + 1), term a := rfl
    have hzsum : (⟨∑ a ∈ Finset.range (K + 1), term a, hsum_coc⟩ :
          LinearMap.ker (coboundary X (p + q + K))) =
        ∑ a ∈ Finset.range (K + 1), z a := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro a ha
      have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      dsimp only [z, term]
      by_cases hgood : a ≤ p ∧ K - a ≤ q
      · simp only [dif_pos haK, dif_pos hgood]
      · simp only [dif_pos haK, dif_neg hgood]
        rfl
    have hdef_split :
        (⟨cartanDefect p q K hK α β, hdefcoc⟩ :
          LinearMap.ker (coboundary X (p + q + K))) =
        (⟨L, hLcoc⟩ : LinearMap.ker (coboundary X (p + q + K))) +
          ∑ a ∈ Finset.range (K + 1), z a := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      rw [hfac]
      have hcoe : (∑ a ∈ Finset.range (K + 1), term a) =
          (↑(∑ a ∈ Finset.range (K + 1), z a) : SingCochain X (p + q + K)) := by
        simpa using congrArg Subtype.val hzsum
      rw [hcoe]
    have hadd0 :
        toCohomologyClass (p + q + K) ⟨L, hLcoc⟩ +
          ∑ a ∈ Finset.range (K + 1),
            toCohomologyClass (p + q + K) (z a) = 0 := by
      rw [← map_sum, ← map_add, ← hdef_split]
      exact hclass
    have hsum0 :
        toCohomologyClass (p + q + K) ⟨L, hLcoc⟩ +
          (∑ i ∈ Finset.range (K + 1),
            if hi : i ≤ K then
              cohomologyCast (by omega : (p + i) + (q + (K - i)) = (p + q) + K)
                (cupProduct (p + i) (q + (K - i))
                  (S.sq i p (toCohomologyClass p α))
                  (S.sq (K - i) q (toCohomologyClass q β)))
            else 0) = 0 := by
      rw [hrhs]
      exact hadd0
    rw [hlhs]
    have h3 := eq_neg_of_add_eq_zero_left hsum0
    rw [neg_eq_self_of_zmod_two] at h3
    exact h3
  · -- vanishing case: K > p + q
    have hlt : p + q < K := Nat.lt_of_not_ge hK
    rw [hS.1 K (p + q) hlt (cupProduct p q (toCohomologyClass p α) (toCohomologyClass q β))]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [dif_pos hiK]
    by_cases hip : i ≤ p
    · have hq : q < K - i := by omega
      rw [hS.1 (K - i) q hq (toCohomologyClass q β)]
      simp
    · have hpi : p < i := Nat.lt_of_not_ge hip
      rw [hS.1 i p hpi (toCohomologyClass p α)]
      simp

theorem cartan_formula (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (S : SteenrodSquareOperations) (hS : SqAgreesWithCupI hc S) :
    SteenrodCartanAxiom S :=
  cartan_of_coboundary hb hc S hS
    HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.cartan_defect_coboundary

end HopfInvariantOne.Impl.SteenrodSquares.Cartan
