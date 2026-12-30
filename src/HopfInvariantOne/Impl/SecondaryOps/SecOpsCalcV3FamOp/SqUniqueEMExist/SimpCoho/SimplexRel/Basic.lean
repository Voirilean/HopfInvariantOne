import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HornExcision

/-!
# Relative Cohomology of `(Δ^k, ∂Δ^k)` and Fundamental Evaluation Isomorphism

Proves `StdSimplexRelCohomStatement` (`M10M_SQFAM_EM_SIMP_COHO_SIMPLEX_REL`) by induction on `k`:
- Base case `k = 0`: `∂Δ^0 = ∅` and `Δ^0` is a single point, so `H^m(Δ^0, ∅; ℤ₂) = 0` for `m ≠ 0`
  and `stdSimplexEval 0` is bijective.
- Inductive step `k → k + 1`:
  1. Using `TripleLESStatement` on `(Δ^{k+1}, ∂Δ^{k+1}, Λ_0^{k+1})` and `H^*(Δ^{k+1}, Λ_0^{k+1}) = 0`,
     `H^0(Δ^{k+1}, ∂Δ^{k+1}) = 0` and `H^{m+1}(Δ^{k+1}, ∂Δ^{k+1}) ≃ₗ H^m(∂Δ^{k+1}, Λ_0^{k+1})`.
  2. By `faceZeroIncl_relCohomology_bijective`, `H^m(∂Δ^{k+1}, Λ_0^{k+1}) ≃ₗ H^m(Δ^k, ∂Δ^k)`.
  3. Thus `H^m(Δ^{k+1}, ∂Δ^{k+1}) = 0` for `m ≠ k + 1` and `H^{k+1}(Δ^{k+1}, ∂Δ^{k+1}) ≃ₗ ℤ₂`.
  4. Evaluating `stdSimplexEval (k + 1)` on `connectingMap (relToAbsMap u)` collapses the
     coboundary sum to face `0`, giving `stdSimplexEval k (d₀* u) = 1 ≠ 0`, hence bijectivity.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

private noncomputable def pt0 : StdSimplex 0 :=
  mkSimplex (fun _ : Fin 1 => 1) (by simp)

private lemma stdSimplex0_eq (t s : StdSimplex 0) : t = s := by
  apply simplex_ext; intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have ht : ∑ j : Fin 1, coord t j = 1 := sum_coord t
  have hs : ∑ j : Fin 1, coord s j = 1 := sum_coord s
  rw [Fin.sum_univ_one] at ht hs
  rw [ht, hs]

private lemma stdSimplexBdry_zero_eq_empty : stdSimplexBdry 0 = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, hi⟩
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  have ht : ∑ j : Fin 1, coord t j = 1 := sum_coord t
  rw [Fin.sum_univ_one] at ht
  have hi' : coord t 0 = 0 := hi
  rw [hi'] at ht
  exact zero_ne_one ht

private lemma stdSimplex0_vanish (m : ℕ) (hm : m ≠ 0) :
    Subsingleton (RelSingCohomology (StdSimplex 0) (stdSimplexBdry 0) m) := by
  cases m with
  | zero => exact absurd rfl hm
  | succ m =>
      have h0 : Subsingleton (SingCohomology (StdSimplex 0) (m + 1)) := by
        have hc : ContinuousMap.Homotopy
            (ContinuousMap.const (StdSimplex 0) pt0) (ContinuousMap.id (StdSimplex 0)) :=
          { toFun := fun _ => pt0
            continuous_toFun := continuous_const
            map_zero_left := fun _ => rfl
            map_one_left := fun t => stdSimplex0_eq pt0 t }
        exact (HopfInvariantOne.Impl.Cohomology.SphereCoho.contractible_cohomology
          HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle pt0 hc).2 m
      have hinj : Function.Injective (relToAbsMap (StdSimplex 0) (stdSimplexBdry 0) (m + 1)) := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hx_ker : x ∈ LinearMap.ker (relToAbsMap (StdSimplex 0) (stdSimplexBdry 0) (m + 1)) := hx
        rw [← range_connectingMap_eq_ker_relToAbsMap] at hx_ker
        rcases hx_ker with ⟨y, rfl⟩
        have hy : Subsingleton (SingCohomology (↥(stdSimplexBdry 0)) m) := by
          have hempty : IsEmpty (↥(stdSimplexBdry 0)) :=
            ⟨fun t => by rw [stdSimplexBdry_zero_eq_empty] at t; exact t.2⟩
          cases m with
          | zero =>
              refine ⟨fun a b => ?_⟩
              apply Subtype.ext; ext σ
              exact (hempty.false (σ pt0)).elim
          | succ m =>
              refine ⟨fun a b => ?_⟩
              induction a using Submodule.Quotient.induction_on with
              | _ φ =>
                induction b using Submodule.Quotient.induction_on with
                | _ ψ =>
                  congr 1; apply Subtype.ext; ext σ
                  exact (hempty.false (σ (vtxZero m))).elim
        rw [Subsingleton.elim y 0, map_zero]
      exact Function.Injective.subsingleton hinj

private lemma stdSimplexEval_zero_bijective : Function.Bijective (stdSimplexEval 0) := by
  constructor
  · intro x y h
    apply Subtype.ext; apply Subtype.ext; ext σ
    have hσ : σ = ContinuousMap.id (StdSimplex 0) := by
      apply ContinuousMap.ext; intro t; exact stdSimplex0_eq (σ t) t
    rw [hσ]
    exact h
  · intro r
    let φ : SingCochain (StdSimplex 0) 0 := fun _ => r
    have hrel : φ ∈ RelSingCochain (StdSimplex 0) (stdSimplexBdry 0) 0 := by
      intro σ hσ
      exfalso
      have hmem : σ pt0 ∈ stdSimplexBdry 0 := hσ ⟨pt0, rfl⟩
      rw [stdSimplexBdry_zero_eq_empty] at hmem
      exact hmem
    have hcocyc : relCoboundary (StdSimplex 0) (stdSimplexBdry 0) 0 ⟨φ, hrel⟩ = 0 := by
      apply Subtype.ext; ext σ
      change ∑ i : Fin 2, r = 0
      rw [Fin.sum_univ_two]
      exact CharTwo.add_self_eq_zero r
    exact ⟨⟨⟨φ, hrel⟩, hcocyc⟩, rfl⟩

/-- Any nonzero `ZMod 2`-linear map `V →ₗ[ZMod 2] ZMod 2` from a 1-dimensional space `V ≃ₗ ZMod 2`
is bijective. -/
private lemma bijective_of_equiv_zmod2_of_ne_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (e : V ≃ₗ[ZMod 2] ZMod 2) (L : V →ₗ[ZMod 2] ZMod 2) (v : V) (hv : L v ≠ 0) :
    Function.Bijective L := by
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hev : e v = 1 := h2 (e v) (fun h0 => by
    have hv0 : v = 0 := e.injective (h0.trans (map_zero e).symm)
    rw [hv0, map_zero] at hv
    exact hv rfl)
  have hLv : L v = 1 := h2 (L v) hv
  have hL : ∀ x : V, L x = e x := by
    intro x
    have hx : x = e x • v := by
      apply e.injective
      rw [map_smul, hev, smul_eq_mul, mul_one]
    conv_lhs => rw [hx]
    rw [map_smul, hLv, smul_eq_mul, mul_one]
  have hfun : (L : V → ZMod 2) = (e : V → ZMod 2) := funext hL
  rw [hfun]
  exact e.bijective

/-- Evaluating `stdSimplexEval (k + 1)` on the concrete connecting map applied to `u` equals
evaluating `stdSimplexEval k` on the 0-th face pullback `d₀* u`. -/
private lemma stdSimplexEval_connectingMap_eq (k : ℕ)
    (u : RelSingCohomology (↥(stdSimplexBdry (k + 1)))
      (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) k) :
    stdSimplexEval (k + 1)
      (connectingMap (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k
        (relToAbsMap (↥(stdSimplexBdry (k + 1)))
          (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) k u)) =
    stdSimplexEval k (relCohomologyMap (faceZeroIncl k) (faceZeroIncl_mapsTo k) k u) := by
  have hcocyc :
      ∀ (ψ : LinearMap.ker (relCoboundary (↥(stdSimplexBdry (k + 1)))
        (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) k)),
      let ψ_abs : LinearMap.ker (coboundary (↥(stdSimplexBdry (k + 1))) k) :=
        ⟨ψ.1.1, congrArg Subtype.val ψ.2⟩
      stdSimplexEval (k + 1)
        (connectingMap (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k
          (toCohomologyClass k ψ_abs)) =
      ψ.1.1 (faceZeroIncl k) := by
    intro ψ ψ_abs
    have hmk : connectingMap (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k
        (toCohomologyClass k ψ_abs) =
        Submodule.Quotient.mk
          (connectingCocycle (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k ψ_abs) := by
      cases k <;> rfl
    rw [hmk]
    change ∑ i : Fin (k + 2),
      extendCochain (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k ψ.1.1
        ((ContinuousMap.id (StdSimplex (k + 1))).comp (faceMap i)) =
      ψ.1.1 (faceZeroIncl k)
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin (k + 1),
        extendCochain (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k ψ.1.1
          ((ContinuousMap.id (StdSimplex (k + 1))).comp (faceMap j.succ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hsub : Set.range ((ContinuousMap.id (StdSimplex (k + 1))).comp (faceMap j.succ)) ⊆
          stdSimplexBdry (k + 1) := by
        rintro _ ⟨t, rfl⟩
        exact faceMap_mem_stdSimplexBdry j.succ t
      simp only [extendCochain, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hsub]
      apply ψ.1.2
      rintro _ ⟨t, rfl⟩
      refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
      change (SimplexCategory.toTopMap (SimplexCategory.δ j.succ) t).1 j.succ = 0
      simp only [SimplexCategory.toTopMap]
      apply Finset.sum_eq_zero
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact absurd hr (Fin.succAbove_ne j.succ r)
    rw [htail, add_zero]
    have hsub0 : Set.range ((ContinuousMap.id (StdSimplex (k + 1))).comp (faceMap 0)) ⊆
        stdSimplexBdry (k + 1) := by
      rintro _ ⟨t, rfl⟩
      exact faceMap_mem_stdSimplexBdry 0 t
    simp only [extendCochain, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hsub0]
    congr 1
  cases k with
  | zero =>
      exact (hcocyc u).trans rfl
  | succ k =>
      induction u using Submodule.Quotient.induction_on with
      | _ ψ =>
        exact (hcocyc ψ).trans rfl

/-- Combined inductive statement for `StdSimplexRelCohomStatement`. -/
private lemma stdSimplexRelCohom_aux :
    ∀ k : ℕ,
      (∀ m : ℕ, m ≠ k → Subsingleton (RelSingCohomology (StdSimplex k) (stdSimplexBdry k) m)) ∧
      Function.Bijective (stdSimplexEval k) := by
  intro k
  induction k with
  | zero =>
      exact ⟨stdSimplex0_vanish, stdSimplexEval_zero_bijective⟩
  | succ k ih =>
      rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic.tripleLES
        with ⟨δ, hExact, _⟩
      have hT := hExact (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) (hornZero k)
        (hornZero_subset_bdry k)
      have hδ_bij : ∀ m : ℕ,
          Function.Bijective (δ (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) (hornZero k)
            (hornZero_subset_bdry k) m) := by
        intro m
        have hzero_m := hornZero_relCohomology_subsingleton k m
        have hzero_succ := hornZero_relCohomology_subsingleton k (m + 1)
        rcases hT.2 m with ⟨_, hker, hrange⟩
        constructor
        · rw [injective_iff_map_eq_zero]
          intro x hx
          have hx_ker : x ∈ LinearMap.ker (δ (StdSimplex (k + 1)) (stdSimplexBdry (k + 1))
              (hornZero k) (hornZero_subset_bdry k) m) := hx
          rw [← hker] at hx_ker
          rcases hx_ker with ⟨y, rfl⟩
          have hy0 : y = 0 := @Subsingleton.elim _ hzero_m y 0
          rw [hy0, map_zero]
        · intro z
          have hz_ker : z ∈ LinearMap.ker
              (relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1)))
                (hornZero_subset_bdry k) (m + 1)) := by
            change relCohomologyMap _ _ (m + 1) z = 0
            exact @Subsingleton.elim _ hzero_succ _ _
          rw [← hrange] at hz_ker
          exact hz_ker
      constructor
      · intro m hm
        cases m with
        | zero =>
            have hzero0 := hornZero_relCohomology_subsingleton k 0
            exact ⟨fun a b => hT.1 (@Subsingleton.elim _ hzero0 _ _)⟩
        | succ m =>
            have hmk : m ≠ k := fun h => hm (congrArg Nat.succ h)
            have hsub_k := ih.1 m hmk
            have hd0 := faceZeroIncl_relCohomology_bijective k m
            have hsub_bdry : Subsingleton
                (RelSingCohomology (↥(stdSimplexBdry (k + 1)))
                  (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) m) :=
              Function.Injective.subsingleton hd0.1
            have hδ_inv := LinearEquiv.ofBijective _ (hδ_bij m)
            exact Function.Injective.subsingleton hδ_inv.symm.injective
      · let eδ := LinearEquiv.ofBijective _ (hδ_bij k)
        let ed0 := LinearEquiv.ofBijective _ (faceZeroIncl_relCohomology_bijective k k)
        let eEval := LinearEquiv.ofBijective (stdSimplexEval k) ih.2
        let e : RelSingCohomology (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) (k + 1) ≃ₗ[ZMod 2]
            ZMod 2 :=
          (eδ.symm.trans ed0).trans eEval
        rcases ih.2.2 1 with ⟨v, hv⟩
        rcases (faceZeroIncl_relCohomology_bijective k k).2 v with ⟨u, hu⟩
        let z := connectingMap (StdSimplex (k + 1)) (stdSimplexBdry (k + 1)) k
          (relToAbsMap (↥(stdSimplexBdry (k + 1)))
            (tripleSubSet (stdSimplexBdry (k + 1)) (hornZero k)) k u)
        have hz : stdSimplexEval (k + 1) z ≠ 0 := by
          rw [stdSimplexEval_connectingMap_eq k u, hu, hv]
          exact one_ne_zero
        exact bijective_of_equiv_zmod2_of_ne_zero e (stdSimplexEval (k + 1)) z hz

/-- Main theorem for card `M10M_SQFAM_EM_SIMP_COHO_SIMPLEX_REL`. -/
theorem stdSimplexRelCohom : StdSimplexRelCohomStatement :=
  ⟨fun k m hm => (stdSimplexRelCohom_aux k).1 m hm,
   fun k => (stdSimplexRelCohom_aux k).2⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.Basic
