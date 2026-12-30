import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.ShuffleBoundary
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Cross-Product Nonvanishing via Normalized Cocycles and Detecting Cycles

Uses `normSimpCohomIso (singSimpSet X)` to represent every singular cohomology class by a
normalized cocycle, extracts a detecting mod 2 singular cycle for any nonzero class, and
proves `cross_sum_ne_zero` via the Eilenberg–Zilber shuffle pairing.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-- Every singular cohomology class in degree `n + 1` is represented by a normalized cocycle. -/
theorem exists_normalized_rep {X : Type} [TopologicalSpace X] (n : ℕ)
    (u : SingCohomology X (n + 1)) :
    ∃ φ : NormSimpCochain (singSimpSet X) (n + 1),
      ∃ hφ : coboundary X (n + 1) φ.1 = 0,
        toCohomologyClass (n + 1) ⟨φ.1, hφ⟩ = u := by
  have hsurj := (normSimpCohomIso (singSimpSet X) (n + 1)).2
  obtain ⟨y, hy⟩ := hsurj (u : SimpCohomology (singSimpSet X) (n + 1))
  refine Submodule.Quotient.induction_on _ y (fun c hc => ?_) hy
  refine ⟨c.1, congrArg Subtype.val c.2, hc⟩

/-- Every nonzero cohomology class in degree `n + 1` is detected by a mod 2 singular cycle. -/
theorem exists_detecting_cycle {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : LinearMap.ker (coboundary X (n + 1)))
    (hne : toCohomologyClass (n + 1) φ ≠ 0) :
    ∃ c : SingChain X (n + 1), boundary X n c = 0 ∧ evalChain φ.1 c = 1 := by
  by_contra hno
  push_neg at hno
  have hvan : ∀ c : SingChain X (n + 1), boundary X n c = 0 → evalChain φ.1 c = 0 := by
    intro c hc
    have hne1 := hno c hc
    match h : evalChain φ.1 c with
    | 0 => rfl
    | 1 => exact absurd h hne1
  let B : Submodule (ZMod 2) (SingChain X n) := LinearMap.range (boundary X n)
  let fB : B →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun b => evalChain φ.1 b.2.choose
      map_add' := fun b₁ b₂ => by
        have hdiff : boundary X n ((b₁ + b₂).2.choose - (b₁.2.choose + b₂.2.choose)) = 0 := by
          rw [map_sub, map_add, (b₁ + b₂).2.choose_spec, b₁.2.choose_spec, b₂.2.choose_spec]
          exact sub_self _
        have hv := hvan _ hdiff
        rw [map_sub, map_add, sub_eq_zero] at hv
        exact hv
      map_smul' := fun r b => by
        have hdiff : boundary X n ((r • b).2.choose - r • b.2.choose) = 0 := by
          rw [map_sub, map_smul, (r • b).2.choose_spec, b.2.choose_spec]
          exact sub_self _
        have hv := hvan _ hdiff
        rw [map_sub, map_smul, sub_eq_zero] at hv
        exact hv }
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl B
  let proj : SingChain X n →ₗ[ZMod 2] B := Submodule.linearProjOfIsCompl B Q hQ
  let η' : SingChain X n →ₗ[ZMod 2] ZMod 2 := fB.comp proj
  let η : SingCochain X n := fun σ => η' (Finsupp.single σ 1)
  have hη_eval : ∀ w : SingChain X n, evalChain η w = η' w := by
    intro w
    induction w using Finsupp.induction_linear with
    | h0 => simp
    | hadd w₁ w₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle σ r =>
      have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by simp [Finsupp.smul_single]
      rw [hr, map_smul, map_smul]
      simp [η]
  have hcob : coboundary X n η = φ.1 := by
    ext σ
    have h1 : coboundary X n η σ = evalChain (coboundary X n η) (Finsupp.single σ 1) := by simp
    rw [h1, evalChain_coboundary, hη_eval]
    let b : B := ⟨boundary X n (Finsupp.single σ 1), ⟨Finsupp.single σ 1, rfl⟩⟩
    have hproj : proj (boundary X n (Finsupp.single σ 1)) = b :=
      Submodule.linearProjOfIsCompl_apply_left hQ b
    change fB (proj (boundary X n (Finsupp.single σ 1))) = φ.1 σ
    rw [hproj]
    change evalChain φ.1 b.2.choose = φ.1 σ
    have hdiff : boundary X n (b.2.choose - Finsupp.single σ 1) = 0 := by
      rw [map_sub, b.2.choose_spec]; exact sub_self _
    have hv := hvan _ hdiff
    rw [map_sub, sub_eq_zero, evalChain_single, one_mul] at hv
    exact hv
  apply hne
  change Submodule.Quotient.mk φ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨η, Subtype.ext hcob⟩

private lemma cross_class_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (φ : LinearMap.ker (coboundary X (p + 1))) (ψ : LinearMap.ker (coboundary Y (q + 1))) :
    cupProduct (p + 1) (q + 1)
        (cohomologyMap ContinuousMap.fst (p + 1) (toCohomologyClass (p + 1) φ))
        (cohomologyMap ContinuousMap.snd (q + 1) (toCohomologyClass (q + 1) ψ)) =
      toCohomologyClass ((p + 1) + (q + 1))
        ⟨cupCochain (p + 1) (q + 1)
          (cochainPullback ContinuousMap.fst (p + 1) φ.1)
          (cochainPullback ContinuousMap.snd (q + 1) ψ.1), by
          change coboundary (X × Y) ((p + 1) + (q + 1)) _ = 0
          rw [coboundary_cupCochain, coboundary_pullback, coboundary_pullback,
            φ.2, ψ.2, map_zero, map_zero, LinearMap.map_zero, LinearMap.zero_apply,
            LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩ := rfl

private lemma cohomologyCast_toCohomologyClass {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h : m = n) (φ : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m φ) =
      toCohomologyClass n ⟨cochainCast h φ.1, by subst h; exact φ.2⟩ := by
  subst h; rfl

private lemma exists_coboundary_of_toCohomologyClass_eq_zero {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : LinearMap.ker (coboundary X (n + 1)))
    (h : toCohomologyClass (n + 1) φ = 0) :
    ∃ η : SingCochain X n, coboundary X n η = φ.1 := by
  change Submodule.Quotient.mk φ = 0 at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  rcases h with ⟨η, hη⟩
  exact ⟨η, congrArg Subtype.val hη⟩

private lemma cross_sum_ne_zero_of_reps {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p₁ q₁ : ℕ} (hsum : (p₁ + 1) + (q₁ + 1) = (p + 1) + (q + 1)) (hlt : q + 1 < q₁ + 1)
    (φ₁ : NormSimpCochain (singSimpSet X) (p₁ + 1)) (hφ₁ : coboundary X (p₁ + 1) φ₁.1 = 0)
    (ψ₁ : NormSimpCochain (singSimpSet Y) (q₁ + 1)) (hψ₁ : coboundary Y (q₁ + 1) ψ₁.1 = 0)
    (φ : NormSimpCochain (singSimpSet X) (p + 1)) (hφ : coboundary X (p + 1) φ.1 = 0)
    (ψ : NormSimpCochain (singSimpSet Y) (q + 1)) (hψ : coboundary Y (q + 1) ψ.1 = 0)
    (c : SingChain X (p + 1)) (hc_cyc : boundary X p c = 0) (hc_eval : evalChain φ.1 c = 1)
    (d : SingChain Y (q + 1)) (hd_cyc : boundary Y q d = 0) (hd_eval : evalChain ψ.1 d = 1) :
    cohomologyCast hsum
        (cupProduct (p₁ + 1) (q₁ + 1)
          (cohomologyMap ContinuousMap.fst (p₁ + 1) (toCohomologyClass (p₁ + 1) ⟨φ₁.1, hφ₁⟩))
          (cohomologyMap ContinuousMap.snd (q₁ + 1) (toCohomologyClass (q₁ + 1) ⟨ψ₁.1, hψ₁⟩))) +
      cupProduct (p + 1) (q + 1)
        (cohomologyMap ContinuousMap.fst (p + 1) (toCohomologyClass (p + 1) ⟨φ.1, hφ⟩))
        (cohomologyMap ContinuousMap.snd (q + 1) (toCohomologyClass (q + 1) ⟨ψ.1, hψ⟩)) ≠ 0 := by
  have hz_cyc : boundary (X × Y) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) c d) = 0 :=
    boundary_ezShuffle_eq_zero hc_cyc hd_cyc
  rw [cross_class_eq p₁ q₁ ⟨φ₁.1, hφ₁⟩ ⟨ψ₁.1, hψ₁⟩,
    cross_class_eq p q ⟨φ.1, hφ⟩ ⟨ψ.1, hψ⟩,
    cohomologyCast_toCohomologyClass hsum]
  intro hzero
  rw [← map_add] at hzero
  obtain ⟨η, hcoch⟩ := exists_coboundary_of_toCohomologyClass_eq_zero ((p + 1) + q) _ hzero
  simp only [Submodule.coe_add] at hcoch
  have hlhs : evalChain (coboundary (X × Y) ((p + 1) + q) η) (ezShuffle (p + 1) (q + 1) c d) = 0 := by
    rw [evalChain_coboundary, hz_cyc, map_zero]
  rw [hcoch, evalChain_add_left] at hlhs
  have h1 := evalChain_cup_ezShuffle_zero_of_lt hsum hlt φ₁.1 ψ₁ c d
  have h2 := evalChain_cup_ezShuffle_eq φ ψ c d
  have htot := congrArg₂ (· + ·) h1 h2
  dsimp only at htot
  rw [zero_add, hc_eval, hd_eval, mul_one] at htot
  exact one_ne_zero (htot.symm.trans hlhs)

/-- If `u ∈ H^{p+1}(X)` and `v ∈ H^{q+1}(Y)` are nonzero and `q + 1 < q₁ + 1` with
`(p₁ + 1) + (q₁ + 1) = (p + 1) + (q + 1)`, then
`cast(fst^* u₁ ⌣ snd^* v₁) + (fst^* u ⌣ snd^* v) ≠ 0` in `H^{(p+1)+(q+1)}(X × Y)`. -/
theorem cross_sum_ne_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p₁ q₁ : ℕ} (hsum : (p₁ + 1) + (q₁ + 1) = (p + 1) + (q + 1)) (hlt : q + 1 < q₁ + 1)
    (u₁ : SingCohomology X (p₁ + 1)) (v₁ : SingCohomology Y (q₁ + 1))
    (u : SingCohomology X (p + 1)) (v : SingCohomology Y (q + 1))
    (hu : u ≠ 0) (hv : v ≠ 0) :
    cohomologyCast hsum
        (cupProduct (p₁ + 1) (q₁ + 1)
          (cohomologyMap ContinuousMap.fst (p₁ + 1) u₁)
          (cohomologyMap ContinuousMap.snd (q₁ + 1) v₁)) +
      cupProduct (p + 1) (q + 1)
        (cohomologyMap ContinuousMap.fst (p + 1) u)
        (cohomologyMap ContinuousMap.snd (q + 1) v) ≠ 0 := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := exists_normalized_rep p₁ u₁
  obtain ⟨ψ₁, hψ₁, rfl⟩ := exists_normalized_rep q₁ v₁
  obtain ⟨φ, hφ, rfl⟩ := exists_normalized_rep p u
  obtain ⟨ψ, hψ, rfl⟩ := exists_normalized_rep q v
  obtain ⟨c, hc_cyc, hc_eval⟩ := exists_detecting_cycle p ⟨φ.1, hφ⟩ hu
  obtain ⟨d, hd_cyc, hd_eval⟩ := exists_detecting_cycle q ⟨ψ.1, hψ⟩ hv
  exact cross_sum_ne_zero_of_reps hsum hlt φ₁ hφ₁ ψ₁ hψ₁ φ hφ ψ hψ c hc_cyc hc_eval d hd_cyc hd_eval

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1
