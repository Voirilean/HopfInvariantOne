import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.CupCommAux

/-!
# Descent of Vertex-Reversal Homotopy Data to `CupCommBundle` (`M3E4`)

Given:
* `h1 : ReverseChainMapBundle` (`ρ` commutes with `δ`),
* `h2 : ReverseHomotopyBundle` (`ρ` is cochain-homotopic to `id` in positive degrees),
* `h3 : CupReverseBundle` (`ρ(φ ⌣ ψ) = cochainCast (Nat.add_comm q p) (ρ(ψ) ⌣ ρ(φ))`),

we prove `CupCommBundle`: graded commutativity `x ⌣ y = cohomologyCast (Nat.add_comm q p) (y ⌣ x)`
on mod 2 singular cohomology `SingCohomology X`.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm.Descent

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.CupCommAux

private lemma reverseCochain_zero_eq_id {X : Type} [TopologicalSpace X] (φ : SingCochain X 0) :
    reverseCochain 0 φ = φ := by
  funext σ
  change φ (σ.comp (reverseMap 0)) = φ σ
  congr 1
  ext1 t
  apply congrArg σ
  apply Subtype.ext
  funext i
  change t.1 i.rev = t.1 i
  have hi : i.rev = i := by
    ext
    have hlt : i.1 < 1 := i.isLt
    simp only [Fin.val_rev, SimplexCategory.len_mk]
    omega
  rw [hi]

private noncomputable def reverseCocycle {X : Type} [TopologicalSpace X]
    (h1 : ReverseChainMapBundle) (n : ℕ) (φ : LinearMap.ker (coboundary X n)) :
    LinearMap.ker (coboundary X n) :=
  ⟨reverseCochain n φ.1, by
    change coboundary X n (reverseCochain n φ.1) = 0
    rw [h1.comm_coboundary n φ.1, φ.2, map_zero]⟩

private lemma toCohomologyClass_reverseCocycle {X : Type} [TopologicalSpace X]
    (h1 : ReverseChainMapBundle) (h2 : ReverseHomotopyBundle) :
    ∀ (n : ℕ) (φ : LinearMap.ker (coboundary X n)),
      toCohomologyClass n (reverseCocycle h1 n φ) = toCohomologyClass n φ
  | 0, φ => by
      change reverseCocycle h1 0 φ = φ
      apply Subtype.ext
      exact reverseCochain_zero_eq_id φ.1
  | n + 1, φ => by
      rcases h2.homotopy (X := X) with ⟨H, hH⟩
      change Submodule.Quotient.mk (reverseCocycle h1 (n + 1) φ) = Submodule.Quotient.mk φ
      rw [Submodule.Quotient.eq]
      refine ⟨H n φ.1, ?_⟩
      apply Subtype.ext
      have hrel := hH n φ.1
      have hφ0 : coboundary X (n + 1) φ.1 = 0 := φ.2
      rw [hφ0, map_zero, add_zero] at hrel
      change coboundary X n (H n φ.1) = reverseCochain (n + 1) φ.1 - φ.1
      rw [← hrel]
      funext σ
      change reverseCochain (n + 1) φ.1 σ + φ.1 σ = reverseCochain (n + 1) φ.1 σ - φ.1 σ
      exact (CharTwo.sub_eq_add _ _).symm

private lemma toCohomologyClass_surjective {X : Type} [TopologicalSpace X] :
    ∀ (n : ℕ) (x : SingCohomology X n),
      ∃ φ : LinearMap.ker (coboundary X n), toCohomologyClass n φ = x
  | 0, x => ⟨x, rfl⟩
  | _ + 1, x => Submodule.Quotient.mk_surjective _ x

private noncomputable def cupCocycleOf {X : Type} [TopologicalSpace X] (p q : ℕ)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary X q)) :
    LinearMap.ker (coboundary X (p + q)) :=
  ⟨cupCochain p q φ.1 ψ.1, by
    change coboundary X (p + q) (cupCochain p q φ.1 ψ.1) = 0
    rw [coboundary_cupCochain, φ.2, ψ.2, LinearMap.map_zero, LinearMap.zero_apply,
      LinearEquiv.map_zero, LinearMap.map_zero, add_zero]⟩

private lemma cupProduct_toCohomologyClass {X : Type} [TopologicalSpace X] :
    ∀ (p q : ℕ) (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary X q)),
      cupProduct p q (toCohomologyClass p φ) (toCohomologyClass q ψ) =
        toCohomologyClass (p + q) (cupCocycleOf p q φ ψ)
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, _, _ => rfl

private lemma cohomologyCast_toCohomologyClass {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (z : LinearMap.ker (coboundary X m))
    (w : LinearMap.ker (coboundary X n)) (hw : w.1 = cochainCast h z.1) :
    cohomologyCast h (toCohomologyClass m z) = toCohomologyClass n w := by
  subst h
  have hzw : z = w := Subtype.ext hw.symm
  subst hzw
  rfl

/-- The bundled proof of `CupCommBundle` from `M3E1`, `M3E2`, `M3E3` (`M3E4`). -/
theorem bundle
    (h1 : ReverseChainMapBundle)
    (h2 : ReverseHomotopyBundle)
    (h3 : CupReverseBundle) :
    CupCommBundle where
  comm := by
    intro X _ p q x y
    rcases toCohomologyClass_surjective p x with ⟨φ, rfl⟩
    rcases toCohomologyClass_surjective q y with ⟨ψ, rfl⟩
    have hstep1 :
        cupProduct p q (toCohomologyClass p φ) (toCohomologyClass q ψ) =
          toCohomologyClass (p + q) (cupCocycleOf p q φ ψ) :=
      cupProduct_toCohomologyClass p q φ ψ
    have hstep2 :
        toCohomologyClass (p + q) (cupCocycleOf p q φ ψ) =
          toCohomologyClass (p + q) (reverseCocycle h1 (p + q) (cupCocycleOf p q φ ψ)) :=
      (toCohomologyClass_reverseCocycle h1 h2 (p + q) (cupCocycleOf p q φ ψ)).symm
    have hstep3 :
        toCohomologyClass (p + q) (reverseCocycle h1 (p + q) (cupCocycleOf p q φ ψ)) =
          cohomologyCast (Nat.add_comm q p)
            (toCohomologyClass (q + p)
              (cupCocycleOf q p (reverseCocycle h1 q ψ) (reverseCocycle h1 p φ))) := by
      symm
      exact cohomologyCast_toCohomologyClass (Nat.add_comm q p)
        (cupCocycleOf q p (reverseCocycle h1 q ψ) (reverseCocycle h1 p φ))
        (reverseCocycle h1 (p + q) (cupCocycleOf p q φ ψ))
        (h3.cup_reverse p q φ.1 ψ.1)
    have hstep4 :
        toCohomologyClass (q + p)
            (cupCocycleOf q p (reverseCocycle h1 q ψ) (reverseCocycle h1 p φ)) =
          cupProduct q p (toCohomologyClass q (reverseCocycle h1 q ψ))
            (toCohomologyClass p (reverseCocycle h1 p φ)) :=
      (cupProduct_toCohomologyClass q p (reverseCocycle h1 q ψ) (reverseCocycle h1 p φ)).symm
    have hstep5 :
        cupProduct q p (toCohomologyClass q (reverseCocycle h1 q ψ))
            (toCohomologyClass p (reverseCocycle h1 p φ)) =
          cupProduct q p (toCohomologyClass q ψ) (toCohomologyClass p φ) := by
      rw [toCohomologyClass_reverseCocycle h1 h2 q ψ,
        toCohomologyClass_reverseCocycle h1 h2 p φ]
    rw [hstep1, hstep2, hstep3, hstep4, hstep5]

end HopfInvariantOne.Impl.Cohomology.CupComm.Descent
