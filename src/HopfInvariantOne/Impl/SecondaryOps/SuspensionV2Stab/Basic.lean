import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Specs.SuspensionV2StabAux
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.CircleH2
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.ProdInj
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.CrossLift

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SuspensionV2StabAux
open HopfInvariantOne.Impl.SteenrodSquares.Adem

private lemma sq_pos_circle_eq_zero (S : SteenrodSquareOperations)
    (hS : SteenrodSquaresAxioms S) (e : SingCohomology PinchedCircle 1)
    (j : ℕ) (hj : 1 ≤ j) : S.sq j 1 e = 0 := by
  by_cases h1 : j = 1
  · subst h1
    haveI : Subsingleton (SingCohomology PinchedCircle 2) := circle_h2_zero
    exact Subsingleton.elim _ _
  · exact hS.sq_instability j e (by omega)

private lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : SingCohomology Y m₁) :
    cohomologyMap f m₂ (cohomologyCast h y) = cohomologyCast h (cohomologyMap f m₁ y) := by
  subst h; rfl

private lemma cupProduct_sq_zero_right (S : SteenrodSquareOperations)
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X]
    {p q j m : ℕ} (hj : j = 0) (h1 : p + (q + j) = m) (h2 : p + q = m)
    (a : SingCohomology X p) (b : SingCohomology X q) :
    cohomologyCast h1 (cupProduct p (q + j) a (S.sq j q b)) =
      cohomologyCast h2 (cupProduct p q a b) := by
  subst hj
  rw [hS.sq_zero q b]
  rfl

private lemma subsingleton_cohomology_of_isEmpty {X : Type} [TopologicalSpace X]
    (hX : IsEmpty X) (n : ℕ) : Subsingleton (SingCohomology X n) := by
  have hsimp : IsEmpty (SingSimplex X n) := by
    refine ⟨fun σ => ?_⟩
    let pt : SimplexCategory.toTopObj (SimplexCategory.mk n) :=
      ⟨fun i : Fin (n + 1) => if i = 0 then (1 : NNReal) else 0,
       by change ∑ i : Fin (n + 1), (if i = 0 then (1 : NNReal) else 0) = 1; simp⟩
    exact hX.false (σ pt)
  haveI : Subsingleton (SingCochain X n) := by
    constructor
    intro f g
    funext σ
    exact hsimp.elim σ
  cases n with
  | zero => exact inferInstanceAs (Subsingleton (LinearMap.ker (coboundary X 0)))
  | succ m =>
    change Subsingleton
      (LinearMap.ker (coboundary X (m + 1)) ⧸ LinearMap.range (coboundaryToKer X m))
    constructor
    intro a b
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (coboundaryToKer X m)))
      (Subsingleton.elim u v)

theorem suspCohomMap_sq :
    ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
      ∀ {X : Type} [TopologicalSpace X] (k n : ℕ), 1 ≤ n →
        ∀ (x : SingCohomology X n),
        cohomologyCast (by omega : n + k + 1 = n + 1 + k)
            (suspCohomMap (X := X) (n + k) (S.sq k n x))
          = S.sq k (n + 1) (suspCohomMap (X := X) n x) := by
  intro S hS X _ k n hn x
  by_cases hne : Nonempty X
  · obtain ⟨e, hlift⟩ := susp_cross_lift
    obtain ⟨y₁, hy₁_susp, hy₁_prod⟩ := hlift hne n hn x
    obtain ⟨y₂, hy₂_susp, hy₂_prod⟩ := hlift hne (n + k) (by omega) (S.sq k n x)
    have hsq_y₁ : cohomologyCast (by omega : n + k + 1 = n + 1 + k) y₂ =
        S.sq k (n + 1) y₁ := by
      apply pinchedFromProd_injective hne (n + 1 + k) (by omega)
      rw [← hS.natural k (pinchedFromProd X) (n + 1) y₁, hy₁_prod]
      rw [hS.sq_cartan k n 1 (cohomologyMap ContinuousMap.fst n x)
            (cohomologyMap ContinuousMap.snd 1 e)]
      rw [Finset.sum_eq_single k]
      · rw [dif_pos (le_refl k)]
        rw [cohomologyMap_cast, hy₂_prod, hS.natural k ContinuousMap.fst n x]
        exact (cupProduct_sq_zero_right S hS (Nat.sub_self k) _ _ _ _).symm
      · intro i hi hik
        have hik' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [dif_pos hik']
        have hpos : 1 ≤ k - i := by omega
        rw [hS.natural (k - i) ContinuousMap.snd 1 e,
            sq_pos_circle_eq_zero S hS e (k - i) hpos, map_zero, map_zero, map_zero]
      · intro hk; exfalso; exact hk (Finset.mem_range.mpr (by omega))
    have hpull := congrArg (cohomologyMap (pinchedFromSusp X) (n + 1 + k)) hsq_y₁
    rw [← hS.natural k (pinchedFromSusp X) (n + 1) y₁, hy₁_susp,
        cohomologyMap_cast, hy₂_susp] at hpull
    exact hpull
  · have hE : IsEmpty X := not_nonempty_iff.mp hne
    haveI : Subsingleton (SingCohomology X n) := subsingleton_cohomology_of_isEmpty hE n
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp only [map_zero]

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab
