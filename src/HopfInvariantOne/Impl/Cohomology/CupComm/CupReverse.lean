import HopfInvariantOne.Specs.CupCommAux
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Cup Product and Vertex Reversal over `ℤ₂` (Card `M3E3`)

Proves `HopfInvariantOne.Specs.CupCommAux.CupReverseBundle`: for all `p, q : ℕ`
and mod 2 singular cochains `φ ∈ C^p(X; ℤ₂)`, `ψ ∈ C^q(X; ℤ₂)`,
```
  reverseCochain (p + q) (cupCochain p q φ ψ)
    = cochainCast (Nat.add_comm q p)
        (cupCochain q p (reverseCochain q ψ) (reverseCochain p φ)).
```
This is the mod 2 specialization of Hatcher, *Algebraic Topology*, §3.2,
Theorem 3.11 (`ρ* φ ⌣ ρ* ψ = (-1)^{pq} ρ*(ψ ⌣ φ)`), where all orientation
signs reduce to `1` in `ℤ₂`.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm.CupReverse

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupCommAux

private lemma toTopMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

private lemma eqToHom_simplex_val {m n : ℕ} (h : m = n) (y : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom y : ℕ) = y.1 := by
  subst h; rfl

private lemma reverse_comp_front (p q : ℕ) :
    (reverseMap (p + q)).comp (frontFaceMap p q) =
      (SimplexCategory.toTop.map
            (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p)))).comp
        ((backFaceMap q p).comp (reverseMap p)) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext k0
  let k : Fin (p + q + 1) := k0
  have hcomp :
      (SimplexCategory.toTop.map
            (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p)))).comp
          (backFaceMap q p) =
        SimplexCategory.toTop.map
          (backSimplexHom q p ≫ eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p))) := by
    rw [backFaceMap, Functor.map_comp]
    rfl
  change (frontFaceMap p q t).1 k.rev =
    (((SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p)))).comp
        (backFaceMap q p)) (reverseMap p t)).1 k
  rw [hcomp, frontFaceMap]
  erw [toTopMap_apply, toTopMap_apply]
  refine (Finset.sum_equiv Fin.revPerm ?_ ?_).symm
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.ext_iff,
      SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    erw [eqToHom_simplex_val (Nat.add_comm q p)]
    change (q + i.1 = k.1) ↔ (i.rev.1 = k.rev.1)
    simp only [Fin.val_rev]
    omega
  · intro i _
    change (reverseMap p t).1 i = t.1 i.rev
    rfl

private lemma reverse_comp_back (p q : ℕ) :
    (reverseMap (p + q)).comp (backFaceMap p q) =
      (SimplexCategory.toTop.map
            (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p)))).comp
        ((frontFaceMap q p).comp (reverseMap q)) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext k0
  let k : Fin (p + q + 1) := k0
  have hcomp :
      (SimplexCategory.toTop.map
            (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p)))).comp
          (frontFaceMap q p) =
        SimplexCategory.toTop.map
          (frontSimplexHom q p ≫ eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p))) := by
    rw [frontFaceMap, Functor.map_comp]
    rfl
  change (backFaceMap p q t).1 k.rev =
    (((SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p)))).comp
        (frontFaceMap q p)) (reverseMap q t)).1 k
  rw [hcomp, backFaceMap]
  erw [toTopMap_apply, toTopMap_apply]
  refine (Finset.sum_equiv Fin.revPerm ?_ ?_).symm
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.ext_iff,
      SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    erw [eqToHom_simplex_val (Nat.add_comm q p)]
    change (j.1 = k.1) ↔ (p + j.rev.1 = k.rev.1)
    simp only [Fin.val_rev]
    omega
  · intro j _
    change (reverseMap q t).1 j = t.1 j.rev
    rfl

theorem cup_reverse {X : Type} [TopologicalSpace X] (p q : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    reverseCochain (p + q) (cupCochain p q φ ψ) =
      cochainCast (Nat.add_comm q p)
        (cupCochain q p (reverseCochain q ψ) (reverseCochain p φ)) := by
  ext σ
  rw [cochainCast_apply]
  change
    φ ((σ.comp (reverseMap (p + q))).comp (frontFaceMap p q)) *
      ψ ((σ.comp (reverseMap (p + q))).comp (backFaceMap p q)) =
    ψ (((σ.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p))))).comp
        (frontFaceMap q p)).comp (reverseMap q)) *
      φ (((σ.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p))))).comp
        (backFaceMap q p)).comp (reverseMap p))
  rw [mul_comm]
  congr 1
  · congr 1
    simp only [ContinuousMap.comp_assoc]
    rw [reverse_comp_back]
  · congr 1
    simp only [ContinuousMap.comp_assoc]
    rw [reverse_comp_front]

/-- Package of `CupReverseBundle` for card `M3E3`. -/
def bundle : CupReverseBundle where
  cup_reverse := cup_reverse

end HopfInvariantOne.Impl.Cohomology.CupComm.CupReverse
