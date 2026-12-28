import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Cup Product Naturality, Unit and Associativity (Card `M3D`)

Proves `HopfInvariantOne.Specs.CohomologyBundles.CupStructBundle` for the mod 2
Alexander–Whitney cup product `cupProduct` of `HopfInvariantOne.Specs.SingularCohomology`,
corresponding to J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics 72 (1960), §1.1 (citing Steenrod [31], Ann. of Math. 48 (1947),
290–320).

All three properties—naturality, left/right unit, and associativity—hold strictly at the
cochain level (`cupCochain`) via elementary `SimplexCategory` face-inclusion identities and
descend directly through the quotient projections `toCohomologyClass`.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupStruct

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

/-! ### Simplex-category face-inclusion identities -/

private lemma eqToHom_simplex_val {m n : ℕ} (h : m = n) (y : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom y : ℕ) = y.1 := by
  subst h; rfl

private lemma frontSimplexHom_val (p q : ℕ) (x : Fin (p + 1)) :
    ((frontSimplexHom p q).toOrderHom x : ℕ) = x.1 := rfl

private lemma backSimplexHom_val (p q : ℕ) (x : Fin (q + 1)) :
    ((backSimplexHom p q).toOrderHom x : ℕ) = p + x.1 := rfl

private lemma backSimplexHom_zero (p : ℕ) :
    backSimplexHom 0 p =
      eqToHom (congrArg SimplexCategory.mk (Nat.zero_add p).symm) := by
  ext x
  erw [backSimplexHom_val 0 p x, eqToHom_simplex_val (Nat.zero_add p).symm x]
  simp

private lemma frontSimplexHom_zero (p : ℕ) :
    frontSimplexHom p 0 = 𝟙 (SimplexCategory.mk p) := by
  ext x
  rfl

private lemma front_comp_front (p q r : ℕ) :
    frontSimplexHom p q ≫ frontSimplexHom (p + q) r =
      frontSimplexHom p (q + r) ≫
        eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [frontSimplexHom_val (p + q) r, frontSimplexHom_val p q,
    eqToHom_simplex_val (Nat.add_assoc p q r).symm, frontSimplexHom_val p (q + r)]

private lemma back_comp_front (p q r : ℕ) :
    backSimplexHom p q ≫ frontSimplexHom (p + q) r =
      frontSimplexHom q r ≫ backSimplexHom p (q + r) ≫
        eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [frontSimplexHom_val (p + q) r, backSimplexHom_val p q,
    eqToHom_simplex_val (Nat.add_assoc p q r).symm, backSimplexHom_val p (q + r),
    frontSimplexHom_val q r]

private lemma back_comp_back (p q r : ℕ) :
    backSimplexHom (p + q) r =
      backSimplexHom q r ≫ backSimplexHom p (q + r) ≫
        eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [backSimplexHom_val (p + q) r,
    eqToHom_simplex_val (Nat.add_assoc p q r).symm, backSimplexHom_val p (q + r),
    backSimplexHom_val q r]
  omega

private lemma comp_toTop_map {X : Type} [TopologicalSpace X] {a b c : SimplexCategory}
    (σ : C(SimplexCategory.toTopObj c, X)) (f : a ⟶ b) (g : b ⟶ c) :
    (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
      σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
  rw [ContinuousMap.comp_assoc, Functor.map_comp]
  rfl

/-! ### Cochain-level identities -/

private lemma cochainPullback_cupCochain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (φ : SingCochain Y p) (ψ : SingCochain Y q) :
    cochainPullback f (p + q) (cupCochain p q φ ψ) =
      cupCochain p q (cochainPullback f p φ) (cochainPullback f q ψ) := by
  ext σ
  simp [cochainPullback, cupCochain, ContinuousMap.comp_assoc]

private lemma cupCochain_one_left {X : Type} [TopologicalSpace X] (p : ℕ)
    (ψ : SingCochain X p) :
    cupCochain 0 p (cohomologyOne X).1 ψ =
      cochainCast (Nat.zero_add p).symm ψ := by
  ext σ
  rw [cochainCast_apply]
  change (1 : ZMod 2) * ψ (σ.comp (backFaceMap 0 p)) = _
  rw [one_mul]
  congr 1
  simp only [backFaceMap, backSimplexHom_zero]

private lemma cupCochain_one_right {X : Type} [TopologicalSpace X] (p : ℕ)
    (φ : SingCochain X p) :
    cupCochain p 0 φ (cohomologyOne X).1 = φ := by
  ext σ
  change φ (σ.comp (frontFaceMap p 0)) * (1 : ZMod 2) = φ σ
  rw [mul_one]
  congr 1
  simp only [frontFaceMap, frontSimplexHom_zero]
  rw [SimplexCategory.toTop.map_id]
  rfl

private lemma cupCochain_assoc {X : Type} [TopologicalSpace X] (p q r : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) (χ : SingCochain X r) :
    cupCochain (p + q) r (cupCochain p q φ ψ) χ =
      cochainCast (Nat.add_assoc p q r).symm
        (cupCochain p (q + r) φ (cupCochain q r ψ χ)) := by
  ext σ
  rw [cochainCast_apply]
  change
    (φ ((σ.comp (frontFaceMap (p + q) r)).comp (frontFaceMap p q)) *
      ψ ((σ.comp (frontFaceMap (p + q) r)).comp (backFaceMap p q))) *
      χ (σ.comp (backFaceMap (p + q) r)) =
    φ ((σ.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm)))).comp
        (frontFaceMap p (q + r))) *
      (ψ (((σ.comp (SimplexCategory.toTop.map
            (eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm)))).comp
          (backFaceMap p (q + r))).comp (frontFaceMap q r)) *
        χ (((σ.comp (SimplexCategory.toTop.map
            (eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm)))).comp
          (backFaceMap p (q + r))).comp (backFaceMap q r)))
  rw [mul_assoc]
  congr 1
  · congr 1
    simp only [frontFaceMap]
    rw [comp_toTop_map, comp_toTop_map, front_comp_front]
  · congr 1
    · congr 1
      simp only [frontFaceMap, backFaceMap]
      rw [comp_toTop_map, comp_toTop_map, comp_toTop_map, back_comp_front, Category.assoc]
    · congr 1
      simp only [backFaceMap]
      rw [comp_toTop_map, comp_toTop_map, back_comp_back, Category.assoc]

/-! ### Cocycle-level helpers and quotient descent -/

private lemma toCohomologyClass_surjective {X : Type} [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (toCohomologyClass (X := X) n) := by
  cases n with
  | zero => exact fun x => ⟨x, rfl⟩
  | succ k => exact Submodule.Quotient.mk_surjective _

private lemma cupCochain_mem_ker {X : Type} [TopologicalSpace X] (p q : ℕ)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary X q)) :
    cupCochain p q φ.1 ψ.1 ∈ LinearMap.ker (coboundary X (p + q)) := by
  change coboundary X (p + q) (cupCochain p q φ.1 ψ.1) = 0
  rw [coboundary_cupCochain, φ.2, ψ.2, LinearMap.map_zero, LinearMap.zero_apply,
    LinearEquiv.map_zero, LinearMap.map_zero, add_zero]

private lemma cochainPullback_mem_ker {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (φ : LinearMap.ker (coboundary Y n)) :
    cochainPullback f n φ.1 ∈ LinearMap.ker (coboundary X n) := by
  change coboundary X n (cochainPullback f n φ.1) = 0
  rw [coboundary_pullback, φ.2, map_zero]

private lemma cochainCast_mem_ker {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (φ : LinearMap.ker (coboundary X m)) :
    cochainCast h φ.1 ∈ LinearMap.ker (coboundary X n) := by
  subst h
  exact φ.2

private lemma cupProduct_toCohomologyClass {X : Type} [TopologicalSpace X] (p q : ℕ)
    (φ : LinearMap.ker (coboundary X p)) (ψ : LinearMap.ker (coboundary X q)) :
    cupProduct p q (toCohomologyClass p φ) (toCohomologyClass q ψ) =
      toCohomologyClass (p + q) ⟨cupCochain p q φ.1 ψ.1, cupCochain_mem_ker p q φ ψ⟩ := by
  cases p <;> cases q <;> rfl

private lemma cohomologyMap_toCohomologyClass {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (φ : LinearMap.ker (coboundary Y n)) :
    cohomologyMap f n (toCohomologyClass n φ) =
      toCohomologyClass n ⟨cochainPullback f n φ.1, cochainPullback_mem_ker f n φ⟩ := by
  cases n <;> rfl

private lemma cohomologyCast_toCohomologyClass {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (φ : LinearMap.ker (coboundary X m)) :
    cohomologyCast h (toCohomologyClass m φ) =
      toCohomologyClass n ⟨cochainCast h φ.1, cochainCast_mem_ker h φ⟩ := by
  subst h
  rfl

/-! ### Main theorems and `CupStructBundle` -/

theorem cupProduct_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q) :
    cohomologyMap f (p + q) (cupProduct p q x y) =
      cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y) := by
  obtain ⟨φ, rfl⟩ := toCohomologyClass_surjective p x
  obtain ⟨ψ, rfl⟩ := toCohomologyClass_surjective q y
  rw [cupProduct_toCohomologyClass, cohomologyMap_toCohomologyClass,
    cohomologyMap_toCohomologyClass, cohomologyMap_toCohomologyClass,
    cupProduct_toCohomologyClass]
  exact congrArg (toCohomologyClass (p + q)) (Subtype.ext (cochainPullback_cupCochain f p q φ.1 ψ.1))

theorem cupProduct_unit (X : Type) [TopologicalSpace X] (p : ℕ) (x : SingCohomology X p) :
    cupProduct 0 p (cohomologyOne X) x = cohomologyCast (Nat.zero_add p).symm x ∧
    cupProduct p 0 x (cohomologyOne X) = x := by
  obtain ⟨φ, rfl⟩ := toCohomologyClass_surjective p x
  constructor
  · change cupProduct 0 p (toCohomologyClass 0 (cohomologyOne X)) (toCohomologyClass p φ) = _
    rw [cupProduct_toCohomologyClass, cohomologyCast_toCohomologyClass]
    congr 1
    apply Subtype.ext
    exact cupCochain_one_left p φ.1
  · change cupProduct p 0 (toCohomologyClass p φ) (toCohomologyClass 0 (cohomologyOne X)) = _
    rw [cupProduct_toCohomologyClass]
    congr 1
    apply Subtype.ext
    exact cupCochain_one_right p φ.1

theorem cupProduct_assoc (X : Type) [TopologicalSpace X] (p q r : ℕ)
    (x : SingCohomology X p) (y : SingCohomology X q) (z : SingCohomology X r) :
    cupProduct (p + q) r (cupProduct p q x y) z =
      cohomologyCast (Nat.add_assoc p q r).symm
        (cupProduct p (q + r) x (cupProduct q r y z)) := by
  obtain ⟨φ, rfl⟩ := toCohomologyClass_surjective p x
  obtain ⟨ψ, rfl⟩ := toCohomologyClass_surjective q y
  obtain ⟨χ, rfl⟩ := toCohomologyClass_surjective r z
  rw [cupProduct_toCohomologyClass, cupProduct_toCohomologyClass,
    cupProduct_toCohomologyClass, cupProduct_toCohomologyClass,
    cohomologyCast_toCohomologyClass]
  congr 1
  apply Subtype.ext
  exact cupCochain_assoc p q r φ.1 ψ.1 χ.1

/-- Card `M3D`: naturality, unit, and associativity of the mod 2 Alexander–Whitney
cup product on singular cohomology. -/
theorem bundle : CupStructBundle where
  natural := cupProduct_natural
  unit := cupProduct_unit
  assoc := cupProduct_assoc

end HopfInvariantOne.Impl.Cohomology.CupStruct
