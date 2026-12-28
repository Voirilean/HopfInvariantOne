import HopfInvariantOne.Specs.CohomologyBundles
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.PathConnected

/-!
# Cohomology Toolkit for the 2-cell complex

Elementary functoriality, homotopy-invariance and rank-one facts for the mod 2
singular cohomology theory of `HopfInvariantOne.Specs.SingularCohomology`.
-/

namespace HopfInvariantOne.Impl.Cohomology.TwoCell

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open scoped Classical

/-! ### Cochain pullback functoriality -/

lemma cochainPullback_id {X : Type} [TopologicalSpace X] (n : ℕ) :
    cochainPullback (ContinuousMap.id X) n = LinearMap.id := by
  ext φ σ
  rfl

lemma cochainPullback_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    cochainPullback (g.comp f) n = (cochainPullback f n).comp (cochainPullback g n) := by
  ext φ σ
  rfl

/-- Pullback of singular cocycles along a continuous map. -/
noncomputable def cocyclePullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) :
    LinearMap.ker (coboundary Y n) →ₗ[ZMod 2] LinearMap.ker (coboundary X n) where
  toFun φ :=
    ⟨cochainPullback f n φ.1, by
      change coboundary X n (cochainPullback f n φ.1) = 0
      rw [coboundary_pullback, φ.2, map_zero]⟩
  map_add' φ ψ := by apply Subtype.ext; simp
  map_smul' r φ := by apply Subtype.ext; simp

@[simp] lemma cohomologyMap_succ_mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (φ : LinearMap.ker (coboundary Y (n + 1))) :
    cohomologyMap f (n + 1) (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (cocyclePullback f (n + 1) φ) := by
  change (Submodule.liftQ _ _ _) (Submodule.Quotient.mk φ) = _
  rw [Submodule.liftQ_apply]
  rfl

lemma cohomologyMap_id (X : Type) [TopologicalSpace X] :
    ∀ n : ℕ, cohomologyMap (ContinuousMap.id X) n = LinearMap.id
  | 0 => by
      apply LinearMap.ext; intro φ
      apply Subtype.ext; ext σ
      rfl
  | n + 1 => by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        rw [cohomologyMap_succ_mk]
        congr 1

lemma cohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    ∀ n : ℕ, cohomologyMap (g.comp f) n =
      (cohomologyMap f n).comp (cohomologyMap g n)
  | 0 => by
      apply LinearMap.ext; intro φ
      apply Subtype.ext; ext σ
      rfl
  | n + 1 => by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        rw [cohomologyMap_succ_mk, LinearMap.comp_apply, cohomologyMap_succ_mk,
          cohomologyMap_succ_mk]
        congr 1

/-! ### Relative cohomology functoriality -/

/-- Pullback of relative cocycles along a map of pairs. -/
noncomputable def relCocyclePullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ) :
    LinearMap.ker (relCoboundary Y B n) →ₗ[ZMod 2] LinearMap.ker (relCoboundary X A n) where
  toFun φ :=
    ⟨⟨cochainPullback f n φ.1.1, by
        intro σ hσ
        apply φ.1.2
        rintro _ ⟨x, rfl⟩
        exact hf (hσ ⟨x, rfl⟩)⟩, by
      apply Subtype.ext
      change coboundary X n (cochainPullback f n φ.1.1) = 0
      have h : coboundary Y n φ.1.1 = 0 := congrArg Subtype.val φ.2
      rw [coboundary_pullback, h, map_zero]⟩
  map_add' φ ψ := by apply Subtype.ext; apply Subtype.ext; simp
  map_smul' r φ := by apply Subtype.ext; apply Subtype.ext; simp

@[simp] lemma relCohomologyMap_succ_mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (φ : LinearMap.ker (relCoboundary Y B (n + 1))) :
    relCohomologyMap f hf (n + 1) (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (relCocyclePullback f hf (n + 1) φ) := by
  change (Submodule.liftQ _ _ _) (Submodule.Quotient.mk φ) = _
  rw [Submodule.liftQ_apply]
  rfl

lemma relCohomologyMap_id (X : Type) [TopologicalSpace X] (A : Set X) :
    ∀ n : ℕ, relCohomologyMap (A := A) (B := A) (ContinuousMap.id X) (fun _ hx => hx) n =
      LinearMap.id
  | 0 => by
      apply LinearMap.ext; intro φ
      apply Subtype.ext; apply Subtype.ext; ext σ
      rfl
  | n + 1 => by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        rw [relCohomologyMap_succ_mk]
        congr 1

lemma relCohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}
    (f : C(X, Y)) (g : C(Y, Z)) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) :
    ∀ n : ℕ, relCohomologyMap (g.comp f) (fun x hx => hg (hf hx)) n =
      (relCohomologyMap f hf n).comp (relCohomologyMap g hg n)
  | 0 => by
      apply LinearMap.ext; intro φ
      apply Subtype.ext; apply Subtype.ext; ext σ
      rfl
  | n + 1 => by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        rw [relCohomologyMap_succ_mk, LinearMap.comp_apply, relCohomologyMap_succ_mk,
          relCohomologyMap_succ_mk]
        congr 1

/-! ### Homotopy invariance consequences -/

lemma cohomologyMap_congr_homotopic (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (n : ℕ) : cohomologyMap f n = cohomologyMap g n := by
  obtain ⟨F⟩ := h
  exact hHI.homotopy_invariance F n

lemma bijective_cohomologyMap_of_homotopyEquiv (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Function.Bijective (cohomologyMap e.toFun n) := by
  have hl := cohomologyMap_congr_homotopic hHI e.left_inv n
  have hr := cohomologyMap_congr_homotopic hHI e.right_inv n
  rw [cohomologyMap_comp] at hl hr
  rw [cohomologyMap_id] at hl hr
  have hinj : Function.Injective (cohomologyMap e.toFun n) := by
    intro x y hxy
    have := congrArg (cohomologyMap e.invFun n) hxy
    have hx := LinearMap.congr_fun hr x
    have hy := LinearMap.congr_fun hr y
    change (cohomologyMap e.invFun n) ((cohomologyMap e.toFun n) x) = x at hx
    change (cohomologyMap e.invFun n) ((cohomologyMap e.toFun n) y) = y at hy
    calc x = (cohomologyMap e.invFun n) ((cohomologyMap e.toFun n) x) := hx.symm
      _ = (cohomologyMap e.invFun n) ((cohomologyMap e.toFun n) y) := this
      _ = y := hy
  refine ⟨hinj, ?_⟩
  intro y
  refine ⟨cohomologyMap e.invFun n y, ?_⟩
  have h := LinearMap.congr_fun hl y
  simpa using h

lemma bijective_cohomologyMap_of_homeomorph (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    Function.Bijective (cohomologyMap e.toContinuousMap n) := by
  refine bijective_cohomologyMap_of_homotopyEquiv hHI
    { toFun := e.toContinuousMap
      invFun := e.symm.toContinuousMap
      left_inv := ?_
      right_inv := ?_ } n
  · have heq : (e.symm.toContinuousMap.comp e.toContinuousMap : C(X, X)) = ContinuousMap.id X := by
      ext x; simp
    simpa [heq] using ContinuousMap.Homotopic.refl (ContinuousMap.id X)
  · have heq : (e.toContinuousMap.comp e.symm.toContinuousMap : C(Y, Y)) = ContinuousMap.id Y := by
      ext y; simp
    simpa [heq] using ContinuousMap.Homotopic.refl (ContinuousMap.id Y)

lemma bijective_relCohomologyMap_of_homeomorph (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {A : Set X} {B : Set Y} (hA : Set.MapsTo e.toContinuousMap A B)
    (hB : Set.MapsTo e.symm.toContinuousMap B A) (n : ℕ) :
    Function.Bijective (relCohomologyMap e.toContinuousMap hA n) := by
  have hleft : relCohomologyMap (e.symm.toContinuousMap.comp e.toContinuousMap)
      (fun x (hx : x ∈ A) => hB (hA hx)) n = LinearMap.id := by
    have heq : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id X := by
      ext x; simp
    have := relCohomologyMap_id X A n
    simpa [heq] using this
  have hright : relCohomologyMap (e.toContinuousMap.comp e.symm.toContinuousMap)
      (fun y (hy : y ∈ B) => hA (hB hy)) n = LinearMap.id := by
    have heq : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id Y := by
      ext y; simp
    have := relCohomologyMap_id Y B n
    simpa [heq] using this
  rw [relCohomologyMap_comp] at hleft hright
  constructor
  · intro x y hxy
    have := congrArg (relCohomologyMap e.symm.toContinuousMap hB n) hxy
    have hx := LinearMap.congr_fun hright x
    have hy := LinearMap.congr_fun hright y
    change (relCohomologyMap e.symm.toContinuousMap hB n)
      ((relCohomologyMap e.toContinuousMap hA n) x) = x at hx
    change (relCohomologyMap e.symm.toContinuousMap hB n)
      ((relCohomologyMap e.toContinuousMap hA n) y) = y at hy
    calc x = relCohomologyMap e.symm.toContinuousMap hB n
          (relCohomologyMap e.toContinuousMap hA n x) := hx.symm
      _ = relCohomologyMap e.symm.toContinuousMap hB n
          (relCohomologyMap e.toContinuousMap hA n y) := this
      _ = y := hy
  · intro y
    refine ⟨relCohomologyMap e.symm.toContinuousMap hB n y, ?_⟩
    have h := LinearMap.congr_fun hleft y
    simpa using h

/-! ### Cohomology of `PUnit.{1}` -/

/-- The unique singular `n`-simplex in `PUnit.{1}`. -/
def punitSimplex (n : ℕ) : SingSimplex PUnit.{1} n :=
  ContinuousMap.const (StdSimplex n) PUnit.unit

lemma punitSimplex_unique (n : ℕ) (σ : SingSimplex PUnit.{1} n) : σ = punitSimplex n := by
  ext t

/-- Evaluation at the unique singular simplex identifies `C^n(PUnit.{1}; ℤ₂)` with `ℤ₂`. -/
noncomputable def punitCochainEquiv (n : ℕ) :
    SingCochain PUnit.{1} n ≃ₗ[ZMod 2] ZMod 2 where
  toFun φ := φ (punitSimplex n)
  invFun c := fun _ => c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    ext σ
    rw [punitSimplex_unique n σ]
  right_inv _ := rfl

lemma punit_coboundary_eval (n : ℕ) (φ : SingCochain PUnit.{1} n) :
    (coboundary PUnit.{1} n φ) (punitSimplex (n + 1)) =
      ((n + 2 : ℕ) : ZMod 2) * φ (punitSimplex n) := by
  change (∑ i : Fin (n + 2), φ ((punitSimplex (n + 1)).comp (faceMap i))) = _
  have hcomp : ∀ i : Fin (n + 2),
      (punitSimplex (n + 1)).comp (faceMap i) = punitSimplex n := fun i => by
    ext t
  calc (∑ i : Fin (n + 2), φ ((punitSimplex (n + 1)).comp (faceMap i)))
      = ∑ _i : Fin (n + 2), φ (punitSimplex n) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcomp i]
    _ = ((n + 2 : ℕ) : ZMod 2) * φ (punitSimplex n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma zmod2_natCast_add_two (n : ℕ) : ((n + 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, add_zero]

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- `H^0(PUnit.{1}; ℤ₂) ≅ ℤ₂`. -/
noncomputable def punitH0Equiv :
    SingCohomology PUnit.{1} 0 ≃ₗ[ZMod 2] ZMod 2 where
  toFun := fun φ => φ.1 (punitSimplex 0)
  invFun := fun c =>
    ⟨fun _ => c, by
      ext σ
      change (∑ i : Fin 2, c) = 0
      rw [Fin.sum_univ_two]
      exact CharTwo.add_self_eq_zero c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    apply Subtype.ext
    ext σ
    rw [punitSimplex_unique 0 σ]
  right_inv _ := rfl

lemma finrank_punit_H0 : Module.finrank (ZMod 2) (SingCohomology PUnit.{1} 0) = 1 := by
  rw [LinearEquiv.finrank_eq punitH0Equiv]
  exact Module.finrank_self (ZMod 2)

/-- For `n ≥ 1`, `H^n(PUnit.{1}; ℤ₂)` is trivial. -/
lemma punit_H_subsingleton : ∀ n : ℕ, 1 ≤ n → Subsingleton (SingCohomology PUnit.{1} n)
  | 0, h => absurd h (by omega)
  | n + 1, _ => by
      constructor
      intro a b
      induction a using Submodule.Quotient.induction_on with
      | _ c =>
        induction b using Submodule.Quotient.induction_on with
        | _ d =>
          suffices hzero : ∀ e : LinearMap.ker (coboundary PUnit.{1} (n + 1)),
              Submodule.Quotient.mk e = (0 : SingCohomology PUnit.{1} (n + 1)) by
            rw [hzero c, hzero d]
          intro c
          rw [Submodule.Quotient.mk_eq_zero]
          -- Let a be the value of the cocycle c at the unique simplex.
          let a : ZMod 2 := c.1 (punitSimplex (n + 1))
          -- Cocycle condition: ((n+1) : ZMod 2) * a = 0.
          have hc : ((n + 1 : ℕ) : ZMod 2) * a = 0 := by
            have hzero : coboundary PUnit.{1} (n + 1) c.1 = 0 := by
              simpa [LinearMap.mem_ker] using c.2
            have h' : (coboundary PUnit.{1} (n + 1) c.1) (punitSimplex (n + 2)) = 0 := by
              rw [hzero]; rfl
            rw [punit_coboundary_eval, zmod2_natCast_add_two] at h'
            simpa [a, Nat.cast_add, Nat.cast_one, add_comm] using h'
          rcases zmod2_eq_zero_or_one ((n : ZMod 2)) with hn0 | hn1
          · -- n even: coefficient of δⁿ is 0; then a = 0 and ψ = 0 works.
            have hn1' : ((n + 1 : ℕ) : ZMod 2) = 1 := by
              push_cast; rw [hn0]; norm_num
            have ha : a = 0 := by
              rw [hn1', one_mul] at hc
              exact hc
            let ψ : SingCochain PUnit.{1} n := fun _ => 0
            have hψ : coboundary PUnit.{1} n ψ = c.1 := by
              apply (punitCochainEquiv (n + 1)).injective
              have h1 : punitCochainEquiv (n + 1) (coboundary PUnit.{1} n ψ) = 0 := by
                change (coboundary PUnit.{1} n ψ) (punitSimplex (n + 1)) = 0
                rw [punit_coboundary_eval, zmod2_natCast_add_two, hn0]
                simp [ψ]
              have h2 : punitCochainEquiv (n + 1) c.1 = a := rfl
              rw [h1, h2, ha]
            exact ⟨ψ, Subtype.ext hψ⟩
          · -- n odd: coefficient of δⁿ is 1; take ψ constant equal to a.
            let ψ : SingCochain PUnit.{1} n := fun _ => a
            have hψ : coboundary PUnit.{1} n ψ = c.1 := by
              apply (punitCochainEquiv (n + 1)).injective
              change (coboundary PUnit.{1} n ψ) (punitSimplex (n + 1)) = c.1 (punitSimplex (n + 1))
              rw [punit_coboundary_eval, zmod2_natCast_add_two, hn1]
              simp [ψ, a]
            exact ⟨ψ, Subtype.ext hψ⟩

/-! ### The unit class and nonzero classes in degree zero -/

lemma cohomologyOne_ne_zero (X : Type) [TopologicalSpace X] [Nonempty X] :
    cohomologyOne X ≠ 0 := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let σ : SingSimplex X 0 := ContinuousMap.const (StdSimplex 0) x
  have h1 : (cohomologyOne X).1 σ = (0 : SingCohomology X 0).1 σ := by
    rw [h]
  change (1 : ZMod 2) = 0 at h1
  norm_num at h1

lemma cohomologyMap_zero_cohomologyOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext
  ext σ
  rfl

/-! ### Transport along linear equivalences -/

lemma subsingleton_of_linearEquiv {R V W : Type} [Semiring R] [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) (h : Subsingleton W) : Subsingleton V :=
  ⟨fun a b => e.injective (@Subsingleton.elim W h _ _)⟩

lemma finrank_eq_of_linearEquiv {R V W : Type} [Semiring R] [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) :
    Module.finrank R V = Module.finrank R W :=
  LinearEquiv.finrank_eq e

/-- A nonzero linear map between 1-dimensional spaces is bijective. -/
lemma bijective_of_finrank_one_of_ne_zero {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W)
    (hV : Module.finrank (ZMod 2) V = 1) (hW : Module.finrank (ZMod 2) W = 1)
    (hf : f ≠ 0) : Function.Bijective f := by
  have hex : ∃ v0, f v0 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    apply LinearMap.ext
    intro x
    exact h x
  obtain ⟨v0, hv0⟩ := hex
  constructor
  · intro x y hxy
    by_contra hne
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hspan : Submodule.span (ZMod 2) {x - y} = ⊤ :=
      (finrank_eq_one_iff_of_nonzero (x - y) hdiff).mp hV
    have hmem : v0 ∈ Submodule.span (ZMod 2) {x - y} := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcv : v0 = c • (x - y) := hc.symm
    have hzero : f v0 = 0 := by
      calc f v0 = f (c • (x - y)) := by rw [hcv]
        _ = c • f (x - y) := by rw [map_smul]
        _ = 0 := by rw [map_sub, hxy, sub_self, smul_zero]
    exact hv0 hzero
  · intro y
    have hspan : Submodule.span (ZMod 2) {f v0} = ⊤ :=
      (finrank_eq_one_iff_of_nonzero (f v0) hv0).mp hW
    have hy : y ∈ Submodule.span (ZMod 2) {f v0} := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c • v0, ?_⟩
    rw [map_smul, hc]

/-! ### Homeomorphism invariance of finrank and subsingleton -/

lemma homeomorph_finrank_eq (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    Module.finrank (ZMod 2) (SingCohomology X n) =
      Module.finrank (ZMod 2) (SingCohomology Y n) := by
  let L : SingCohomology Y n ≃ₗ[ZMod 2] SingCohomology X n :=
    LinearEquiv.ofBijective (cohomologyMap e.toContinuousMap n)
      (bijective_cohomologyMap_of_homeomorph hHI e n)
  exact LinearEquiv.finrank_eq L.symm

lemma homeomorph_subsingleton (hHI : HomotopyInvarianceBundle)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ)
    (h : Subsingleton (SingCohomology Y n)) : Subsingleton (SingCohomology X n) := by
  let L : SingCohomology Y n ≃ₗ[ZMod 2] SingCohomology X n :=
    LinearEquiv.ofBijective (cohomologyMap e.toContinuousMap n)
      (bijective_cohomologyMap_of_homeomorph hHI e n)
  exact subsingleton_of_linearEquiv (R := ZMod 2)
    (V := SingCohomology X n) (W := SingCohomology Y n) L.symm h

/-- The homeomorphism between `Unit` and `PUnit.{1}`. -/
def unitHomeoPunit : Unit ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ()
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

lemma finrank_unit_cohomology_eq_punit (hHI : HomotopyInvarianceBundle) (n : ℕ) :
    Module.finrank (ZMod 2) (SingCohomology Unit n) =
      Module.finrank (ZMod 2) (SingCohomology PUnit.{1} n) :=
  homeomorph_finrank_eq hHI unitHomeoPunit n

lemma unit_subsingleton_iff_punit (hHI : HomotopyInvarianceBundle) (n : ℕ)
    (h : Subsingleton (SingCohomology PUnit.{1} n)) : Subsingleton (SingCohomology Unit n) :=
  homeomorph_subsingleton hHI unitHomeoPunit n h

/-! ### Cohomology of contractible spaces -/

lemma finrank_cohomology_zero_of_contractible (hHI : HomotopyInvarianceBundle)
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    Module.finrank (ZMod 2) (SingCohomology X 0) = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let L : SingCohomology Unit 0 ≃ₗ[ZMod 2] SingCohomology X 0 :=
    LinearEquiv.ofBijective (cohomologyMap e.toFun 0)
      (bijective_cohomologyMap_of_homotopyEquiv hHI e 0)
  rw [← LinearEquiv.finrank_eq L, finrank_unit_cohomology_eq_punit hHI 0]
  exact finrank_punit_H0

lemma subsingleton_cohomology_of_contractible (hHI : HomotopyInvarianceBundle)
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (SingCohomology X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let L : SingCohomology Unit n ≃ₗ[ZMod 2] SingCohomology X n :=
    LinearEquiv.ofBijective (cohomologyMap e.toFun n)
      (bijective_cohomologyMap_of_homotopyEquiv hHI e n)
  exact subsingleton_of_linearEquiv (R := ZMod 2)
    (V := SingCohomology X n) (W := SingCohomology Unit n) L.symm
    (unit_subsingleton_iff_punit hHI n (punit_H_subsingleton n hn))

lemma subsingleton_finrank_zero_zmod2 {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Subsingleton V] : Module.finrank (ZMod 2) V = 0 := by
  classical
  rw [Module.finrank_zero_iff]
  infer_instance
