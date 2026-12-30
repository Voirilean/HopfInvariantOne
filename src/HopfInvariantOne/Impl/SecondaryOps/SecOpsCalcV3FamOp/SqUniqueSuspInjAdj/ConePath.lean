import Mathlib.Topology.Homotopy.Contractible
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

/-!
# Contractibility of `Cone X` and `PathSpace B b₀`, and Base Homeomorphism `X ≃ₜ coneBase X`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

noncomputable section

private lemma continuous_unitInterval_mul' {Y : Type*} [TopologicalSpace Y]
    {f g : Y → unitInterval} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => f y * g y) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg)) _

/-- `Cone X` is contractible whenever `X` is nonempty. -/
lemma contractibleSpace_cone {X : Type} [TopologicalSpace X] (x₀ : X) :
    ContractibleSpace (Cone X) := by
  let apex : Cone X := Quot.mk (ConeRel X) (x₀, 0)
  let Fraw : C((X × unitInterval) × unitInterval, Cone X) :=
    ⟨fun q => Quot.mk (ConeRel X) (q.1.1, q.2 * q.1.2),
      continuous_quot_mk.comp
        ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_unitInterval_mul' continuous_snd (continuous_snd.comp continuous_fst)))⟩
  let F : C(Cone X, C(unitInterval, Cone X)) :=
    ⟨Quot.lift (ContinuousMap.curry Fraw) (fun _ _ h => by
        cases h with
        | zero x x' =>
          ext s
          change Quot.mk (ConeRel X) (x, s * 0) = Quot.mk (ConeRel X) (x', s * 0)
          rw [mul_zero]
          exact Quot.sound (ConeRel.zero x x')),
      continuous_quot_lift _ (ContinuousMap.curry Fraw).continuous⟩
  have hH : ContinuousMap.Homotopy
      ((ContinuousMap.const Unit apex).comp (ContinuousMap.const (Cone X) ()))
      (ContinuousMap.id (Cone X)) :=
    { toFun := fun p => F p.2 p.1
      continuous_toFun :=
        continuous_eval.comp ((F.continuous.comp continuous_snd).prod_mk continuous_fst)
      map_zero_left := fun c => by
        refine Quot.inductionOn c ?_
        intro ⟨x, t⟩
        simp only [F, Fraw, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.const_apply, zero_mul]
        exact Quot.sound (ConeRel.zero x x₀)
      map_one_left := fun c => by
        refine Quot.inductionOn c ?_
        intro ⟨x, t⟩
        simp only [F, Fraw, ContinuousMap.coe_mk, ContinuousMap.curry_apply,
          ContinuousMap.id_apply, one_mul] }
  exact ⟨⟨{ toFun := ContinuousMap.const (Cone X) ()
            invFun := ContinuousMap.const Unit apex
            left_inv := ⟨hH⟩
            right_inv := by
              have hEq : (ContinuousMap.const (Cone X) ()).comp (ContinuousMap.const Unit apex) =
                  ContinuousMap.id Unit := by ext u
              rw [hEq] }⟩⟩

/-- The based path space `PathSpace B b₀` is contractible. -/
instance contractibleSpace_pathSpace (B : Type) [TopologicalSpace B] (b₀ : B) :
    ContractibleSpace (PathSpace B b₀) := by
  let c0 : PathSpace B b₀ := ⟨ContinuousMap.const unitInterval b₀, rfl⟩
  let Graw : C((unitInterval × PathSpace B b₀) × unitInterval, B) :=
    ⟨fun q => q.1.2.1 (q.1.1 * q.2),
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
          (continuous_unitInterval_mul' (continuous_fst.comp continuous_fst) continuous_snd))⟩
  let Hfun : unitInterval × PathSpace B b₀ → PathSpace B b₀ :=
    fun p =>
      ⟨ContinuousMap.curry Graw p, by
        change p.2.1 (p.1 * 0) = b₀
        rw [mul_zero]
        exact p.2.2⟩
  have hH : ContinuousMap.Homotopy
      ((ContinuousMap.const Unit c0).comp (ContinuousMap.const (PathSpace B b₀) ()))
      (ContinuousMap.id (PathSpace B b₀)) :=
    { toFun := Hfun
      continuous_toFun := (ContinuousMap.curry Graw).continuous.subtype_mk _
      map_zero_left := fun α => by
        apply Subtype.ext; ext t
        change α.1 (0 * t) = b₀
        rw [zero_mul]
        exact α.2
      map_one_left := fun α => by
        apply Subtype.ext; ext t
        change α.1 (1 * t) = α.1 t
        rw [one_mul] }
  exact ⟨⟨{ toFun := ContinuousMap.const (PathSpace B b₀) ()
            invFun := ContinuousMap.const Unit c0
            left_inv := ⟨hH⟩
            right_inv := by
              have hEq : (ContinuousMap.const (PathSpace B b₀) ()).comp (ContinuousMap.const Unit c0) =
                  ContinuousMap.id Unit := by ext u
              rw [hEq] }⟩⟩

private lemma coneRel_pos_iff {X : Type} {u v : X × unitInterval}
    (h : Relation.EqvGen (ConeRel X) u v) :
    (0 : ℝ) < u.2.1 ↔ (0 : ℝ) < v.2.1 := by
  induction h with
  | rel _ _ hr => cases hr; simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

private lemma coneRel_eq_of_pos {X : Type} {u v : X × unitInterval}
    (h : Relation.EqvGen (ConeRel X) u v) (hu : (0 : ℝ) < u.2.1) : u = v := by
  induction h with
  | rel _ _ hr => cases hr; exact absurd hu (by simp)
  | refl => rfl
  | symm a b hab ih => exact (ih ((coneRel_pos_iff hab).mpr hu)).symm
  | trans a b c hab hbc iha ihb =>
    have h1 := iha hu
    rw [h1] at hu
    exact h1.trans (ihb hu)

/-- Canonical homeomorphism `X ≃ₜ coneBase X` sending `x ↦ [x, 1]`. -/
def coneBaseHomeo (X : Type) [TopologicalSpace X] : X ≃ₜ coneBase X where
  toFun x := ⟨Quot.mk (ConeRel X) (x, 1), ⟨x, rfl⟩⟩
  invFun c := Classical.choose c.2
  left_inv x := by
    have h := Classical.choose_spec
      (⟨x, rfl⟩ : ∃ x' : X, Quot.mk (ConeRel X) (x, 1) = Quot.mk (ConeRel X) (x', 1))
    have heq := coneRel_eq_of_pos (Quot.eqvGen_exact h) (by norm_num)
    exact (Prod.mk.inj heq).1.symm
  right_inv c := Subtype.ext (Classical.choose_spec c.2).symm
  continuous_toFun :=
    (continuous_quot_mk.comp (continuous_id.prod_mk continuous_const)).subtype_mk _
  continuous_invFun := by
    rw [continuous_def]
    intro V hV
    let W : Set (Cone X) :=
      { c | ∀ x t, c = Quot.mk (ConeRel X) (x, t) → x ∈ V ∧ (0 : ℝ) < t.1 }
    have hW_open : IsOpen W := by
      rw [isOpen_coinduced]
      have hpre : Quot.mk (ConeRel X) ⁻¹' W = V ×ˢ { t : unitInterval | (0 : ℝ) < t.1 } := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, W, Set.mem_setOf_eq, Set.mem_prod]
        constructor
        · intro h; exact h x t rfl
        · rintro ⟨hxV, htpos⟩ x' t' hEq
          have heq := coneRel_eq_of_pos (Quot.eqvGen_exact hEq) htpos
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hxV, htpos⟩
      rw [hpre]
      exact hV.prod (isOpen_lt continuous_const continuous_subtype_val)
    have hpre_sub : (fun c : coneBase X => Classical.choose c.2) ⁻¹' V =
        Subtype.val ⁻¹' W := by
      ext ⟨c, hc⟩
      simp only [Set.mem_preimage, W, Set.mem_setOf_eq]
      constructor
      · intro hVmem x t hct
        have hc_eq : Quot.mk (ConeRel X) (Classical.choose hc, 1) = Quot.mk (ConeRel X) (x, t) :=
          (Classical.choose_spec hc).symm.trans hct
        have heq := coneRel_eq_of_pos (Quot.eqvGen_exact hc_eq) (by norm_num)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hVmem, by norm_num⟩
      · intro h
        exact (h (Classical.choose hc) 1 (Classical.choose_spec hc)).1
    rw [hpre_sub]
    exact hW_open.preimage continuous_subtype_val

/-- Restrict a map of pairs `f : (X, A) → (Y, B)` to `A → B`. -/
def restrictPair {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) where
  toFun a := ⟨f a.1, hf a.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk (fun a => hf a.2)

/-- The adjoint map `adjMap ε x₀ : X → Ω_{b₀, b₁} B` sending `x ↦ (s ↦ ε [x, s])`. -/
def adjMap {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ : X) :
    C(X, PathFiber B (ε (suspSouth x₀)) (ε (suspNorth x₀))) :=
  (restrictPair (coneToPath ε x₀) (coneToPath_mapsTo ε x₀)).comp (coneBaseHomeo X : C(X, coneBase X))

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
