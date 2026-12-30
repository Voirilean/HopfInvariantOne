import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.FundCoho
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.BasedLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.CylinderExt

/-!
# Entry Point for `M10M_SQFAM_EM_HOM_PIN_DEG`

Proves `EMSpacePiNDegModTwoStatement`: for every `n ≥ 1` and continuous self-map
`φ : C(Sphere n, Sphere n)`, the composition `(emFundSphereMap n hn).comp φ` is homotopic
either to `ContinuousMap.const (Sphere n) (emBasepoint n)` or to `emFundSphereMap n hn`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo

private lemma emCocycle0_const_aux {d : ℕ} (c : EMCocycle 0 d)
    (α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk d) :
    c.1 α = c.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := by
  let edge : SimplexCategory.mk 1 ⟶ SimplexCategory.mk d :=
    SimplexCategory.mkHom ⟨fun i => if i = 0 then 0 else α.toOrderHom 0, by
      intro i j hij; dsimp only
      by_cases hi : i = 0
      · rw [if_pos hi]; exact Fin.zero_le _
      · have hj : j ≠ 0 := fun h0 => hi (Fin.le_zero_iff.mp (h0 ▸ hij))
        rw [if_neg hi, if_neg hj]⟩
  have hcoc := c.2.2 edge
  rw [Fin.sum_univ_two] at hcoc
  have hd0 : SimplexCategory.δ 0 ≫ edge = α := by
    apply SimplexCategory.Hom.ext; ext i; have := Fin.eq_zero i; subst this; rfl
  have hd1 : SimplexCategory.δ 1 ≫ edge =
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩ := by
    apply SimplexCategory.Hom.ext; ext i; have := Fin.eq_zero i; subst this; rfl
  rw [hd0, hd1] at hcoc
  have h2 := congrArg (fun z : ZMod 2 => c.1 α + z) hcoc
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using h2.symm

private lemma emSpaceZeroEval_injective : Function.Injective emSpaceZeroEval := by
  intro y₁ y₂
  refine Quot.inductionOn y₁ fun p₁ => Quot.inductionOn y₂ fun p₂ h => ?_
  let const0 : ∀ d, SimplexCategory.mk d ⟶ SimplexCategory.mk 0 := fun d =>
    SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
  let mk0 : ZMod 2 → EMCocycle 0 0 := fun z =>
    ⟨fun _ => z,
     fun _ hni => False.elim (hni (fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm)),
     fun _ => by rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero z⟩
  have hred : ∀ p : (Σ k : (Σ n : ℕ, (emSimpSet 0).obj n), StdSimplex k.1),
      Quot.mk (GeomRealRel (emSimpSet 0)) p =
      Quot.mk (GeomRealRel (emSimpSet 0)) ⟨⟨0, mk0 (p.1.2.1 (SimplexCategory.mkHom
        ⟨fun _ => 0, fun _ _ _ => le_refl _⟩))⟩, stdSimplex0Pt⟩ := by
    intro p
    have hc : p.1.2 = (emSimpSet 0).map (const0 p.1.1) (mk0 (p.1.2.1 (SimplexCategory.mkHom
        ⟨fun _ => 0, fun _ _ _ => le_refl _⟩))) :=
      Subtype.ext (funext fun α => emCocycle0_const_aux p.1.2 α)
    have ht : SimplexCategory.toTop.map (const0 p.1.1) p.2 = stdSimplex0Pt := by
      apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
      have hsum : ∑ j : Fin 1, ((SimplexCategory.toTop.map (const0 p.1.1) p.2).1 j) = 1 :=
        (SimplexCategory.toTop.map (const0 p.1.1) p.2).2
      rw [Fin.sum_univ_one] at hsum; exact hsum
    conv_lhs => rw [show p = ⟨⟨p.1.1, p.1.2⟩, p.2⟩ from rfl, hc]
    exact (Quot.sound (GeomRealRel.glue (const0 p.1.1) _ p.2)).trans (by rw [ht])
  rw [hred p₁, hred p₂]
  have hz : p₁.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) =
      p₂.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := by
    change decide (_ = (1 : ZMod 2)) = decide (_ = (1 : ZMod 2)) at h
    generalize p₁.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = z₁ at h ⊢
    generalize p₂.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = z₂ at h ⊢
    fin_cases z₁ <;> fin_cases z₂ <;> simp_all
  rw [hz]

private lemma sphere0_eq_pos_or_neg (u : Sphere 0) :
    u = ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ ∨
    u = ⟨EuclideanSpace.single (0 : Fin 1) (-1), by simp⟩ := by
  have hu : ‖u.1‖ = 1 := by
    have h := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at h
  have hsq : (u.1 0) ^ 2 = 1 := by
    have h : ‖u.1‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h
    exact h
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left; apply Subtype.ext; ext i; fin_cases i; simpa using hpos
  · right; apply Subtype.ext; ext i; fin_cases i; simpa using hneg

private lemma emSpace_at_most_two_homotopy_classes :
    ∀ (q : ℕ), 1 ≤ q →
      ∀ f₁ f₂ f₃ : C(Sphere q, emSpace q),
        ContinuousMap.Homotopic f₁ f₂ ∨
        ContinuousMap.Homotopic f₁ f₃ ∨
        ContinuousMap.Homotopic f₂ f₃ := by
  intro q hq
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨n, rfl⟩
  induction n with
  | zero =>
    intro f₁ f₂ f₃
    obtain ⟨f₁', hf₁, hb₁⟩ := based_deform 0 f₁
    obtain ⟨f₂', hf₂, hb₂⟩ := based_deform 0 f₂
    obtain ⟨f₃', hf₃, hb₃⟩ := based_deform 0 f₃
    obtain ⟨g₁, h₁, hp₁, hbd₁, hu₁⟩ := lift_based_map 0 f₁' hb₁
    obtain ⟨g₂, h₂, hp₂, hbd₂, hu₂⟩ := lift_based_map 0 f₂' hb₂
    obtain ⟨g₃, h₃, hp₃, hbd₃, hu₃⟩ := lift_based_map 0 f₃' hb₃
    let uNeg : Sphere 0 := ⟨EuclideanSpace.single (0 : Fin 1) (-1), by simp⟩
    have hEq_of_eval : ∀ {a b : C(Sphere 0, emSpace 0)},
        a ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ = emBasePt 0 →
        b ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ = emBasePt 0 →
        emSpaceZeroEval (a uNeg) = emSpaceZeroEval (b uNeg) →
        ContinuousMap.Homotopic a b := by
      intro a b ha hb hev
      have heq : a = b := by
        ext u
        rcases sphere0_eq_pos_or_neg u with rfl | rfl
        · exact ha.trans hb.symm
        · exact emSpaceZeroEval_injective hev
      exact heq ▸ ContinuousMap.Homotopic.refl _
    have hpigeon :
        emSpaceZeroEval (h₁ uNeg) = emSpaceZeroEval (h₂ uNeg) ∨
        emSpaceZeroEval (h₁ uNeg) = emSpaceZeroEval (h₃ uNeg) ∨
        emSpaceZeroEval (h₂ uNeg) = emSpaceZeroEval (h₃ uNeg) := by
      cases emSpaceZeroEval (h₁ uNeg) <;>
        cases emSpaceZeroEval (h₂ uNeg) <;>
        cases emSpaceZeroEval (h₃ uNeg) <;> simp
    rcases hpigeon with h12 | h13 | h23
    · left
      exact hf₁.trans ((cylinder_lift_homotopy 0 f₁' f₂' g₁ g₂ h₁ h₂ hp₁ hp₂ hbd₁ hbd₂
        (hEq_of_eval hu₁ hu₂ h12)).trans hf₂.symm)
    · right; left
      exact hf₁.trans ((cylinder_lift_homotopy 0 f₁' f₃' g₁ g₃ h₁ h₃ hp₁ hp₃ hbd₁ hbd₃
        (hEq_of_eval hu₁ hu₃ h13)).trans hf₃.symm)
    · right; right
      exact hf₂.trans ((cylinder_lift_homotopy 0 f₂' f₃' g₂ g₃ h₂ h₃ hp₂ hp₃ hbd₂ hbd₃
        (hEq_of_eval hu₂ hu₃ h23)).trans hf₃.symm)
  | succ m ih =>
    intro f₁ f₂ f₃
    obtain ⟨f₁', hf₁, hb₁⟩ := based_deform (m + 1) f₁
    obtain ⟨f₂', hf₂, hb₂⟩ := based_deform (m + 1) f₂
    obtain ⟨f₃', hf₃, hb₃⟩ := based_deform (m + 1) f₃
    obtain ⟨g₁, h₁, hp₁, hbd₁, _⟩ := lift_based_map (m + 1) f₁' hb₁
    obtain ⟨g₂, h₂, hp₂, hbd₂, _⟩ := lift_based_map (m + 1) f₂' hb₂
    obtain ⟨g₃, h₃, hp₃, hbd₃, _⟩ := lift_based_map (m + 1) f₃' hb₃
    rcases ih (Nat.succ_pos m) h₁ h₂ h₃ with h12 | h13 | h23
    · left
      exact hf₁.trans ((cylinder_lift_homotopy (m + 1) f₁' f₂' g₁ g₂ h₁ h₂ hp₁ hp₂ hbd₁ hbd₂
        h12).trans hf₂.symm)
    · right; left
      exact hf₁.trans ((cylinder_lift_homotopy (m + 1) f₁' f₃' g₁ g₃ h₁ h₃ hp₁ hp₃ hbd₁ hbd₃
        h13).trans hf₃.symm)
    · right; right
      exact hf₂.trans ((cylinder_lift_homotopy (m + 1) f₂' f₃' g₂ g₃ h₂ h₃ hp₂ hp₃ hbd₂ hbd₃
        h23).trans hf₃.symm)

theorem emSpacePiNDegModTwo : EMSpacePiNDegModTwoStatement := by
  intro n hn φ
  let cMap : C(Sphere n, emSpace n) := ContinuousMap.const (Sphere n) (emBasepoint n)
  let uMap : C(Sphere n, emSpace n) := emFundSphereMap n hn
  rcases emSpace_at_most_two_homotopy_classes n hn cMap uMap (uMap.comp φ) with hcu | hcf | huf
  · exact False.elim (const_not_homotopic_emFundSphereMap n hn hcu)
  · exact Or.inl hcf.symm
  · exact Or.inr huf.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic
