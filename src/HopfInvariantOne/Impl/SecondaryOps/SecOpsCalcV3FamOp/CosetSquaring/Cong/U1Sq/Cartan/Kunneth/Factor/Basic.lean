import Mathlib.LinearAlgebra.Dimension.Finrank
import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.PairCohomology
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Helpers

/-!
# Künneth Fiber-Kernel Factorization and Sphere-Product Decomposition

Proves `ProdFiberKerFactor`:
1. On `E₁ × E₂`, any class in `ker((i₁ × id)*)` lies in the span of cross products `a × b`
   with `i₁*(a) = 0`.
2. On `Sphere m × Y` (`m ≥ 1`), every `z ∈ H^n(S^m × Y; ℤ₂)` (`m ≤ n`) decomposes as
   `1 × y₀ + g × y₁`, and `y₁` is uniquely determined.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Helpers

private lemma exists_smul_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hdim : Module.finrank (ZMod 2) V = 1) {v : V} (hv : v ≠ 0) (x : V) :
    ∃ c : ZMod 2, x = c • v := by
  haveI : Module.Finite (ZMod 2) V := Module.finite_of_finrank_eq_succ hdim
  have hspan : Submodule.span (ZMod 2) {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim.symm)
  have hx : x ∈ Submodule.span (ZMod 2) {v} := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨c, hc.symm⟩

private lemma finite_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hdim : Module.finrank (ZMod 2) V = 1) {v : V} (hv : v ≠ 0) : Finite V :=
  Finite.of_surjective (fun c : ZMod 2 => c • v) fun x => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_one hdim hv x
    exact ⟨c, hc.symm⟩

theorem prodFiberKerFactor : ProdFiberKerFactor := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Künneth fiber-kernel factorization on `E₁ × E₂`.
    intro S α σ _ _ _ ι k hk d u m₁ m₂ hm₁ hm₂
    dsimp only
    intro n z hz
    have hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
    let k₁ := (u.univ m₁ hm₁_pos).kMap
    haveI : PathConnectedSpace ((r : Fin (d.J + 1)) → emSpace (m₁ + 2 ^ r.1)) := by
      refine ⟨⟨fun r => emBasepoint (m₁ + 2 ^ r.1)⟩, fun x y => ?_⟩
      let γ : ∀ r : Fin (d.J + 1), Path (x r) (y r) :=
        fun r => ((emSpacePathConn (m₁ + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)).joined
          (x r) (y r)).somePath
      exact ⟨⟨⟨fun t r => γ r t, continuous_pi fun r => (γ r).continuous⟩,
        funext fun r => (γ r).source, funext fun r => (γ r).target⟩⟩
    have h_fin_simp : ∀ q : ℕ, Finite ((emSimpSet m₁).obj q) :=
      fun q => instFiniteEMCocycle m₁ q
    have h_loop_fin : ∀ q ≤ n,
        Finite (SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
          ((r : Fin (d.J + 1)) → emSpace (m₁ + 2 ^ r.1)) (k₁ (emBasepoint m₁))) q) :=
      fun q _ =>
        loopEMProdFiniteCohom d.J (fun r => m₁ + 2 ^ r.1)
          (fun r => by change 2 ≤ m₁ + 2 ^ r.1; have := Nat.two_pow_pos r.1; omega)
          (k₁ (emBasepoint m₁)) q
    have h_E1_fin : ∀ p ≤ n,
        Finite (SingCohomology (HomotopyFiber k₁ (k₁ (emBasepoint m₁))) p) :=
      fun p hp => hofibSimpFiniteCohom (emSimpSet m₁) h_fin_simp k₁ (k₁ (emBasepoint m₁)) n
        h_loop_fin p hp
    exact mem_kerCrossProdSpan_of_finite (homotopyFiberIncl k₁ (emBasepoint m₁)) n h_E1_fin z hz
  · -- Part 2: Künneth decomposition and uniqueness on `Sphere m × Y`.
    intro Y _ m hm g hg
    haveI : Nonempty (Sphere m) := sphere_nonempty m
    have h1_ne : cohomologyOne (Sphere m) ≠ 0 := cohomologyOne_ne_zero (Sphere m)
    have hdim0 : Module.finrank (ZMod 2) (SingCohomology (Sphere m) 0) = 1 :=
      (sphere_cohomology m hm 0).1 (Or.inl rfl)
    have hdimm : Module.finrank (ZMod 2) (SingCohomology (Sphere m) m) = 1 :=
      (sphere_cohomology m hm m).1 (Or.inr rfl)
    have hfinS : ∀ p : ℕ, Finite (SingCohomology (Sphere m) p) := by
      intro p
      by_cases hp0 : p = 0
      · subst hp0; exact finite_of_finrank_one hdim0 h1_ne
      · by_cases hpm : p = m
        · subst hpm; exact finite_of_finrank_one hdimm hg
        · haveI : Subsingleton (SingCohomology (Sphere m) p) :=
            (sphere_cohomology m hm p).2 hp0 hpm
          infer_instance
    refine ⟨?_, ?_⟩
    · intro n hmle z
      have hz : z ∈ crossProdSpan (Sphere m) Y n := by
        rw [kunnethSpanOfFiniteCohom n (fun p _ => hfinS p)]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨p, q, hpq, a, b, rfl⟩
        by_cases hp0 : p = 0
        · subst hp0
          obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_one hdim0 h1_ne a
          refine ⟨c • cohomologyCast (by omega : q = n) b, 0, ?_⟩
          rw [crossProd_zero_right, map_zero, add_zero, crossProd_smul_left, crossProd_smul_right,
            map_smul, map_smul]
          congr 1
          exact crossProd_cast_right (by omega : q = n) hpq (Nat.zero_add n)
            (cohomologyOne (Sphere m)) b
        · by_cases hpm : p = m
          · rcases hpm with rfl
            obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_one hdimm hg a
            refine ⟨0, c • cohomologyCast (by omega : q = n - p) b, ?_⟩
            rw [crossProd_zero_right, map_zero, zero_add, crossProd_smul_left, crossProd_smul_right,
              map_smul, map_smul]
            congr 1
            exact crossProd_cast_right (by omega : q = n - p) hpq _ g b
          · haveI : Subsingleton (SingCohomology (Sphere m) p) :=
              (sphere_cohomology m hm p).2 hp0 hpm
            refine ⟨0, 0, ?_⟩
            rw [Subsingleton.elim a 0, crossProd_zero_left, crossProd_zero_right,
              crossProd_zero_right, map_zero, map_zero, map_zero, add_zero]
      · refine ⟨0, 0, ?_⟩
        simp [crossProd_zero_right]
      · rintro _ _ _ _ ⟨y₀, y₁, h1⟩ ⟨y₀', y₁', h2⟩
        refine ⟨y₀ + y₀', y₁ + y₁', ?_⟩
        rw [h1, h2]
        simp only [crossProd_add_right, map_add]
        abel
      · rintro r _ _ ⟨y₀, y₁, h1⟩
        refine ⟨r • y₀, r • y₁, ?_⟩
        rw [h1, smul_add]
        simp only [crossProd_smul_right, map_smul]
    · intro n hmle y₀ y₁ hsum
      by_contra hy₁
      obtain ⟨c₁, hc₁, hev₁⟩ := exists_cycle_eval_eq_one m g hg
      obtain ⟨c₂, hc₂, hev₂⟩ := exists_cycle_eval_eq_one (n - m) y₁ hy₁
      have hcast := congrArg (cohomologyCast (by omega : n = m + (n - m))) hsum
      rw [map_zero, map_add, cohomologyCast_trans, cohomologyCast_trans] at hcast
      rw [cohomologyCast_eq_cohomCast, cohomologyCast_eq_cohomCast] at hcast
      have hev := congrArg (evalCohom (m + (n - m)) (ezShuffle m (n - m) c₁ c₂)
        (isSingCycle_ezShuffle c₁ c₂ hc₁ hc₂)) hcast
      rw [map_zero, map_add, evalCohom_crossProd_ezShuffle _ _ _ c₁ c₂ hc₁ hc₂,
        evalCohom_crossProd_ezShuffle _ _ _ c₁ c₂ hc₁ hc₂] at hev
      have hne0 : (0 : ℕ) ≠ m := by omega
      simp only [hne0, ↓reduceDIte, zero_add, cohomCast, LinearMap.id_apply, hev₁, hev₂,
        mul_one] at hev
      exact one_ne_zero hev

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Basic
