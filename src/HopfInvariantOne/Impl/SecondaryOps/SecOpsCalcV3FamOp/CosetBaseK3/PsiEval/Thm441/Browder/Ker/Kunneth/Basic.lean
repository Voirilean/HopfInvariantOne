import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.SimpProdFin

/-!
# Mod 2 Künneth decomposition on `|Sing(ΩE'_2)| × Y_{4,5}`

Proves `PsiLoopProdKunneth` for `X = GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))`
and `Y = psiLoopY45 S σ ι ψ = Ω²K(ℤ₂, 6) × Ω²K(ℤ₂, 7)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop

noncomputable section

private abbrev MLoop := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace

private abbrev cohomOne (X : Type) [TopologicalSpace X] : SingCohomology X 0 :=
  cohomologyOne X

private lemma cohomologyMap_cohomOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : cohomologyMap f 0 (cohomOne Y) = cohomOne X := by
  apply Subtype.ext; ext _; rfl

private lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y)) (n : ℕ)
    (x : SingCohomology Z n) :
    cohomologyMap g n (cohomologyMap f n x) = cohomologyMap (f.comp g) n x := by
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]

private lemma cohomologyMap_cup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q) :
    cohomologyMap f (p + q) (cupProduct p q x y) =
      cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y) :=
  cupProduct_natural f p q x y

private lemma cupProduct_cohomOne_right {X : Type} [TopologicalSpace X] (p : ℕ)
    (x : SingCohomology X p) :
    cupProduct p 0 x (cohomOne X) = x :=
  (cupProduct_one X p x).2

private lemma cupProduct_cohomOne_left {X : Type} [TopologicalSpace X] (q : ℕ)
    (y : SingCohomology X q) :
    cohomologyCast (Nat.zero_add q) (cupProduct 0 q (cohomOne X) y) = y := by
  rw [(cupProduct_one X q y).1]
  have h : ∀ {a b : ℕ} (hab : a = b) (z : SingCohomology X a),
      cohomologyCast hab.symm (cohomologyCast hab z) = z := by
    intro a b hab z; subst hab; rfl
  exact h (Nat.zero_add q).symm y

private lemma cohomologyMap_const_eq_zero' {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) {q : ℕ} (hq : 1 ≤ q) (x : SingCohomology B q) :
    cohomologyMap (ContinuousMap.const A b₀) q x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hfac : ContinuousMap.const A b₀ =
      (ContinuousMap.const PUnit.{1} b₀).comp (ContinuousMap.const A PUnit.unit) := by
    ext _; rfl
  rw [hfac, ← cohomologyMap_comp_apply]
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) :=
    subsingleton_singCohomology_punit_succ k
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} b₀) (k + 1) x) 0, map_zero]

private lemma crossProdSpan_swap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (h : crossProdSpan Y X n = ⊤) :
    crossProdSpan X Y n = ⊤ := by
  let sw : C(X × Y, Y × X) := ⟨Prod.swap, continuous_swap⟩
  let swInv : C(Y × X, X × Y) := ⟨Prod.swap, continuous_swap⟩
  rw [eq_top_iff]; intro z _
  have hz_mem : cohomologyMap swInv n z ∈ crossProdSpan Y X n := by rw [h]; trivial
  have hcomp : swInv.comp sw = ContinuousMap.id (X × Y) := ContinuousMap.ext fun p => Prod.ext rfl rfl
  have hz_eq : z = cohomologyMap sw n (cohomologyMap swInv n z) := by
    rw [cohomologyMap_comp_apply, hcomp, cohomologyMap_id]; rfl
  rw [hz_eq]
  refine Submodule.span_induction (p := fun w _ => cohomologyMap sw n w ∈ crossProdSpan X Y n)
    ?_ ?_ ?_ ?_ hz_mem
  · rintro _ ⟨p, q, hpq, b, a, rfl⟩
    rw [cohomologyMap_cast]
    have hfst : ContinuousMap.fst.comp sw = (ContinuousMap.snd : C(X × Y, Y)) := by ext _; rfl
    have hsnd : ContinuousMap.snd.comp sw = (ContinuousMap.fst : C(X × Y, X)) := by ext _; rfl
    have hcp : cohomologyMap sw (p + q) (crossProd p q b a) =
        cohomologyCast (Nat.add_comm q p) (crossProd q p a b) := by
      unfold crossProd
      rw [cohomologyMap_cup, cohomologyMap_comp_apply, hfst,
        cohomologyMap_comp_apply, hsnd, cupProduct_comm]
    rw [hcp, cohomologyCast_comp]
    exact Submodule.subset_span ⟨q, p, by omega, a, b, rfl⟩
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

private def prodProj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    SingCohomology (X × Y) n →ₗ[ZMod 2] SingCohomology (X × Y) n :=
  LinearMap.id -
    (cohomologyMap ContinuousMap.fst n).comp (cohomologyMap (prodInl y₀) n) -
    (cohomologyMap ContinuousMap.snd n).comp (cohomologyMap (prodInr x₀) n)

private lemma prodProj_fst {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) {n : ℕ} (hn : 1 ≤ n) (a : SingCohomology X n) :
    prodProj x₀ y₀ n (cohomologyMap ContinuousMap.fst n a) = 0 := by
  have h1 : ContinuousMap.fst.comp (prodInl y₀) = ContinuousMap.id X := by ext _; rfl
  have h2 : ContinuousMap.fst.comp (prodInr x₀) = ContinuousMap.const Y x₀ := by ext _; rfl
  simp only [prodProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    cohomologyMap_comp_apply, h1, h2, cohomologyMap_id, cohomologyMap_const_eq_zero' x₀ hn,
    map_zero, sub_zero, sub_self]

private lemma prodProj_snd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) {n : ℕ} (hn : 1 ≤ n) (b : SingCohomology Y n) :
    prodProj x₀ y₀ n (cohomologyMap ContinuousMap.snd n b) = 0 := by
  have h1 : ContinuousMap.snd.comp (prodInl y₀) = ContinuousMap.const X y₀ := by ext _; rfl
  have h2 : ContinuousMap.snd.comp (prodInr x₀) = ContinuousMap.id Y := by ext _; rfl
  simp only [prodProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    cohomologyMap_comp_apply, h1, h2, cohomologyMap_id, cohomologyMap_const_eq_zero' y₀ hn,
    map_zero, sub_zero, sub_self]

private lemma prodProj_crossProd_eq_self {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : SingCohomology X p) (b : SingCohomology Y q) :
    prodProj x₀ y₀ (p + q) (crossProd p q a b) = crossProd p q a b := by
  have hinl : cohomologyMap (prodInl y₀) (p + q) (crossProd p q a b) = 0 := by
    unfold crossProd
    rw [cohomologyMap_cup, cohomologyMap_comp_apply ContinuousMap.snd]
    have h2 : ContinuousMap.snd.comp (prodInl y₀) = ContinuousMap.const X y₀ := by ext _; rfl
    rw [h2, cohomologyMap_const_eq_zero' y₀ hq, map_zero]
  have hinr : cohomologyMap (prodInr x₀) (p + q) (crossProd p q a b) = 0 := by
    unfold crossProd
    rw [cohomologyMap_cup, cohomologyMap_comp_apply ContinuousMap.fst]
    have h1 : ContinuousMap.fst.comp (prodInr x₀) = ContinuousMap.const Y x₀ := by ext _; rfl
    rw [h1, cohomologyMap_const_eq_zero' x₀ hp, map_zero, LinearMap.zero_apply]
  simp only [prodProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    hinl, hinr, map_zero, sub_zero]

private lemma eq_split_of_prodProj_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) {n : ℕ} {z : SingCohomology (X × Y) n}
    (h : prodProj x₀ y₀ n z = 0) :
    z = cohomologyMap ContinuousMap.fst n (cohomologyMap (prodInl y₀) n z) +
        cohomologyMap ContinuousMap.snd n (cohomologyMap (prodInr x₀) n z) := by
  simp only [prodProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at h
  rw [sub_sub] at h; exact sub_eq_zero.mp h

private lemma finite_loop_emSpace
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (k : ℕ) (hk : 2 ≤ k) (b₀ : emSpace k) {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q + 1 ≤ 2 * (k - 1)) :
    Finite (SingCohomology (MLoop (emSpace k) b₀) q) := by
  have hK := isNConnected_emSpace k (by omega)
  have hbij := evalSuspLoop_bijective S σ hS hσ (k - 1) (by omega) hK b₀ hq1 hq2
  haveI := finite_singCohomology_geomReal (emSimpSet k) (instFiniteEMCocycle k) (q + 1)
  exact Finite.of_equiv _ (Equiv.ofBijective _ hbij)

private lemma finite_doubleLoop_emSpace
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (k : ℕ) (hk : 3 ≤ k) (b₀ : emSpace k) {q : ℕ} (hq1 : 1 ≤ q)
    (hq2 : q + 1 ≤ 2 * (k - 2)) (hq3 : q + 2 ≤ 2 * (k - 1)) :
    Finite (SingCohomology (MLoop (MLoop (emSpace k) b₀) (loopBasepoint b₀)) q) := by
  have hL := isNConnected_loopSpace (by omega : 1 ≤ k - 1) (isNConnected_emSpace k (by omega)) b₀
  have hbij := evalSuspLoop_bijective S σ hS hσ (k - 2) (by omega) hL (loopBasepoint b₀) hq1 hq2
  haveI := finite_loop_emSpace S σ hS hσ k (by omega) b₀ (by omega) hq3
  exact Finite.of_equiv _ (Equiv.ofBijective _ hbij)

private lemma emSpace_span_top
    (ι : EMFundClasses) (k : ℕ) (hk : 1 ≤ k) (x : SingCohomology (emSpace k) k) :
    ∃ c : ZMod 2, x = c • ι.ι k := by
  have h_iso := geomRealCohomIso (emSimpSet k) k
  rcases (emSimpCohoAndNorm.1 k hk).2 (geomRealUnitCohom (emSimpSet k) k x) with h0 | h1
  · exact ⟨0, by rw [zero_smul]; exact h_iso.1 (by rw [h0, map_zero])⟩
  · exact ⟨1, by rw [one_smul]; exact h_iso.1 (by rw [h1, ι.hι k])⟩

private lemma h0_span_of_pathConnected {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) (a : SingCohomology X 0) :
    ∃ c : ZMod 2, a = c • cohomOne X := by
  let c : ZMod 2 := singCohomologyZeroEquivOfPathConnected x₀ a
  refine ⟨c, (singCohomologyZeroEquivOfPathConnected x₀).injective ?_⟩
  rw [map_smul, smul_eq_mul]; change c = c * 1; ring

private lemma deg6_of_crossProdSpan {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (e4 : SingCohomology Y 4)
    (hX0 : ∀ a : SingCohomology X 0, ∃ c : ZMod 2, a = c • cohomOne X)
    (hY0 : ∀ b : SingCohomology Y 0, ∃ c : ZMod 2, b = c • cohomOne Y)
    (hX1 : Subsingleton (SingCohomology X 1))
    (hY_van : ∀ q : ℕ, 1 ≤ q → q ≤ 3 → Subsingleton (SingCohomology Y q))
    (hY_span4 : ∀ b : SingCohomology Y 4, ∃ c : ZMod 2, b = c • e4)
    (hspan6 : crossProdSpan X Y 6 = ⊤)
    (z : SingCohomology (X × Y) 6) :
    ∃ a : SingCohomology X 2,
      z = cohomologyMap ContinuousMap.fst 6 (cohomologyMap (prodInl y₀) 6 z) +
          cohomologyMap ContinuousMap.snd 6 (cohomologyMap (prodInr x₀) 6 z) +
          cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 a)
            (cohomologyMap ContinuousMap.snd 4 e4) := by
  let targetSub : Submodule (ZMod 2) (SingCohomology (X × Y) 6) :=
    { carrier := { w | ∃ a : SingCohomology X 2,
        w = cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 a)
              (cohomologyMap ContinuousMap.snd 4 e4) }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
        exact ⟨a₁ + a₂, by rw [map_add, map_add, LinearMap.add_apply]⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨c • a, by rw [map_smul, map_smul, LinearMap.smul_apply]⟩ }
  have hz_mem : z ∈ crossProdSpan X Y 6 := by rw [hspan6]; trivial
  have hproj : prodProj x₀ y₀ 6 z ∈ targetSub := by
    refine Submodule.span_induction (p := fun w _ => prodProj x₀ y₀ 6 w ∈ targetSub)
      ?_ ?_ ?_ ?_ hz_mem
    · rintro _ ⟨p, q, hpq, a, b, rfl⟩
      by_cases h0 : p = 0
      · subst h0; obtain ⟨c, hc⟩ := hX0 a
        have hq : q = 6 := by omega
        subst hq
        rw [show cohomologyCast hpq (crossProd 0 6 a b) = c • cohomologyMap ContinuousMap.snd 6 b from by
          unfold crossProd; rw [hc, map_smul, map_smul, LinearMap.smul_apply, cohomologyMap_cohomOne,
            map_smul, cupProduct_cohomOne_left],
          map_smul, prodProj_snd x₀ y₀ (by decide), smul_zero]
        exact targetSub.zero_mem
      · by_cases hq0 : q = 0
        · subst hq0; obtain ⟨c, hc⟩ := hY0 b
          have hp : p = 6 := by omega
          subst hp
          rw [show cohomologyCast hpq (crossProd 6 0 a b) = c • cohomologyMap ContinuousMap.fst 6 a from by
            unfold crossProd; rw [hc, map_smul, map_smul, cohomologyMap_cohomOne, cupProduct_cohomOne_right]; rfl,
            map_smul, prodProj_fst x₀ y₀ (by decide), smul_zero]
          exact targetSub.zero_mem
        · by_cases hq3 : q ≤ 3
          · haveI := hY_van q (by omega) hq3; rw [Subsingleton.elim b 0]; simp [crossProd]
          · by_cases hp1 : p = 1
            · subst hp1; rw [Subsingleton.elim a 0]; simp [crossProd]
            · have hp2 : p = 2 := by omega
              have hq4 : q = 4 := by omega
              subst hp2; subst hq4
              obtain ⟨c, rfl⟩ := hY_span4 b
              change prodProj x₀ y₀ (2 + 4) (crossProd 2 4 a (c • e4)) ∈ targetSub
              rw [prodProj_crossProd_eq_self x₀ y₀ (by decide) (by decide) a (c • e4)]
              exact ⟨c • a, by unfold crossProd; rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply]⟩
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact targetSub.add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact targetSub.smul_mem c hu
  obtain ⟨a, ha⟩ := hproj
  refine ⟨a, ?_⟩
  simp only [prodProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at ha
  rw [sub_sub] at ha; exact eq_add_of_sub_eq' ha

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_KER_KUNNETH`). -/
theorem psiLoopProdKunneth : PsiLoopProdKunneth := by
  intro S σ hS hσ ι ψ x₀
  let E2' := psiLoopE2Prime S σ ι ψ
  let X := GeomReal (singSimpSet E2')
  let Y4 := psiLoopY4 S σ ι ψ
  let Y5 := psiLoopY5 S σ ι ψ
  let Y := psiLoopY45 S σ ι ψ
  let y₀ : Y := psiLoopY45Base S σ ι ψ
  let b4 : emSpace 6 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1
  let b5 : emSpace 7 := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2
  have hY4_conn : IsNConnected 3 Y4 := by
    simpa using isNConnected_loopSpace (by decide : 1 ≤ 4)
      (isNConnected_loopSpace (by decide : 1 ≤ 5) (isNConnected_emSpace 6 (by decide)) b4)
      (loopBasepoint b4)
  have hY5_conn : IsNConnected 4 Y5 := by
    simpa using isNConnected_loopSpace (by decide : 1 ≤ 5)
      (isNConnected_loopSpace (by decide : 1 ≤ 6) (isNConnected_emSpace 7 (by decide)) b5)
      (loopBasepoint b5)
  have hY_conn : IsNConnected 3 Y := isNConnected_prod hY4_conn (isNConnected_mono (by decide) hY5_conn)
  have hE2'_conn : IsNConnected 1 E2' := by
    simpa using isNConnected_loopSpace (by decide : 1 ≤ 2)
      (isNConnected_homotopyFiber (by decide : 1 ≤ 3)
        (isNConnected_emSpace 3 (by decide)) (isNConnected_emSpace 4 (by decide))
        (psiK0Map S σ ι ψ) (emBasepoint 3))
      (psiE2PrimeBase S σ ι ψ)
  haveI : PathConnectedSpace Y := hY_conn.1
  have hY_span0 := h0_span_of_pathConnected y₀
  have hX_span0 : ∀ a : SingCohomology X 0, ∃ c : ZMod 2, a = c • cohomOne X := by
    haveI : PathConnectedSpace E2' := hE2'_conn.1
    intro a
    obtain ⟨b, hb⟩ := (counit_cohomology_bijective E2' 0).2 a
    obtain ⟨c, hc⟩ := h0_span_of_pathConnected (psiLoopE2PrimeBase S σ ι ψ) b
    exact ⟨c, by rw [← hb, hc, map_smul, cohomologyMap_cohomOne]⟩
  have hY_van : ∀ q : ℕ, 1 ≤ q → q ≤ 3 → Subsingleton (SingCohomology Y q) :=
    fun q hq1 hq3 => connectedCohomologyVanishing 3 Y hY_conn q hq1 hq3
  have hY5_van4 : Subsingleton (SingCohomology Y5 4) :=
    connectedCohomologyVanishing 4 Y5 hY5_conn 4 (by decide) (by decide)
  have hX_van1 : Subsingleton (SingCohomology X 1) := by
    haveI : Subsingleton (SingCohomology E2' 1) :=
      connectedCohomologyVanishing 1 E2' hE2'_conn 1 (by decide) (by decide)
    exact (Equiv.ofBijective _ (counit_cohomology_bijective E2' 1)).symm.subsingleton
  have hY_fin : ∀ p ≤ 6, Finite (SingCohomology Y p) := by
    intro p hp
    cases p with
    | zero => exact Finite.of_equiv (ZMod 2) (singCohomologyZeroEquivOfPathConnected y₀).toEquiv.symm
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hfin4 : Finite (SingCohomology Y4 (m + 1)) :=
        finite_doubleLoop_emSpace S σ hS hσ 6 (by decide) b4 hm1 (by omega) (by omega)
      have hfin5 : Finite (SingCohomology Y5 (m + 1)) :=
        finite_doubleLoop_emSpace S σ hS hσ 7 (by decide) b5 hm1 (by omega) (by omega)
      have hsplit := prodCohomSplit_of_isNConnected (by decide : 1 ≤ 3) hY4_conn
        (isNConnected_mono (by decide) hY5_conn) y₀.1 y₀.2 hm1 (by omega)
      let f : SingCohomology Y4 (m + 1) × SingCohomology Y5 (m + 1) → SingCohomology Y (m + 1) :=
        fun ab => cohomologyMap ContinuousMap.fst (m + 1) ab.1 +
                  cohomologyMap ContinuousMap.snd (m + 1) ab.2
      exact Finite.of_surjective f fun z =>
        ⟨(cohomologyMap (prodInl y₀.2) (m + 1) z, cohomologyMap (prodInr y₀.1) (m + 1) z),
         (hsplit z).symm⟩
  have hY4_span : ∀ b : SingCohomology Y4 4, ∃ c : ZMod 2, b = c • psiLoopY4Class4 S σ ι ψ := by
    intro b
    have h6 := isNConnected_emSpace 6 (by decide)
    have hL6 := isNConnected_loopSpace (by decide : 1 ≤ 5) h6 b4
    have hbij1 := evalSuspLoop_bijective S σ hS hσ 5 (by decide) h6 b4 (by decide : 1 ≤ 5) (by decide)
    have hbij2 := evalSuspLoop_bijective S σ hS hσ 4 (by decide) hL6 (loopBasepoint b4)
      (by decide : 1 ≤ 4) (by decide)
    obtain ⟨w, hw⟩ := hbij2.2 (b : SingCohomology (MLoop (MLoop (emSpace 6) b4) (loopBasepoint b4)) 4)
    obtain ⟨u, hu⟩ := hbij1.2 w
    obtain ⟨c, rfl⟩ := emSpace_span_top ι 6 (by decide) u
    exact ⟨c, by rw [← hw, ← hu, map_smul, map_smul]; rfl⟩
  have hY_span4 : ∀ b : SingCohomology Y 4, ∃ c : ZMod 2, b = c • psiLoopY45Class4 S σ ι ψ := by
    intro b
    have hsplit4 := prodCohomSplit_of_isNConnected (by decide : 1 ≤ 3) hY4_conn
      (isNConnected_mono (by decide) hY5_conn) y₀.1 y₀.2 (by decide : 1 ≤ 4) (by decide)
    have hb := hsplit4 b
    rw [Subsingleton.elim (cohomologyMap (prodInr y₀.1) 4 b) 0, map_zero, add_zero] at hb
    obtain ⟨c, hc⟩ := hY4_span (cohomologyMap (prodInl y₀.2) 4 b)
    exact ⟨c, by rw [hb, hc, map_smul]; rfl⟩
  have hspan : ∀ n ≤ 6, crossProdSpan X Y n = ⊤ := fun n hn =>
    crossProdSpan_swap n (kunnethSpanOfFiniteCohom n (fun p hp => hY_fin p (hp.trans hn)))
  have hsplit_deg : ∀ (n : ℕ), (n = 2 ∨ n = 4) → ProdCohomSplit x₀ y₀ n := by
    intro n hn z
    apply eq_split_of_prodProj_eq_zero x₀ y₀
    have hz_mem : z ∈ crossProdSpan X Y n := by rw [hspan n (by omega)]; trivial
    refine Submodule.span_induction (p := fun w _ => prodProj x₀ y₀ n w = 0) ?_ ?_ ?_ ?_ hz_mem
    · rintro _ ⟨p, q, hpq, a, b, rfl⟩
      by_cases h0 : p = 0
      · subst h0; obtain ⟨c, hc⟩ := hX_span0 a
        have hqn : q = n := by omega
        subst hqn
        rw [show cohomologyCast hpq (crossProd 0 q a b) = c • cohomologyMap ContinuousMap.snd q b from by
          unfold crossProd; rw [hc, map_smul, map_smul, LinearMap.smul_apply, cohomologyMap_cohomOne,
            map_smul, cupProduct_cohomOne_left],
          map_smul, prodProj_snd x₀ y₀ (by omega), smul_zero]
      · by_cases hq0 : q = 0
        · subst hq0; obtain ⟨c, hc⟩ := hY_span0 b
          have hpn : p = n := by omega
          subst hpn
          rw [show cohomologyCast hpq (crossProd p 0 a b) = c • cohomologyMap ContinuousMap.fst p a from by
            unfold crossProd; rw [hc, map_smul, map_smul, cohomologyMap_cohomOne, cupProduct_cohomOne_right]; rfl,
            map_smul, prodProj_fst x₀ y₀ (by omega), smul_zero]
        · haveI := hY_van q (by omega) (by omega); rw [Subsingleton.elim b 0]; simp [crossProd]
    · simp
    · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
    · intro c u _ hu; rw [map_smul, hu, smul_zero]
  refine ⟨hsplit_deg 2 (Or.inl rfl), hsplit_deg 4 (Or.inr rfl), fun z => ?_⟩
  obtain ⟨a, ha⟩ := deg6_of_crossProdSpan x₀ y₀ (psiLoopY45Class4 S σ ι ψ)
    hX_span0 hY_span0 hX_van1 hY_van hY_span4 (hspan 6 (by decide)) z
  exact ⟨a, psiLoopY45Class4 S σ ι ψ, ha⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic
