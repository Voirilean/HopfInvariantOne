import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.SuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.Basic

/-!
# Serre (1953) Theorem 2 in stable degree `m + 4` (`m ≥ 6`)

Reduces `StableEMDeg4Span` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4`) to three
independent, flat parallel obligations:
1. `EMSpaceSuspDeg4Inj`: suspension injectivity `H^{n+5}(K(ℤ₂, n+1); ℤ₂) ↪ H^{n+5}(Σ K(ℤ₂, n); ℤ₂)`
   for `n ≥ 4`.
2. `EMSpaceDeg4BaseDimBound`: `dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`.
3. `Sq3Sq1NonzeroDeg4`: nonvanishing of `Sq^3 Sq^1` on some degree-4 cohomology class.

Together with `SuspensionV2.suspensionStatement`, `ProjectiveSpaces.Main.projectiveSpacesStatement`,
and simplicial cohomology representability (`rep_by_simpMap` + `counit_cohomology_bijective`),
(1)–(2) bound `H^{m+4}(emSpace m; ℤ₂)` by an injection into `Fin 2 → ZMod 2`, while (3) and `ℝP^∞`
prove `Sq^4 ι_m` and `Sq^3 Sq^1 ι_m` are `ℤ₂`-linearly independent, hence span by cardinality `4`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma susp_cohomologyCast {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a)
    (x : SingCohomology X a) :
    σ.susp b (h ▸ ha) (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

private lemma exists_inj_to_base
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hSusp : EMSpaceSuspDeg4Inj) :
    ∀ d : ℕ, ∃ g : SingCohomology (emSpace (4 + d)) ((4 + d) + 4) →ₗ[ZMod 2]
        SingCohomology (emSpace 4) 8, Function.Injective g := by
  intro d
  induction d with
  | zero =>
    exact ⟨LinearMap.id, Function.injective_id⟩
  | succ d ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨ε, hε⟩ := hSusp (4 + d) (by omega)
    let step : SingCohomology (emSpace (4 + (d + 1))) ((4 + (d + 1)) + 4) →ₗ[ZMod 2]
        SingCohomology (emSpace (4 + d)) ((4 + d) + 4) :=
      ((σ.susp ((4 + d) + 4) (by omega)).symm.toLinearMap).comp
        ((cohomologyCast (by omega : (4 + d) + 5 = ((4 + d) + 4) + 1)).toLinearMap.comp
          ((cohomologyMap ε ((4 + d) + 5)).comp
            (cohomologyCast (by omega : (4 + (d + 1)) + 4 = (4 + d) + 5)).toLinearMap))
    refine ⟨g.comp step, ?_⟩
    exact hg.comp
      ((σ.susp ((4 + d) + 4) (by omega)).symm.injective.comp
        ((cohomologyCast (by omega : (4 + d) + 5 = ((4 + d) + 4) + 1)).injective.comp
          (hε.comp
            (cohomologyCast (by omega : (4 + (d + 1)) + 4 = (4 + d) + 5)).injective)))

private lemma rel_of_emSpace
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (m : ℕ) (hm : 1 ≤ m) (c₁ c₂ : ZMod 2)
    (hrel : c₁ • S.sq 4 m (ι.ι m) +
      c₂ • cohomologyCast (by omega : (m + 1) + 3 = m + 4)
        (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m))) = 0) :
    ∀ (X : Type) [TopologicalSpace X] (u : SingCohomology X m),
      c₁ • S.sq 4 m u +
        c₂ • cohomologyCast (by omega : (m + 1) + 3 = m + 4)
          (S.sq 3 (m + 1) (S.sq 1 m u)) = 0 := by
  intro X _ u
  obtain ⟨φ, hφ⟩ := rep_by_simpMap m hm u
  let g : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hg : cohomologyMap g m (ι.ι m) = cohomologyMap (geomRealCounit X) m u := by
    apply (geomRealCohomIso (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]
  apply (counit_cohomology_bijective X (m + 4)).1
  have h1 : cohomologyMap (geomRealCounit X) (m + 4) (S.sq 4 m u) =
      cohomologyMap g (m + 4) (S.sq 4 m (ι.ι m)) := by
    rw [← hS.natural 4 (geomRealCounit X) m u, ← hg, hS.natural 4 g m (ι.ι m)]
  have h2 : cohomologyMap (geomRealCounit X) (m + 4)
      (cohomologyCast (by omega : (m + 1) + 3 = m + 4) (S.sq 3 (m + 1) (S.sq 1 m u))) =
      cohomologyMap g (m + 4)
        (cohomologyCast (by omega : (m + 1) + 3 = m + 4) (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m)))) := by
    rw [cohomologyMap_cohomologyCast, ← hS.natural 3 (geomRealCounit X) (m + 1),
      ← hS.natural 1 (geomRealCounit X) m, ← hg,
      hS.natural 1 g m, hS.natural 3 g (m + 1), ← cohomologyMap_cohomologyCast]
  calc cohomologyMap (geomRealCounit X) (m + 4)
        (c₁ • S.sq 4 m u + c₂ • cohomologyCast (by omega : (m + 1) + 3 = m + 4)
          (S.sq 3 (m + 1) (S.sq 1 m u)))
      = c₁ • cohomologyMap (geomRealCounit X) (m + 4) (S.sq 4 m u) +
          c₂ • cohomologyMap (geomRealCounit X) (m + 4)
            (cohomologyCast (by omega : (m + 1) + 3 = m + 4) (S.sq 3 (m + 1) (S.sq 1 m u))) := by
        rw [map_add, map_smul, map_smul]
    _ = c₁ • cohomologyMap g (m + 4) (S.sq 4 m (ι.ι m)) +
          c₂ • cohomologyMap g (m + 4)
            (cohomologyCast (by omega : (m + 1) + 3 = m + 4) (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m)))) := by
        rw [h1, h2]
    _ = cohomologyMap g (m + 4)
          (c₁ • S.sq 4 m (ι.ι m) + c₂ • cohomologyCast (by omega : (m + 1) + 3 = m + 4)
            (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m)))) := by
        rw [map_add, map_smul, map_smul]
    _ = cohomologyMap (geomRealCounit X) (m + 4) 0 := by
        rw [hrel, map_zero, map_zero]

private lemma rel_desusp_step
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionProps S σ)
    (c₁ c₂ : ZMod 2) (n : ℕ) (hn : 1 ≤ n)
    (hnext : ∀ (X : Type) [TopologicalSpace X] (u : SingCohomology X (n + 1)),
      c₁ • S.sq 4 (n + 1) u +
        c₂ • cohomologyCast (by omega : ((n + 1) + 1) + 3 = (n + 1) + 4)
          (S.sq 3 ((n + 1) + 1) (S.sq 1 (n + 1) u)) = 0) :
    ∀ (X : Type) [TopologicalSpace X] (u : SingCohomology X n),
      c₁ • S.sq 4 n u +
        c₂ • cohomologyCast (by omega : (n + 1) + 3 = n + 4)
          (S.sq 3 (n + 1) (S.sq 1 n u)) = 0 := by
  intro X _ u
  apply (σ.susp (n + 4) (by omega)).injective
  apply (cohomologyCast (by omega : (n + 4) + 1 = (n + 1) + 4)).injective
  rw [map_zero, map_zero, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  have h1 : cohomologyCast (by omega : (n + 4) + 1 = (n + 1) + 4)
      (σ.susp (n + 4) (by omega) (S.sq 4 n u)) =
      S.sq 4 (n + 1) (σ.susp n hn u) :=
    hσ.susp_sq 4 n hn u
  have h2 : cohomologyCast (by omega : (n + 4) + 1 = (n + 1) + 4)
      (σ.susp (n + 4) (by omega)
        (cohomologyCast (by omega : (n + 1) + 3 = n + 4)
          (S.sq 3 (n + 1) (S.sq 1 n u)))) =
      cohomologyCast (by omega : ((n + 1) + 1) + 3 = (n + 1) + 4)
        (S.sq 3 ((n + 1) + 1) (S.sq 1 (n + 1) (σ.susp n hn u))) := by
    rw [susp_cohomologyCast σ (by omega : (n + 1) + 3 = n + 4) (by omega),
      cohomologyCast_trans]
    have hsplit : cohomologyCast (by omega : ((n + 1) + 3) + 1 = (n + 1) + 4)
        (σ.susp ((n + 1) + 3) (by omega) (S.sq 3 (n + 1) (S.sq 1 n u))) =
        cohomologyCast (by omega : ((n + 1) + 1) + 3 = (n + 1) + 4)
          (cohomologyCast (by omega : ((n + 1) + 3) + 1 = ((n + 1) + 1) + 3)
            (σ.susp ((n + 1) + 3) (by omega) (S.sq 3 (n + 1) (S.sq 1 n u)))) := by
      rw [cohomologyCast_trans]
    rw [hsplit, hσ.susp_sq 3 (n + 1) (by omega) (S.sq 1 n u)]
    have hs1 : σ.susp (n + 1) (by omega) (S.sq 1 n u) =
        S.sq 1 (n + 1) (σ.susp n hn u) := by
      have h := hσ.susp_sq 1 n hn u
      simpa only [cohomologyCast_rfl] using h
    rw [hs1]
  rw [h1, h2]
  exact hnext (Suspension X) (σ.susp n hn u)

private lemma rel_desusp_iter
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S) (hσ : SuspensionProps S σ)
    (c₁ c₂ : ZMod 2) :
    ∀ d : ℕ,
      (∀ (X : Type) [TopologicalSpace X] (u : SingCohomology X (4 + d)),
        c₁ • S.sq 4 (4 + d) u +
          c₂ • cohomologyCast (by omega : ((4 + d) + 1) + 3 = (4 + d) + 4)
            (S.sq 3 ((4 + d) + 1) (S.sq 1 (4 + d) u)) = 0) →
      (∀ (X : Type) [TopologicalSpace X] (u : SingCohomology X 4),
        c₁ • S.sq 4 4 u +
          c₂ • cohomologyCast (by omega : (4 + 1) + 3 = 4 + 4)
            (S.sq 3 (4 + 1) (S.sq 1 4 u)) = 0) := by
  intro d
  induction d with
  | zero =>
    intro h
    exact h
  | succ d ih =>
    intro h
    exact ih (rel_desusp_step S σ hσ c₁ c₂ (4 + d) (by omega) h)

/-- Serre (1953), Theorem 2 in stable degree `m + 4` (`m ≥ 6`). -/
theorem stableEMDeg4Span : StableEMDeg4Span := by
  intro S hS ι m hm b
  obtain ⟨σ, hσ⟩ := HopfInvariantOne.Impl.SecondaryOps.SuspensionV2.suspensionStatement S hS
  obtain ⟨d, rfl⟩ : ∃ d, m = 4 + d := ⟨m - 4, by omega⟩
  obtain ⟨g, hg⟩ := exists_inj_to_base S σ
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.SuspInj.Basic.emSpaceSuspDeg4Inj d
  obtain ⟨f, hf⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic.emSpaceDeg4BaseDimBound
  let e : SingCohomology (emSpace (4 + d)) ((4 + d) + 4) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    f.comp g
  have he : Function.Injective e := hf.comp hg
  let v₁ : SingCohomology (emSpace (4 + d)) ((4 + d) + 4) := S.sq 4 (4 + d) (ι.ι (4 + d))
  let v₂ : SingCohomology (emSpace (4 + d)) ((4 + d) + 4) :=
    cohomologyCast (by omega : ((4 + d) + 1) + 3 = (4 + d) + 4)
      (S.sq 3 ((4 + d) + 1) (S.sq 1 (4 + d) (ι.ι (4 + d))))
  have hind : ∀ c₁ c₂ : ZMod 2, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hrel
    have hdeg4 := rel_desusp_iter S σ hσ c₁ c₂ d (rel_of_emSpace S hS ι (4 + d) (by omega) c₁ c₂ hrel)
    have hc1 : c₁ = 0 := by
      obtain ⟨_, ⟨RP, hRP⟩⟩ := HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS
      have h := hdeg4 RP.space (cupPowOdd RP.x 4)
      have hsq1 : S.sq 1 4 (cupPowOdd RP.x 4) = 0 := by
        rw [hRP.sq 4 1]
        have hc : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := by decide
        rw [hc, zero_smul]
      have hsq4 : S.sq 4 4 (cupPowOdd RP.x 4) = cupPowOdd RP.x 8 := by
        rw [hRP.sq 4 4]
        have hc : ((Nat.choose 4 4 : ℕ) : ZMod 2) = 1 := by decide
        rw [hc, one_smul]
      rw [hsq1, map_zero, map_zero, smul_zero, add_zero, hsq4] at h
      rcases smul_eq_zero.mp h with h0 | hpow
      · exact h0
      · exact (hRP.pow_ne_zero 8 hpow).elim
    have hc2 : c₂ = 0 := by
      obtain ⟨X, _, x, hx⟩ :=
        HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.Basic.sq3Sq1NonzeroDeg4 S hS
      have h := hdeg4 X x
      rw [hc1, zero_smul, zero_add] at h
      rcases smul_eq_zero.mp h with h0 | hcast
      · exact h0
      · exfalso
        apply hx
        exact (cohomologyCast (by omega : (4 + 1) + 3 = 4 + 4)).injective (by rw [hcast, map_zero])
    exact ⟨hc1, hc2⟩
  let Φ : ZMod 2 × ZMod 2 → (Fin 2 → ZMod 2) := fun p => e (p.1 • v₁ + p.2 • v₂)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hEq
    have hv : a₁ • v₁ + a₂ • v₂ = b₁ • v₁ + b₂ • v₂ := he hEq
    have hsub : (a₁ - b₁) • v₁ + (a₂ - b₂) • v₂ = 0 := by
      rw [sub_smul, sub_smul]
      calc a₁ • v₁ - b₁ • v₁ + (a₂ • v₂ - b₂ • v₂)
          = (a₁ • v₁ + a₂ • v₂) - (b₁ • v₁ + b₂ • v₂) := by abel
        _ = 0 := sub_eq_zero.mpr hv
    obtain ⟨h1, h2⟩ := hind (a₁ - b₁) (a₂ - b₂) hsub
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = Fintype.card (Fin 2 → ZMod 2) := by decide
  have hΦ_surj : Function.Surjective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩ |>.2
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := hΦ_surj (e b)
  exact ⟨c₁, c₂, (he hc).symm⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Basic
