import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp

/-!
# Stable fiber exactness, Steenrod naturality, and desuspension helpers for `AuxVanish`

Provides clean, reusable helpers for reducing `CosetSquaringStableAuxVanish` to
`AuxCycleDecomp`, `AuxStdCycleVanish`, and `AuxStableEMSpan`:
1. `ker_eq_range_proj`: stable-range Serre exactness `ker(i''^*) ⊆ im(p''^*)` on `E''` in
   degrees `3·2^{k+1} + q` (`1 ≤ q ≤ 2^{k+2} - 1`).
2. `desusp_of_pullback` / `desusp_unique_of_eq`: `2^{k+2}`-fold desuspension of pullbacks along
   `g : |Sing(Σ^{2^{k+2}} ℂP^∞)| → E''`.
3. `pullback_act_desusp` / `pullback_proj_act_desusp`: naturality of Steenrod actions and
   projection pullbacks under `g^*` and `iterSuspEquiv`.
4. `fiber_act_multiCoefAct` / `multiCoefAct_add_sum`: compatibility of `multiCoefAct` with
   left Steenrod multiplication and finite sums.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.FiberHelpers

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp

noncomputable section

lemma ker_eq_range_proj {S : SteenrodSquareOperations} {ι : EMFundClasses}
    {k : ℕ} (hk : 3 ≤ k) (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (q : ℕ) (hq_lo : 1 ≤ q) (hq_hi : q ≤ 2 ^ (k + 2) - 1)
    (D : SingCohomology
      (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
      (3 * 2 ^ (k + 1) + q))
    (hD : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
      (3 * 2 ^ (k + 1) + q) D = 0) :
    ∃ z : SingCohomology (emSpace (3 * 2 ^ (k + 1))) (3 * 2 ^ (k + 1) + q),
      D = cohomologyMap
        (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1) + q) z := by
  let m := 3 * 2 ^ (k + 1)
  let deg := m + q
  let f := k''.kMap
  let x₀ := emBasepoint m
  let b₀ := f x₀
  let E := HomotopyFiber f b₀
  let p := homotopyFiberProj f b₀
  let F : Set E := p ⁻¹' {x₀}
  have hpow : 16 ≤ 2 ^ (k + 1) := by
    calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hB : IsNConnected (m - 1) (emSpace m) :=
    isNConnected_emSpace m (by omega)
  have hK : IsNConnected (m - 1) (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) := by
    refine isNConnected_pi (fun j => ?_)
    have hpos : 1 ≤ degC0'' k j := degC0''_pos k j
    exact isNConnected_mono (by omega : m - 1 ≤ (m + degC0'' k j) - 1)
      (isNConnected_emSpace (m + degC0'' k j) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg f e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl f x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hD_F : cohomologyMap (subtypeIncl F) deg D = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hD, map_zero]
  have hD_mem : D ∈ LinearMap.range (relToAbsMap E F deg) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F deg,
      LinearMap.mem_ker]
    exact hD_F
  obtain ⟨u, hu⟩ := hD_mem
  have hdeg_succ : (deg - 1) + 1 = deg := by dsimp only [deg, m]; omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) deg) := by
    rw [← hdeg_succ]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) (by dsimp only [m]; omega) hB hK f x₀
      (r := deg - 1) (by dsimp only [m, deg]; omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} deg v, ?_⟩
  have hnat : ∀ (d : ℕ) (w : RelSingCohomology (emSpace m) {x₀} d),
      cohomologyMap p d (relToAbsMap (emSpace m) {x₀} d w) =
      relToAbsMap E F d (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) d w) := by
    intro d w
    cases d with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  symm
  rw [hnat deg v, hv, hu]

lemma desusp_eq_deg (k q : ℕ) :
    2 * 2 ^ k + q + 2 ^ (k + 2) = 3 * 2 ^ (k + 1) + q := by
  rw [Nat.pow_succ, Nat.pow_succ]; ring

lemma desusp_of_pullback {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {ι : EMFundClasses} {k : ℕ} {CP : ComplexProjectiveSpaceData}
    {k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))}
    (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
      HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))))
    (q : ℕ)
    (η_univ : SingCohomology
      (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
      (3 * 2 ^ (k + 1) + q)) :
    ∃ η : SingCohomology CP.space (2 * 2 ^ k + q),
      cohomologyMap g (3 * 2 ^ (k + 1) + q) η_univ =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
          (3 * 2 ^ (k + 1) + q)
          (cohomologyCast (desusp_eq_deg k q)
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q)
              (by have := Nat.two_pow_pos k; omega) η)) := by
  let X := iterSusp (2 ^ (k + 2)) CP.space
  let deg := 3 * 2 ^ (k + 1) + q
  have h1 : 1 ≤ 2 * 2 ^ k + q := by have := Nat.two_pow_pos k; omega
  let e1 := counitEquiv X deg
  let e2 := iterSuspEquiv (X := CP.space) S σ (2 ^ (k + 2)) (2 * 2 ^ k + q) h1
  let η : SingCohomology CP.space (2 * 2 ^ k + q) :=
    e2.symm (cohomologyCast (desusp_eq_deg k q).symm (e1.symm (cohomologyMap g deg η_univ)))
  refine ⟨η, ?_⟩
  change cohomologyMap g deg η_univ =
    e1 (cohomologyCast (desusp_eq_deg k q) (e2 η))
  dsimp only [η]
  rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]
  change cohomologyMap g deg η_univ = e1 (e1.symm (cohomologyMap g deg η_univ))
  exact (LinearEquiv.apply_symm_apply e1 _).symm

lemma desusp_unique_of_eq {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {k : ℕ} {CP : ComplexProjectiveSpaceData} {q : ℕ}
    {x y : SingCohomology CP.space (2 * 2 ^ k + q)}
    (h : cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
          (3 * 2 ^ (k + 1) + q)
          (cohomologyCast (desusp_eq_deg k q)
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q)
              (by have := Nat.two_pow_pos k; omega) x)) =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
          (3 * 2 ^ (k + 1) + q)
          (cohomologyCast (desusp_eq_deg k q)
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q)
              (by have := Nat.two_pow_pos k; omega) y))) :
    x = y := by
  have h1 : 1 ≤ 2 * 2 ^ k + q := by have := Nat.two_pow_pos k; omega
  have h' := (counitEquiv (iterSusp (2 ^ (k + 2)) CP.space) (3 * 2 ^ (k + 1) + q)).injective h
  have h'' := (cohomologyCast (desusp_eq_deg k q)).injective h'
  exact (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q) h1).injective h''

lemma pullback_act_desusp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {k : ℕ} {CP : ComplexProjectiveSpaceData}
    {k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))}
    (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
      HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))))
    {q₁ q₂ d : ℕ} (hq : q₁ + d = q₂)
    (a : ↥(steenrodDegreePiece d))
    (η_univ : SingCohomology
      (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
      (3 * 2 ^ (k + 1) + q₁))
    (η : SingCohomology CP.space (2 * 2 ^ k + q₁))
    (hη : cohomologyMap g (3 * 2 ^ (k + 1) + q₁) η_univ =
      cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
        (3 * 2 ^ (k + 1) + q₁)
        (cohomologyCast (desusp_eq_deg k q₁)
          (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q₁)
            (by have := Nat.two_pow_pos k; omega) η))) :
    cohomologyMap g (3 * 2 ^ (k + 1) + q₂)
        (cohomologyCast (by omega : (3 * 2 ^ (k + 1) + q₁) + d = 3 * 2 ^ (k + 1) + q₂)
          (α.act d a (3 * 2 ^ (k + 1) + q₁) η_univ)) =
      cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
        (3 * 2 ^ (k + 1) + q₂)
        (cohomologyCast (desusp_eq_deg k q₂)
          (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q₂)
            (by have := Nat.two_pow_pos k; omega)
            (cohomologyCast (by omega : (2 * 2 ^ k + q₁) + d = 2 * 2 ^ k + q₂)
              (α.act d a (2 * 2 ^ k + q₁) η)))) := by
  have h1 : 1 ≤ 2 * 2 ^ k + q₁ := by have := Nat.two_pow_pos k; omega
  rw [cohomologyMap_cast, ← hα.act_natural, hη, hα.act_natural, ← cohomologyMap_cast]
  congr 1
  rw [act_cohomologyCast α d a (desusp_eq_deg k q₁), cohomologyCast_comp,
    ← iterSuspEquiv_act hα hσ.props (2 ^ (k + 2)) d a (2 * 2 ^ k + q₁) h1 η,
    cohomologyCast_comp,
    iterSuspEquiv_cast σ (2 ^ (k + 2)) (by omega : (2 * 2 ^ k + q₁) + d = 2 * 2 ^ k + q₂)
      (by omega),
    cohomologyCast_comp]

lemma pullback_proj_act_desusp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {k : ℕ} {CP : ComplexProjectiveSpaceData}
    {k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))}
    (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
      HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))))
    (hg_base :
      cohomologyMap ((homotopyFiberProj _ _).comp g) (3 * 2 ^ (k + 1))
          (ι.ι (3 * 2 ^ (k + 1))) =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
          (cohomologyCast
            (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
              2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
              (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))))
    (q : ℕ) (a : ↥(steenrodDegreePiece q)) :
    cohomologyMap g (3 * 2 ^ (k + 1) + q)
        (cohomologyMap
          (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (3 * 2 ^ (k + 1) + q)
          (α.act q a (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) =
      cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
        (3 * 2 ^ (k + 1) + q)
        (cohomologyCast (desusp_eq_deg k q)
          (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + q)
            (by have := Nat.two_pow_pos k; omega)
            (α.act q a (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))) := by
  have h1 : 1 ≤ 2 * 2 ^ k := by have := Nat.two_pow_pos k; omega
  have hcomp :
      cohomologyMap g (3 * 2 ^ (k + 1) + q)
        (cohomologyMap
          (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (3 * 2 ^ (k + 1) + q)
          (α.act q a (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) =
      cohomologyMap
        ((homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))).comp g)
        (3 * 2 ^ (k + 1) + q)
        (α.act q a (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))) := by
    rw [cohomologyMap_comp, LinearMap.comp_apply]
  rw [hcomp, ← hα.act_natural, hg_base, hα.act_natural]
  congr 1
  rw [act_cohomologyCast α q a
      (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
        2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1)),
    ← iterSuspEquiv_act hα hσ.props (2 ^ (k + 2)) q a (2 * 2 ^ k) h1 (cupPowEven CP.y (2 ^ k)),
    cohomologyCast_comp]

private lemma act_cast_deg_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {d1 d2 q r : ℕ} (hd : d1 = d2)
    (h1 : q + d1 = r) (h2 : q + d2 = r)
    {x : SteenrodAlgebra} (hx1 : x ∈ steenrodDegreePiece d1) (hx2 : x ∈ steenrodDegreePiece d2)
    (y : SingCohomology X q) :
    cohomologyCast h1 (α.act d1 ⟨x, hx1⟩ q y) = cohomologyCast h2 (α.act d2 ⟨x, hx2⟩ q y) := by
  subst hd; rfl

lemma multiCoefAct_mul_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    (k m M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (N - M))
    (u : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hu : ∀ i : Fin (2 * (k + 1)),
      (M < degC0'' k i → u i = 0) ∧ u i ∈ steenrodDegreePiece (M - degC0'' k i))
    {X : Type} [TopologicalSpace X] (i : Fin (2 * (k + 1)))
    (y : SingCohomology X (m + degC0'' k i - 1)) :
    cohomologyCast (by omega : (m + (M - 1)) + (N - M) = m + (N - 1))
      (α.act (N - M) ⟨a, ha⟩ (m + (M - 1))
        (multiCoefAct S α k m M hM u hu i y)) =
    multiCoefAct S α k m N (by omega)
      (fun j => a * u j)
      (fun j => by
        dsimp only
        refine ⟨fun hlt => by rw [(hu j).1 (by omega), mul_zero], ?_⟩
        by_cases hle : degC0'' k j ≤ M
        · have hmul := steenrodDegreePiece_mul_mem ha (hu j).2
          have heq : (N - M) + (M - degC0'' k j) = N - degC0'' k j := by omega
          rw [heq] at hmul; exact hmul
        · rw [(hu j).1 (by omega), mul_zero]; exact Submodule.zero_mem _)
      i y := by
  unfold multiCoefAct
  by_cases hleM : degC0'' k i ≤ M
  · have hleN : degC0'' k i ≤ N := le_trans hleM hMN
    simp only [hleM, hleN, ↓reduceDIte]
    have hpos : 1 ≤ degC0'' k i := degC0''_pos k i
    have hmem : a * u i ∈ steenrodDegreePiece ((N - M) + (M - degC0'' k i)) :=
      steenrodDegreePiece_mul_mem ha (hu i).2
    have hmul := hα.act_mul (N - M) (M - degC0'' k i) ⟨a, ha⟩ ⟨u i, (hu i).2⟩
      (m + degC0'' k i - 1) y hmem
    rw [act_cohomologyCast α (N - M) ⟨a, ha⟩
        (by omega : (m + degC0'' k i - 1) + (M - degC0'' k i) = m + (M - 1)),
      cohomologyCast_comp, ← hmul, cohomologyCast_comp]
    have hd : (N - M) + (M - degC0'' k i) = N - degC0'' k i := by omega
    exact act_cast_deg_eq α hd _ _ hmem _ y
  · simp only [hleM, ↓reduceDIte, map_zero]
    split_ifs with hleN
    · have hu0 : u i = 0 := (hu i).1 (by omega)
      have h0 : (⟨a * u i, by rw [hu0, mul_zero]; exact Submodule.zero_mem _⟩ :
          ↥(steenrodDegreePiece (N - degC0'' k i))) = 0 := by
        ext; simp [hu0]
      change (0 : SingCohomology X (m + (N - 1))) =
        cohomologyCast _ (α.act (N - degC0'' k i) ⟨a * u i, _⟩ _ y)
      rw [h0, act_zero_elem hα, map_zero]
    · rfl

lemma multiCoefAct_ext_sum {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {ι : Type*} (s : Finset ι)
    (k m N : ℕ) (hN : 1 ≤ N)
    (f : ι → Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hf : ∀ t ∈ s, ∀ i : Fin (2 * (k + 1)),
      (N < degC0'' k i → f t i = 0) ∧ f t i ∈ steenrodDegreePiece (N - degC0'' k i))
    (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hw : ∀ i : Fin (2 * (k + 1)),
      (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i))
    (hsum : ∀ i : Fin (2 * (k + 1)), w i = ∑ t ∈ s, f t i)
    {X : Type} [TopologicalSpace X] (i : Fin (2 * (k + 1)))
    (y : SingCohomology X (m + degC0'' k i - 1)) :
    multiCoefAct S α k m N hN w hw i y =
      ∑ t ∈ s.attach, multiCoefAct S α k m N hN (f t.1) (hf t.1 t.2) i y := by
  unfold multiCoefAct
  split_ifs with hle
  · rw [← map_sum]
    congr 1
    have hsub : (⟨w i, (hw i).2⟩ : ↥(steenrodDegreePiece (N - degC0'' k i))) =
        ∑ t ∈ s.attach, ⟨f t.1 i, (hf t.1 t.2 i).2⟩ := by
      ext
      simp only [AddSubmonoidClass.coe_finset_sum]
      rw [hsum i]
      exact (Finset.sum_attach s (fun t => f t i)).symm
    rw [hsub]
    have hact_sum : ∀ (T : Finset { x // x ∈ s })
        (g : { x // x ∈ s } → ↥(steenrodDegreePiece (N - degC0'' k i))),
        α.act (N - degC0'' k i) (∑ x ∈ T, g x) (m + degC0'' k i - 1) y =
          ∑ x ∈ T, α.act (N - degC0'' k i) (g x) (m + degC0'' k i - 1) y := by
      intro T g
      induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact act_zero_elem hα (N - degC0'' k i) (m + degC0'' k i - 1) y
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hα.act_add, ih]
    exact hact_sum s.attach (fun t => ⟨f t.1 i, (hf t.1 t.2 i).2⟩)
  · simp

lemma multiCoefAct_add {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    (k m N : ℕ) (hN : 1 ≤ N)
    (u v w : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hu : ∀ i, (N < degC0'' k i → u i = 0) ∧ u i ∈ steenrodDegreePiece (N - degC0'' k i))
    (hv : ∀ i, (N < degC0'' k i → v i = 0) ∧ v i ∈ steenrodDegreePiece (N - degC0'' k i))
    (hw : ∀ i, (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i))
    (hadd : ∀ i, w i = u i + v i)
    {X : Type} [TopologicalSpace X] (i : Fin (2 * (k + 1)))
    (y : SingCohomology X (m + degC0'' k i - 1)) :
    multiCoefAct S α k m N hN w hw i y =
      multiCoefAct S α k m N hN u hu i y + multiCoefAct S α k m N hN v hv i y := by
  unfold multiCoefAct
  split_ifs with hle
  · rw [← map_add]
    congr 1
    have hsub : (⟨w i, (hw i).2⟩ : ↥(steenrodDegreePiece (N - degC0'' k i))) =
        ⟨u i, (hu i).2⟩ + ⟨v i, (hv i).2⟩ := by
      ext; exact hadd i
    rw [hsub, hα.act_add]
  · simp

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.FiberHelpers
