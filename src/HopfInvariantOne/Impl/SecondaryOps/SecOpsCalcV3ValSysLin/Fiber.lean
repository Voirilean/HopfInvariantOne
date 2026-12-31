import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet
import HopfInvariantOne.Impl.SteenrodMilnor.Grading

/-!
# Coordinate-Forgetting Maps and Universal Fiber Calculation for `UniversalCosetSysLin`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Fiber

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

/-- Coordinate-forgetting map `∏_{r ≤ J₂} K(ℤ₂, m + 2^r) → ∏_{r ≤ J₁} K(ℤ₂, m + 2^r)`. -/
def forgetProd (m J₁ J₂ : ℕ) (hJ : J₁ ≤ J₂) :
    C(∀ j : Fin (J₂ + 1), emSpace (m + 2 ^ j.1),
      ∀ j : Fin (J₁ + 1), emSpace (m + 2 ^ j.1)) where
  toFun x j := x ⟨j.1, by omega⟩
  continuous_toFun :=
    continuous_pi fun (j : Fin (J₁ + 1)) => continuous_apply (⟨j.1, by omega⟩ : Fin (J₂ + 1))

/-- Strict map on homotopy fibers induced by `forgetProd`. -/
def forgetHofib
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (m : ℕ) (hm : 1 ≤ m) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) :
    C(HomotopyFiber (prodSqMap sqMap m hm J₂) (prodSqMap sqMap m hm J₂ (emBasepoint m)),
      HomotopyFiber (prodSqMap sqMap m hm J₁) (prodSqMap sqMap m hm J₁ (emBasepoint m))) where
  toFun e :=
    ⟨(e.1.1, (forgetProd m J₁ J₂ hJ).comp e.1.2),
      ⟨(congrArg (forgetProd m J₁ J₂ hJ) e.2.1).trans (funext fun _ => rfl),
       (congrArg (forgetProd m J₁ J₂ hJ) e.2.2).trans (funext fun _ => rfl)⟩⟩
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prod_mk
      ((ContinuousMap.continuous_postcomp (forgetProd m J₁ J₂ hJ)).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- Strict map on loop spaces induced by `forgetProd`. -/
def forgetLoop
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (m : ℕ) (hm : 1 ≤ m) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) :
    C(LoopSpace (∀ j : Fin (J₂ + 1), emSpace (m + 2 ^ j.1))
        (prodSqMap sqMap m hm J₂ (emBasepoint m)),
      LoopSpace (∀ j : Fin (J₁ + 1), emSpace (m + 2 ^ j.1))
        (prodSqMap sqMap m hm J₁ (emBasepoint m))) where
  toFun γ :=
    ⟨(forgetProd m J₁ J₂ hJ).comp γ.1,
      ⟨(congrArg (forgetProd m J₁ J₂ hJ) γ.2.1).trans (funext fun _ => rfl),
       (congrArg (forgetProd m J₁ J₂ hJ) γ.2.2).trans (funext fun _ => rfl)⟩⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp (forgetProd m J₁ J₂ hJ)).comp
      continuous_subtype_val).subtype_mk _

lemma forgetLoop_loopClass
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (m : ℕ) (hm : 1 ≤ m) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) (r : Fin (J₁ + 1)) :
    cohomologyMap (forgetLoop sqMap m hm hJ) (m + 2 ^ r.1 - 1)
        (loopClass S σ ι m J₁ hm (prodSqMap sqMap m hm J₁ (emBasepoint m)) r) =
      loopClass S σ ι m J₂ hm (prodSqMap sqMap m hm J₂ (emBasepoint m)) ⟨r.1, by omega⟩ := by
  have hr1 : 1 ≤ m + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
  apply (σ.susp (m + 2 ^ r.1 - 1) hr1).injective
  rw [hσ.natural (forgetLoop sqMap m hm hJ) (m + 2 ^ r.1 - 1) hr1]
  unfold loopClass
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, cohomologyMap_cast,
    ← LinearMap.comp_apply, ← cohomologyMap_comp]
  congr 1
  have hcomp :
      ((emProdProj m J₁ r).comp (evalLoop _ (prodSqMap sqMap m hm J₁ (emBasepoint m)))).comp
        (suspMap (forgetLoop sqMap m hm hJ)) =
      (emProdProj m J₂ ⟨r.1, by omega⟩).comp
        (evalLoop _ (prodSqMap sqMap m hm J₂ (emBasepoint m))) := by
    ext z
    induction z using Quot.ind with
    | _ p =>
      rcases p with ⟨γ, t⟩
      simp only [ContinuousMap.comp_apply, emProdProj, evalLoop, suspMap, forgetLoop, forgetProd,
        ContinuousMap.coe_mk]
  rw [hcomp]

/-- Universal class `Ψ_m = ∑_p a_p · (forgetHofib_p)^*(φ_{p,m})` on `E_{m,k}`. -/
def psiM {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (U : UniversalCosetSystem S α σ ι) {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    (m : ℕ) (hm : 1 ≤ m) :
    SingCohomology
      (HomotopyFiber (prodSqMap U.sqMap m hm k) (prodSqMap U.sqMap m hm k (emBasepoint m)))
      (m + ((2 ^ (k + 1) + 1) - 1)) :=
  ∑ p : PairIdx k,
    cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
      (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
        (cohomologyMap (forgetHofib U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt))
          (m + (pairDeg p - 1))
          ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm).φ))

private lemma act_finset_sum {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {ι_idx : Type*} (s : Finset ι_idx) (deg n : ℕ)
    (f : ι_idx → ↥(steenrodDegreePiece deg)) (x : SingCohomology X n) :
    (∑ i ∈ s, α.act deg (f i) n x) = α.act deg (∑ i ∈ s, f i) n x := by
  induction s using Finset.induction_on with
  | empty => simp [act_zero_elem hα]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, hα.act_add]

private lemma syzygy_mul_mem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (d : SyzygyData S α k) (p : PairIdx k) (r : Fin (k + 1)) :
    d.a p * d.Z p r.1 ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - 2 ^ r.1) := by
  by_cases hle : 2 ^ r.1 ≤ pairDeg p
  · have hmul := steenrodDegreePiece_mul_mem _ _ (d.ha p) (d.hN p r.1).2
    have hdeg : (2 ^ (k + 1) + 1 - pairDeg p) + (pairDeg p - 2 ^ r.1) =
        2 ^ (k + 1) + 1 - 2 ^ r.1 := by
      have hQ := d.hQ p; omega
    rwa [hdeg] at hmul
  · have hgt : p.1.2.val < r.1 := by
      by_contra hle'
      push_neg at hle'
      have hp : 2 ^ r.1 ≤ 2 ^ p.1.2.val := Nat.pow_le_pow_right (by omega) hle'
      have hpd : 2 ^ p.1.2.val ≤ pairDeg p := by
        unfold pairDeg; exact Nat.le_add_left _ _
      omega
    rw [d.hcut p r.1 hgt, mul_zero]
    exact Submodule.zero_mem _

private lemma act_cast_eq_deg {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {d₁ d₂ n N : ℕ} (hd : d₁ = d₂)
    {x : SteenrodAlgebra} (hx₁ : x ∈ steenrodDegreePiece d₁) (hx₂ : x ∈ steenrodDegreePiece d₂)
    (h₁ : n + d₁ = N) (h₂ : n + d₂ = N) (u : SingCohomology X n) :
    cohomologyCast h₁ (α.act d₁ ⟨x, hx₁⟩ n u) = cohomologyCast h₂ (α.act d₂ ⟨x, hx₂⟩ n u) := by
  subst hd; rfl

lemma psiM_fiber_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    (m : ℕ) (hm : 1 ≤ m) :
    cohomologyMap (homotopyFiberIncl (prodSqMap U.sqMap m hm k) (emBasepoint m))
        (m + ((2 ^ (k + 1) + 1) - 1)) (psiM U d hrel m hm) = 0 := by
  let term : PairIdx k → Fin (k + 1) →
      SingCohomology
        (LoopSpace (∀ j : Fin (k + 1), emSpace (m + 2 ^ j.1))
          (prodSqMap U.sqMap m hm k (emBasepoint m)))
        (m + ((2 ^ (k + 1) + 1) - 1)) := fun p r =>
    cohomologyCast (by
        have h1 : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp r.2)
        have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 := Nat.two_pow_pos r.1
        omega)
      (α.act (2 ^ (k + 1) + 1 - 2 ^ r.1) ⟨d.a p * d.Z p r.1, syzygy_mul_mem d p r⟩
        (m + 2 ^ r.1 - 1)
        (loopClass S σ ι m k hm (prodSqMap U.sqMap m hm k (emBasepoint m)) r))
  have hterm : ∀ p : PairIdx k,
      cohomologyMap (homotopyFiberIncl (prodSqMap U.sqMap m hm k) (emBasepoint m))
          (m + ((2 ^ (k + 1) + 1) - 1))
          (cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
            (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
              (cohomologyMap (forgetHofib U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt))
                (m + (pairDeg p - 1))
                ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm).φ))) =
        ∑ r : Fin (k + 1), term p r := by
    intro p
    have hpull :
        cohomologyMap (homotopyFiberIncl (prodSqMap U.sqMap m hm k) (emBasepoint m))
            (m + (pairDeg p - 1))
            (cohomologyMap (forgetHofib U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt))
              (m + (pairDeg p - 1))
              ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm).φ) =
          cohomologyMap (forgetLoop U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt))
            (m + (pairDeg p - 1))
            (cohomologyMap (homotopyFiberIncl (prodSqMap U.sqMap m hm p.1.2.val) (emBasepoint m))
              (m + (pairDeg p - 1))
              ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm).φ) :=
      congrArg
        (fun L => L ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm).φ)
        ((cohomologyMap_comp (forgetHofib U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt))
          (homotopyFiberIncl (prodSqMap U.sqMap m hm k) (emBasepoint m)) (m + (pairDeg p - 1))).symm.trans
          (cohomologyMap_comp (homotopyFiberIncl (prodSqMap U.sqMap m hm p.1.2.val) (emBasepoint m))
            (forgetLoop U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt)) (m + (pairDeg p - 1))))
    rw [cohomologyMap_cast, ← hα.act_natural, hpull,
      ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm).hφ_fiber,
      map_sum, map_sum, map_sum]
    have hsub :
        (∑ r : Fin (p.1.2.val + 1),
          cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
            (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
              (cohomologyMap (forgetLoop U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt))
                (m + (pairDeg p - 1))
                (if hr : 2 ^ r.1 ≤ pairDeg p then
                  coefActLow S α (d.Z p) (pairDeg p) (d.hN p) m r.1 hr
                    (loopClass S σ ι m p.1.2.val hm
                      (prodSqMap U.sqMap m hm p.1.2.val (emBasepoint m)) r)
                else 0)))) =
        ∑ r : Fin (p.1.2.val + 1), term p ⟨r.1, by have := p.1.2.isLt; omega⟩ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrle : 2 ^ r.1 ≤ pairDeg p := by
        have h1 : 2 ^ r.1 ≤ 2 ^ p.1.2.val :=
          Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp r.2)
        exact h1.trans (Nat.le_add_left _ _)
      rw [dif_pos hrle]
      unfold coefActLow
      rw [cohomologyMap_cast, ← hα.act_natural,
        forgetLoop_loopClass hσ ι U.sqMap m hm (Nat.lt_succ_iff.mp p.1.2.isLt) r,
        act_cohomologyCast α (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩
          (by have hpos1 := Nat.two_pow_pos p.1.1.val; have hpos2 := Nat.two_pow_pos r.1; unfold pairDeg at hrle ⊢; omega),
        cohomologyCast_comp]
      have hmul_mem : d.a p * d.Z p r.1 ∈
          steenrodDegreePiece ((2 ^ (k + 1) + 1 - pairDeg p) + (pairDeg p - 2 ^ r.1)) :=
        steenrodDegreePiece_mul_mem _ _ (d.ha p) (d.hN p r.1).2
      have hmul := hα.act_mul (2 ^ (k + 1) + 1 - pairDeg p) (pairDeg p - 2 ^ r.1)
        ⟨d.a p, d.ha p⟩ ⟨d.Z p r.1, (d.hN p r.1).2⟩ (m + 2 ^ r.1 - 1)
        (loopClass S σ ι m k hm (prodSqMap U.sqMap m hm k (emBasepoint m))
          ⟨r.1, by have := p.1.2.isLt; omega⟩) hmul_mem
      have hdeg : (2 ^ (k + 1) + 1 - pairDeg p) + (pairDeg p - 2 ^ r.1) =
          2 ^ (k + 1) + 1 - 2 ^ r.1 := by
        have hQ := d.hQ p; omega
      have hmul' := congrArg (cohomologyCast (by
        have h3 := Nat.two_pow_pos r.1; have hQ := d.hQ p; omega :
        (m + 2 ^ r.1 - 1 + (pairDeg p - 2 ^ r.1)) + (2 ^ (k + 1) + 1 - pairDeg p) =
          m + ((2 ^ (k + 1) + 1) - 1))) hmul.symm
      rw [cohomologyCast_comp] at hmul'
      refine hmul'.trans ?_
      exact act_cast_eq_deg α hdeg _ _ _ _ _
    rw [hsub]
    let emb : Fin (p.1.2.val + 1) → Fin (k + 1) :=
      fun r => ⟨r.1, by have := p.1.2.isLt; omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
    · intro r _ hr
      have hgt : p.1.2.val < r.1 := by
        by_contra hle
        push_neg at hle
        apply hr
        exact Finset.mem_image.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      dsimp only [term]
      have h0 : (⟨d.a p * d.Z p r.1, syzygy_mul_mem d p r⟩ :
          ↥(steenrodDegreePiece (2 ^ (k + 1) + 1 - 2 ^ r.1))) = 0 := by
        apply Subtype.ext
        change d.a p * d.Z p r.1 = 0
        rw [d.hcut p r.1 hgt, mul_zero]
      rw [h0, act_zero_elem hα, map_zero]
  unfold psiM
  rw [map_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hcast : (m + 2 ^ r.1 - 1) + (2 ^ (k + 1) + 1 - 2 ^ r.1) = m + ((2 ^ (k + 1) + 1) - 1) := by
    have h1 : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp r.2)
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := Nat.two_pow_pos r.1
    omega
  change (∑ p : PairIdx k,
      cohomologyCast hcast
        (α.act (2 ^ (k + 1) + 1 - 2 ^ r.1) ⟨d.a p * d.Z p r.1, syzygy_mul_mem d p r⟩
          (m + 2 ^ r.1 - 1)
          (loopClass S σ ι m k hm (prodSqMap U.sqMap m hm k (emBasepoint m)) r))) = 0
  rw [← map_sum (cohomologyCast hcast), act_finset_sum hα]
  have hzero : (∑ p : PairIdx k,
      (⟨d.a p * d.Z p r.1, syzygy_mul_mem d p r⟩ :
        ↥(steenrodDegreePiece (2 ^ (k + 1) + 1 - 2 ^ r.1)))) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact d.hlin r.1
  rw [hzero, act_zero_elem hα, map_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Fiber
