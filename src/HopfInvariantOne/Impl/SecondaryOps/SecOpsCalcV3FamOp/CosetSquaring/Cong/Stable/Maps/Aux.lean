import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

/-!
# Auxiliary Lemmas for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_MAPS`

Constructs the `2(k + 1)`-stage classifying map `k''`, finite-sum maps into Eilenberg–MacLane
spaces, linearity of `SteenrodAction.act` in the Steenrod algebra argument, suspension pullback
of `α.act` on `multiLoopClass`, and the Adem right-multiplication coordinate maps `c_r`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

noncomputable section

abbrev KMulti (k m : ℕ) : Type := ∀ i : Fin (2 * (k + 1)), emSpace (m + degC0'' k i)

lemma multiStageBase_exists (S : SteenrodSquareOperations) (ι : EMFundClasses)
    (k m : ℕ) : Nonempty (MultiStageBase S ι k m) := by
  have hcoord : ∀ i : Fin (2 * (k + 1)), ∃ f : C(emSpace m, emSpace (m + degC0'' k i)),
      cohomologyMap f (m + degC0'' k i) (ι.ι (m + degC0'' k i)) = S.sq (degC0'' k i) m (ι.ι m) :=
    fun i =>
      rep_on_emSpace ι (by have := degC0''_pos k i; omega) (S.sq (degC0'' k i) m (ι.ι m))
  choose f hf using hcoord
  refine ⟨⟨⟨fun x i => f i x, continuous_pi fun i => (f i).continuous⟩, fun i => ?_⟩⟩
  have hcomp :
      (emMultiProdProj k m i).comp ⟨fun x j => f j x, continuous_pi fun j => (f j).continuous⟩ =
        f i := by
    ext x; rfl
  rw [hcomp]
  exact hf i

lemma emSpace_sum_map (hAdd : EMSpaceAddExists) (ι : EMFundClasses)
    {X : Type} [TopologicalSpace X] {q : ℕ} (hq : 1 ≤ q)
    {β : Type*} (s : Finset β) (f : β → C(X, emSpace q)) :
    ∃ g : C(X, emSpace q),
      cohomologyMap g q (ι.ι q) = ∑ a ∈ s, cohomologyMap (f a) q (ι.ι q) := by
  refine Finset.induction_on s ?_ ?_
  · refine ⟨ContinuousMap.const X (emBasepoint q), ?_⟩
    rw [Finset.sum_empty]
    exact cohomologyMap_const_eq_zero (emBasepoint q) q hq (ι.ι q)
  · intro a s' ha ⟨g', hg'⟩
    obtain ⟨g, hg⟩ := emSpace_add_map hAdd ι hq (f a) g'
    refine ⟨g, ?_⟩
    rw [Finset.sum_insert ha, hg, hg']

lemma act_sum_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (d n : ℕ) {β : Type*} (s : Finset β)
    (a : β → ↥(steenrodDegreePiece d)) (x : SingCohomology X n) :
    α.act d (∑ i ∈ s, a i) n x = ∑ i ∈ s, α.act d (a i) n x := by
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, act_zero_elem hα]
  · intro b s' hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, hα.act_add, ih]

lemma kMap_multiProj_cohom {S : SteenrodSquareOperations} {ι : EMFundClasses}
    {k m : ℕ} (k'' : MultiStageBase S ι k m) (i : Fin (2 * (k + 1))) :
    cohomologyMap k''.kMap (m + degC0'' k i)
      (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i) (ι.ι (m + degC0'' k i))) =
      S.sq (degC0'' k i) m (ι.ι m) := by
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  exact k''.hkMap i

lemma multiLoop_pullback_proj {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (ι : EMFundClasses) {k m : ℕ} (hm : 1 ≤ m) (b₀ : KMulti k m) (i : Fin (2 * (k + 1))) :
    (σ.susp (m + degC0'' k i - 1) (by have := degC0''_pos k i; omega)).symm
      (cohomologyCast (by have := degC0''_pos k i; omega : m + degC0'' k i = (m + degC0'' k i - 1) + 1)
        (cohomologyMap (evalLoop (KMulti k m) b₀) (m + degC0'' k i)
          (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i) (ι.ι (m + degC0'' k i))))) =
    multiLoopClass S σ ι k m hm b₀ i := by
  unfold multiLoopClass
  rw [cohomologyMap_comp]; rfl

lemma multiLoop_pullback_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) {k m : ℕ} (hm : 1 ≤ m) (b₀ : KMulti k m)
    (i : Fin (2 * (k + 1))) (d : ℕ) (a : ↥(steenrodDegreePiece d)) :
    (σ.susp (m + degC0'' k i + d - 1) (by have := degC0''_pos k i; omega)).symm
      (cohomologyCast
        (by have := degC0''_pos k i; omega : m + degC0'' k i + d = (m + degC0'' k i + d - 1) + 1)
        (cohomologyMap (evalLoop (KMulti k m) b₀) (m + degC0'' k i + d)
          (α.act d a (m + degC0'' k i)
            (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i) (ι.ι (m + degC0'' k i)))))) =
    cohomologyCast
      (by have := degC0''_pos k i; omega : (m + degC0'' k i - 1) + d = m + degC0'' k i + d - 1)
      (α.act d a (m + degC0'' k i - 1) (multiLoopClass S σ ι k m hm b₀ i)) := by
  have hi : 1 ≤ m + degC0'' k i - 1 := by have := degC0''_pos k i; omega
  rw [← hα.act_natural]
  have hcomp :
      cohomologyMap (evalLoop (KMulti k m) b₀) (m + degC0'' k i)
        (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i) (ι.ι (m + degC0'' k i))) =
      cohomologyMap ((emMultiProdProj k m i).comp (evalLoop (KMulti k m) b₀))
        (m + degC0'' k i) (ι.ι (m + degC0'' k i)) := by
    rw [cohomologyMap_comp]; rfl
  rw [hcomp]
  apply (σ.susp (m + degC0'' k i + d - 1) (by have := degC0''_pos k i; omega)).injective
  rw [LinearEquiv.apply_symm_apply]
  rw [susp_cohomologyCast σ
    (by have := degC0''_pos k i; omega : (m + degC0'' k i - 1) + d = m + degC0'' k i + d - 1)
    (by omega)]
  have hs := susp_act hα hσ.props d a (m + degC0'' k i - 1) hi
    (multiLoopClass S σ ι k m hm b₀ i)
  unfold multiLoopClass at hs
  rw [LinearEquiv.apply_symm_apply] at hs
  have hs' := congrArg
    (cohomologyCast (by have := degC0''_pos k i; omega :
      ((m + degC0'' k i - 1) + d) + 1 = (m + degC0'' k i + d - 1) + 1))
    (congrArg (cohomologyCast (by have := degC0''_pos k i; omega :
      (m + degC0'' k i - 1) + 1 + d = (m + degC0'' k i - 1) + d + 1)) hs.symm)
  rw [cohomologyCast_comp, cohomologyCast_comp, cohomologyCast_comp] at hs'
  have hact_cast :
      cohomologyCast (by have := degC0''_pos k i; omega :
        (m + degC0'' k i - 1) + 1 + d = m + degC0'' k i + d)
        (α.act d a ((m + degC0'' k i - 1) + 1)
          (cohomologyCast (by have := degC0''_pos k i; omega :
            m + degC0'' k i = (m + degC0'' k i - 1) + 1)
            (cohomologyMap ((emMultiProdProj k m i).comp (evalLoop (KMulti k m) b₀))
              (m + degC0'' k i) (ι.ι (m + degC0'' k i))))) =
      α.act d a (m + degC0'' k i)
        (cohomologyMap ((emMultiProdProj k m i).comp (evalLoop (KMulti k m) b₀))
          (m + degC0'' k i) (ι.ι (m + degC0'' k i))) := by
    rw [act_cohomologyCast, cohomologyCast_comp]
    rfl
  rw [← hact_cast, cohomologyCast_comp]
  exact hs'

lemma build_c_map
    (hAdd : EMSpaceAddExists) {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (ι : EMFundClasses) (k : ℕ)
    (M : AdemRightMulMatrix k) (r : Fin (k + 2)) :
    ∃ c : C(KMulti k (3 * 2 ^ (k + 1)), emSpace (4 * 2 ^ (k + 1) + 2 ^ r.1)),
      cohomologyMap c (4 * 2 ^ (k + 1) + 2 ^ r.1) (ι.ι (4 * 2 ^ (k + 1) + 2 ^ r.1)) =
      ∑ i : Fin (2 * (k + 1)),
        if hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1) then
          cohomologyCast
            (by omega :
              (3 * 2 ^ (k + 1) + degC0'' k i) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
                4 * 2 ^ (k + 1) + 2 ^ r.1)
            (α.act (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
              ⟨M.entry r i, (M.hdeg r i).2⟩ (3 * 2 ^ (k + 1) + degC0'' k i)
              (cohomologyMap (emMultiProdProj k (3 * 2 ^ (k + 1)) i)
                (3 * 2 ^ (k + 1) + degC0'' k i) (ι.ι (3 * 2 ^ (k + 1) + degC0'' k i))))
        else 0 := by
  have hq : 1 ≤ 4 * 2 ^ (k + 1) + 2 ^ r.1 := by
    have := Nat.two_pow_pos (k + 1); have := Nat.two_pow_pos r.1; omega
  have hterm : ∀ i : Fin (2 * (k + 1)),
      ∃ g : C(KMulti k (3 * 2 ^ (k + 1)), emSpace (4 * 2 ^ (k + 1) + 2 ^ r.1)),
        cohomologyMap g (4 * 2 ^ (k + 1) + 2 ^ r.1) (ι.ι (4 * 2 ^ (k + 1) + 2 ^ r.1)) =
        if hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1) then
          cohomologyCast
            (by omega :
              (3 * 2 ^ (k + 1) + degC0'' k i) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
                4 * 2 ^ (k + 1) + 2 ^ r.1)
            (α.act (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
              ⟨M.entry r i, (M.hdeg r i).2⟩ (3 * 2 ^ (k + 1) + degC0'' k i)
              (cohomologyMap (emMultiProdProj k (3 * 2 ^ (k + 1)) i)
                (3 * 2 ^ (k + 1) + degC0'' k i) (ι.ι (3 * 2 ^ (k + 1) + degC0'' k i))))
        else 0 := by
    intro i
    by_cases hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1)
    · let target : SingCohomology (emSpace (3 * 2 ^ (k + 1) + degC0'' k i))
          (4 * 2 ^ (k + 1) + 2 ^ r.1) :=
        cohomologyCast
          (by omega :
            (3 * 2 ^ (k + 1) + degC0'' k i) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
              4 * 2 ^ (k + 1) + 2 ^ r.1)
          (α.act (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
            ⟨M.entry r i, (M.hdeg r i).2⟩ (3 * 2 ^ (k + 1) + degC0'' k i)
            (ι.ι (3 * 2 ^ (k + 1) + degC0'' k i)))
      obtain ⟨f, hf⟩ := rep_on_emSpace ι hq target
      refine ⟨f.comp (emMultiProdProj k (3 * 2 ^ (k + 1)) i), ?_⟩
      rw [dif_pos hle, cohomologyMap_comp, LinearMap.comp_apply, hf,
        cohomologyMap_cast, hα.act_natural]
    · refine ⟨ContinuousMap.const _ (emBasepoint (4 * 2 ^ (k + 1) + 2 ^ r.1)), ?_⟩
      rw [dif_neg hle]
      exact cohomologyMap_const_eq_zero _ _ hq _
  choose f hf using hterm
  obtain ⟨c, hc⟩ := emSpace_sum_map hAdd ι hq Finset.univ f
  refine ⟨c, ?_⟩
  rw [hc]
  exact Finset.sum_congr rfl fun i _ => hf i

lemma c_map_pullback_kMap
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (ι : EMFundClasses) (k : ℕ)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (M : AdemRightMulMatrix k) (r : Fin (k + 2))
    (c : C(KMulti k (3 * 2 ^ (k + 1)), emSpace (4 * 2 ^ (k + 1) + 2 ^ r.1)))
    (hc : cohomologyMap c (4 * 2 ^ (k + 1) + 2 ^ r.1) (ι.ι (4 * 2 ^ (k + 1) + 2 ^ r.1)) =
      ∑ i : Fin (2 * (k + 1)),
        if hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1) then
          cohomologyCast
            (by omega :
              (3 * 2 ^ (k + 1) + degC0'' k i) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
                4 * 2 ^ (k + 1) + 2 ^ r.1)
            (α.act (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
              ⟨M.entry r i, (M.hdeg r i).2⟩ (3 * 2 ^ (k + 1) + degC0'' k i)
              (cohomologyMap (emMultiProdProj k (3 * 2 ^ (k + 1)) i)
                (3 * 2 ^ (k + 1) + degC0'' k i) (ι.ι (3 * 2 ^ (k + 1) + degC0'' k i))))
        else 0) :
    cohomologyMap (c.comp k''.kMap) (4 * 2 ^ (k + 1) + 2 ^ r.1) (ι.ι (4 * 2 ^ (k + 1) + 2 ^ r.1)) =
      S.sq (2 ^ r.1) (4 * 2 ^ (k + 1))
        (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
          (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) := by
  let D : ℕ := 2 ^ r.1 + 2 ^ (k + 1)
  have hmem : ∀ i : Fin (2 * (k + 1)),
      M.entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i) ∈ steenrodDegreePiece D := by
    intro i
    by_cases hle : degC0'' k i ≤ D
    · exact mul_sq_mem_of (M.hdeg r i).2 (by omega)
    · rw [(M.hdeg r i).1 (by omega), zero_mul]
      exact Submodule.zero_mem _
  have hterm : ∀ i : Fin (2 * (k + 1)),
      cohomologyMap k''.kMap (4 * 2 ^ (k + 1) + 2 ^ r.1)
        (if hle : degC0'' k i ≤ D then
          cohomologyCast
            (by omega : (3 * 2 ^ (k + 1) + degC0'' k i) + (D - degC0'' k i) =
              4 * 2 ^ (k + 1) + 2 ^ r.1)
            (α.act (D - degC0'' k i) ⟨M.entry r i, (M.hdeg r i).2⟩
              (3 * 2 ^ (k + 1) + degC0'' k i)
              (cohomologyMap (emMultiProdProj k (3 * 2 ^ (k + 1)) i)
                (3 * 2 ^ (k + 1) + degC0'' k i) (ι.ι (3 * 2 ^ (k + 1) + degC0'' k i))))
        else 0) =
      cohomologyCast (by omega : 3 * 2 ^ (k + 1) + D = 4 * 2 ^ (k + 1) + 2 ^ r.1)
        (α.act D ⟨M.entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩
          (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))) := by
    intro i
    by_cases hle : degC0'' k i ≤ D
    · rw [dif_pos hle, cohomologyMap_cast, ← hα.act_natural, kMap_multiProj_cohom]
      exact act_cast_sq_comp hα ⟨M.entry r i, (M.hdeg r i).2⟩ (by omega) _ _ (ι.ι _)
    · rw [dif_neg hle, map_zero]
      have hz : (⟨M.entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ :
          ↥(steenrodDegreePiece D)) = 0 := by
        apply Subtype.ext
        change M.entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0
        rw [(M.hdeg r i).1 (by omega), zero_mul]
      rw [hz, act_zero_elem hα, map_zero]
  rw [cohomologyMap_comp, LinearMap.comp_apply, hc, map_sum]
  have hsum :
      (∑ i : Fin (2 * (k + 1)),
        cohomologyMap k''.kMap (4 * 2 ^ (k + 1) + 2 ^ r.1)
          (if hle : degC0'' k i ≤ D then
            cohomologyCast
              (by omega : (3 * 2 ^ (k + 1) + degC0'' k i) + (D - degC0'' k i) =
                4 * 2 ^ (k + 1) + 2 ^ r.1)
              (α.act (D - degC0'' k i) ⟨M.entry r i, (M.hdeg r i).2⟩
                (3 * 2 ^ (k + 1) + degC0'' k i)
                (cohomologyMap (emMultiProdProj k (3 * 2 ^ (k + 1)) i)
                  (3 * 2 ^ (k + 1) + degC0'' k i) (ι.ι (3 * 2 ^ (k + 1) + degC0'' k i))))
          else 0)) =
      cohomologyCast (by omega : 3 * 2 ^ (k + 1) + D = 4 * 2 ^ (k + 1) + 2 ^ r.1)
        (α.act D
          (∑ i : Fin (2 * (k + 1)),
            (⟨M.entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ :
              ↥(steenrodDegreePiece D)))
          (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))) := by
    rw [act_sum_left hα, map_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum]
  have hsq_mem : Specs.SteenrodAlgebra.sq (2 ^ r.1) * Specs.SteenrodAlgebra.sq (2 ^ (k + 1)) ∈
      steenrodDegreePiece D :=
    steenrodDegreePiece_mul_mem (sq_mem_degreePiece _) (sq_mem_degreePiece _)
  have hsum_eq :
      (∑ i : Fin (2 * (k + 1)),
        (⟨M.entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmem i⟩ :
          ↥(steenrodDegreePiece D))) =
      ⟨Specs.SteenrodAlgebra.sq (2 ^ r.1) * Specs.SteenrodAlgebra.sq (2 ^ (k + 1)), hsq_mem⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact (M.hadem r).symm
  rw [hsum_eq]
  have hrhs := sq_cohomologyCast (S := S) (2 ^ r.1)
    (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
    (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))
  have hrhs2 :
      S.sq (2 ^ r.1) (4 * 2 ^ (k + 1))
        (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
          (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) =
      cohomologyCast (by omega : (3 * 2 ^ (k + 1) + 2 ^ (k + 1)) + 2 ^ r.1 = 4 * 2 ^ (k + 1) + 2 ^ r.1)
        (S.sq (2 ^ r.1) (3 * 2 ^ (k + 1) + 2 ^ (k + 1))
          (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) := by
    have := congrArg (cohomologyCast (by omega : (3 * 2 ^ (k + 1) + 2 ^ (k + 1)) + 2 ^ r.1 =
        4 * 2 ^ (k + 1) + 2 ^ r.1)) hrhs
    rw [cohomologyCast_comp] at this
    simpa [cohomologyCast] using this
  rw [hrhs2, sq_comp_eq hα, cohomologyCast_comp]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux
