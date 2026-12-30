import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift

/-!
# Universal-class pullback helpers for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_PULLBACK`

Identifies the pullbacks of the universal secondary-operation classes `φ₁(3·2^{k+1})`,
`φ₁(4·2^{k+1})`, and `φ₂(4·2^{k+1})` along the CW-approximation lift `g` on
`|Sing(Σ^{2^{k+2}} ℂP^∞)|`, together with the Steenrod-action pullback helper `pullback_act_term`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.PhiPullback

open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift

noncomputable section

lemma pullback_univ_coset {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    {m s n : ℕ} (hm : 1 ≤ m) (hn : m + s = n)
    (op : CosetSecondaryOp S α σ d.z d.N d.hN d.J)
    (U : TwoStageUniversalData S α σ ι d n (by omega))
    (hcompat : ∀ {Y : Type} [TopologicalSpace Y]
      (f : C(Y, HomotopyFiber U.kMap (U.kMap (emBasepoint n)))),
      op.val n (cohomologyMap ((homotopyFiberProj _ _).comp f) n (ι.ι n)) -
        cohomologyMap f (n + (d.N - 1)) U.φ ∈
        indeterminacy S α d.z d.N d.hN n)
    {X : Type} [TopologicalSpace X] (u₀ : SingCohomology X m)
    (hu₀ : InDomain S d.J m u₀) (hbot : indeterminacy S α d.z d.N d.hN (X := X) m = ⊥)
    (f : C(GeomReal (singSimpSet (iterSusp s X)),
      HomotopyFiber U.kMap (U.kMap (emBasepoint n))))
    (hf : cohomologyMap ((homotopyFiberProj _ _).comp f) n (ι.ι n) =
      cohomologyMap (geomRealCounit (iterSusp s X)) n
        (cohomologyCast hn (iterSuspEquiv S σ s m hm u₀))) :
    cohomologyMap f (n + (d.N - 1)) U.φ =
      cohomologyMap (geomRealCounit (iterSusp s X)) (n + (d.N - 1))
        (cohomologyCast (by omega : (m + (d.N - 1)) + s = n + (d.N - 1))
          (iterSuspEquiv S σ s (m + (d.N - 1)) (by omega) (op.val m u₀))) := by
  subst hn
  have hbotS : indeterminacy S α d.z d.N d.hN (X := iterSusp s X) (m + s) = ⊥ :=
    indet_iterSusp_eq_bot hα hσ hm hbot s
  have hbotG : indeterminacy S α d.z d.N d.hN (X := GeomReal (singSimpSet (iterSusp s X)))
      (m + s) = ⊥ :=
    indet_counit_eq_bot hα hbotS
  have hc := hcompat f
  rw [hf, hbotG] at hc
  have h1 : cohomologyMap f ((m + s) + (d.N - 1)) U.φ =
      op.val (m + s) (cohomologyMap (geomRealCounit (iterSusp s X)) (m + s)
        (iterSuspEquiv S σ s m hm u₀)) :=
    (sub_eq_zero.mp hc).symm
  have hnat := op.natural (geomRealCounit (iterSusp s X)) (m + s)
    (iterSuspEquiv S σ s m hm u₀) (inDomain_iterSusp hσ hm hu₀ s)
  rw [hbotG] at hnat
  have h2 := sub_eq_zero.mp hnat
  rw [h1, h2, op_iterSusp_eq hα hσ op hm hu₀ hbot s]

lemma pullback_act_term {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X]
    {s d n₁ n₂ m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h1 : m₁ + s = n₁) (h2 : m₁ + d = m₂) (h3 : m₂ + s = n₂) (h4 : n₁ + d = n₂)
    (a : ↥(steenrodDegreePiece d)) (u : SingCohomology X m₁)
    (w : SingCohomology (GeomReal (singSimpSet (iterSusp s X))) n₁)
    (hw : w = cohomologyMap (geomRealCounit (iterSusp s X)) n₁
      (cohomologyCast h1 (iterSuspEquiv S σ s m₁ hm₁ u))) :
    cohomologyCast h4 (α.act d a n₁ w) =
      cohomologyMap (geomRealCounit (iterSusp s X)) n₂
        (cohomologyCast h3
          (iterSuspEquiv S σ s m₂ hm₂ (cohomologyCast h2 (α.act d a m₁ u)))) := by
  rw [hw, hα.act_natural, ← cohomologyMap_cast,
    iterSuspEquiv_cast σ s h2 (by omega), cohomologyCast_comp,
    act_cohomologyCast α d a h1, cohomologyCast_comp,
    ← iterSuspEquiv_act hα hσ s d a m₁ hm₁, cohomologyCast_comp]

lemma pullback_three_phis {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (hσ : SuspensionPropsV3 S σ) {ι : EMFundClasses} {k : ℕ} (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1)
    {d₁ : StdCycle S α k} {d₂ : StdCycle S α (k + 1)}
    (u₁ : UniversalCosetOp S α σ ι k hk d₁) (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {alg : SquaringAlgData S α k hk d₁ d₂}
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (maps : MultiStageFibrationMaps S α σ ι k hk hk1 alg.M d₁ d₂ u₁ u₂ k'') :
    ∃ (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
        HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))),
      cohomologyMap ((homotopyFiberProj k''.kMap _).comp g) (3 * 2 ^ (k + 1))
          (ι.ι (3 * 2 ^ (k + 1))) =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
          (cohomologyCast
            (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
              2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
              (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))) ∧
      cohomologyMap (maps.f₁.comp g) (3 * 2 ^ (k + 1) + (d₁.N - 1))
          (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
          (3 * 2 ^ (k + 1) + (d₁.N - 1))
          (cohomologyCast
            (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
              (2 * 2 ^ k + (d₁.N - 1)) + 2 ^ (k + 2) = 3 * 2 ^ (k + 1) + (d₁.N - 1))
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + (d₁.N - 1))
              (by have := Nat.two_pow_pos k; omega)
              ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))) ∧
      cohomologyMap (maps.f₂.comp g) (4 * 2 ^ (k + 1) + (d₁.N - 1))
          (u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
          (4 * 2 ^ (k + 1) + (d₁.N - 1))
          (cohomologyCast
            (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
              (2 * 2 ^ (k + 1) + (d₁.N - 1)) + 2 ^ (k + 2) = 4 * 2 ^ (k + 1) + (d₁.N - 1))
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ (k + 1) + (d₁.N - 1))
              (by have := Nat.two_pow_pos (k + 1); omega)
              ((u₁.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1)))))) ∧
      cohomologyMap (maps.f₃.comp g) (4 * 2 ^ (k + 1) + (d₂.N - 1))
          (u₂.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
          (4 * 2 ^ (k + 1) + (d₂.N - 1))
          (cohomologyCast
            (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
              (2 * 2 ^ (k + 1) + (d₂.N - 1)) + 2 ^ (k + 2) = 4 * 2 ^ (k + 1) + (d₂.N - 1))
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ (k + 1) + (d₂.N - 1))
              (by have := Nat.two_pow_pos (k + 1); omega)
              ((u₂.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1)))))) := by
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk1_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  obtain ⟨g, hg⟩ := multiStageLiftExists hS hσ.props ι k hCP k''
  let s := 2 ^ (k + 2)
  let Xs := iterSusp s CP.space
  let pX := geomRealCounit Xs
  have hdom1_1 := cp_inDomain_and_indet_bot hα hCP k d₁ 1
  have hdom1_2 := cp_inDomain_and_indet_bot hα hCP k d₁ 2
  have hdom2_1 := cp_inDomain_and_indet_bot hα hCP (k + 1) d₂ 1
  rw [Nat.mul_one] at hdom1_1 hdom2_1
  have hmul2 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
  rw [hmul2] at hdom1_2
  have hbase1 :
      cohomologyMap ((homotopyFiberProj _ _).comp (maps.f₁.comp g)) (3 * 2 ^ (k + 1))
          (ι.ι (3 * 2 ^ (k + 1))) =
        cohomologyMap pX (3 * 2 ^ (k + 1))
          (cohomologyCast (by omega : 2 * 2 ^ k + s = 3 * 2 ^ (k + 1))
            (iterSuspEquiv S σ s (2 * 2 ^ k) (by omega) (cupPowEven CP.y (2 ^ k)))) := by
    have hassoc : (homotopyFiberProj _ _).comp (maps.f₁.comp g) =
        ((homotopyFiberProj _ _).comp maps.f₁).comp g := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, maps.hf₁_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hg]
  have hbase_sq :
      cohomologyMap ((homotopyFiberProj k''.kMap _).comp g) (4 * 2 ^ (k + 1))
          (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
            (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) =
        cohomologyMap pX (4 * 2 ^ (k + 1))
          (cohomologyCast (by omega : 2 * 2 ^ (k + 1) + s = 4 * 2 ^ (k + 1))
            (iterSuspEquiv S σ s (2 * 2 ^ (k + 1)) (by omega) (cupPowEven CP.y (2 ^ (k + 1))))) := by
    have hsq_cast : ∀ {a b : ℕ} (hab : a = b) (d : ℕ) (x : SingCohomology Xs a),
        S.sq d b (cohomologyCast hab x) = cohomologyCast (congrArg (· + d) hab) (S.sq d a x) := by
      intro a b hab d x; subst hab; rfl
    rw [cohomologyMap_cast, ← hS.natural, hg, hS.natural, hsq_cast,
      ← iterSuspEquiv_sq hσ.props s (2 ^ (k + 1)) (2 * 2 ^ k) (by omega),
      ← cohomologyMap_cast, cohomologyCast_comp, cohomologyCast_comp,
      ← sq_two_pow_succ_cupPowEven hCP k,
      iterSuspEquiv_cast σ s (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
        (by omega),
      cohomologyCast_comp]
  have hbase2 :
      cohomologyMap ((homotopyFiberProj _ _).comp (maps.f₂.comp g)) (4 * 2 ^ (k + 1))
          (ι.ι (4 * 2 ^ (k + 1))) =
        cohomologyMap pX (4 * 2 ^ (k + 1))
          (cohomologyCast (by omega : 2 * 2 ^ (k + 1) + s = 4 * 2 ^ (k + 1))
            (iterSuspEquiv S σ s (2 * 2 ^ (k + 1)) (by omega) (cupPowEven CP.y (2 ^ (k + 1))))) := by
    have hassoc : (homotopyFiberProj _ _).comp (maps.f₂.comp g) =
        ((homotopyFiberProj _ _).comp maps.f₂).comp g := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, maps.hf₂_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hbase_sq]
  have hbase3 :
      cohomologyMap ((homotopyFiberProj _ _).comp (maps.f₃.comp g)) (4 * 2 ^ (k + 1))
          (ι.ι (4 * 2 ^ (k + 1))) =
        cohomologyMap pX (4 * 2 ^ (k + 1))
          (cohomologyCast (by omega : 2 * 2 ^ (k + 1) + s = 4 * 2 ^ (k + 1))
            (iterSuspEquiv S σ s (2 * 2 ^ (k + 1)) (by omega) (cupPowEven CP.y (2 ^ (k + 1))))) := by
    have hassoc : (homotopyFiberProj _ _).comp (maps.f₃.comp g) =
        ((homotopyFiberProj _ _).comp maps.f₃).comp g := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, maps.hf₃_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hbase_sq]
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · exact pullback_univ_coset (m := 2 * 2 ^ k) (s := s) (n := 3 * 2 ^ (k + 1))
      hα hσ.props (by omega) (by omega) u₁.op (u₁.univ (3 * 2 ^ (k + 1)) (by omega))
      (fun f => u₁.compat (3 * 2 ^ (k + 1)) (by omega) f) (cupPowEven CP.y (2 ^ k))
      hdom1_1.1 hdom1_1.2 (maps.f₁.comp g) hbase1
  · exact pullback_univ_coset (m := 2 * 2 ^ (k + 1)) (s := s) (n := 4 * 2 ^ (k + 1))
      hα hσ.props (by omega) (by omega) u₁.op (u₁.univ (4 * 2 ^ (k + 1)) (by omega))
      (fun f => u₁.compat (4 * 2 ^ (k + 1)) (by omega) f) (cupPowEven CP.y (2 ^ (k + 1)))
      hdom1_2.1 hdom1_2.2 (maps.f₂.comp g) hbase2
  · exact pullback_univ_coset (m := 2 * 2 ^ (k + 1)) (s := s) (n := 4 * 2 ^ (k + 1))
      hα hσ.props (by omega) (by omega) u₂.op (u₂.univ (4 * 2 ^ (k + 1)) (by omega))
      (fun f => u₂.compat (4 * 2 ^ (k + 1)) (by omega) f) (cupPowEven CP.y (2 ^ (k + 1)))
      hdom2_1.1 hdom2_1.2 (maps.f₃.comp g) hbase3

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.PhiPullback
