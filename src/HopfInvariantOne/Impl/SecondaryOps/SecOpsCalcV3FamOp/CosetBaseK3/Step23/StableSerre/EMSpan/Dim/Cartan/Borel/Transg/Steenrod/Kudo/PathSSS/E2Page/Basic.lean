import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.VanishAndEdges
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneComm
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Diff

/-!
# Simplicial Serre `E_2` Identification for `emPathProj n`

Assembles the main theorem `emPathE2Page : EMPathE2PageStatement` for
`M10M_STEP23_EM16_KUDO_PATH_SSS_E2_PAGE` from:
- `emPathDGA n` (`PathDGA.lean`),
- `emPathDGA_total_cohom_vanish`, `e2EdgeBaseNorm_one/mul`, `e2FiberRestr_one/mul` (`VanishAndEdges.lean`),
- `emPathDGA_e2_comm` (`CupOneComm.lean`),
- `e2FiberRestr_bijective`, `e2TensorNorm_bijective` (`Homology.lean`),
- `emPathE1IdentWitness n hn` (`E1Diff.lean`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Basic

open scoped Classical TensorProduct
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.VanishAndEdges
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneComm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Homology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Diff

/-- Singular-to-normalized simplicial cohomology equivalence on `emSpace (n + 1)`. -/
private noncomputable def emBaseNormEquiv (n p : ℕ) :
    SingCohomology (emSpace (n + 1)) p ≃ₗ[ZMod 2] NormSimpCohomology (emSimpSet (n + 1)) p :=
  (LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet (n + 1)) p)
    (geomRealCohomIso (emSimpSet (n + 1)) p)).trans
    (LinearEquiv.ofBijective (normToSimpCohom (emSimpSet (n + 1)) p)
      (normSimpCohomIso (emSimpSet (n + 1)) p)).symm

private lemma normToSimpCohom_emBaseNormEquiv (n p : ℕ) (x : SingCohomology (emSpace (n + 1)) p) :
    normToSimpCohom (emSimpSet (n + 1)) p (emBaseNormEquiv n p x) =
      geomRealUnitCohom (emSimpSet (n + 1)) p x := by
  let eNorm := LinearEquiv.ofBijective (normToSimpCohom (emSimpSet (n + 1)) p)
    (normSimpCohomIso (emSimpSet (n + 1)) p)
  exact eNorm.apply_symm_apply (geomRealUnitCohom (emSimpSet (n + 1)) p x)

/-- Singular-to-`E_2^{0, q}` equivalence on the fiber `emSpace n`. -/
private noncomputable def emFiberEdgeEquiv (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    SingCohomology (emSpace n) q ≃ₗ[ZMod 2] filtPage (emPathDGA n) 2 0 q :=
  (LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet n) q)
    (geomRealCohomIso (emSimpSet n) q)).trans
    (LinearEquiv.ofBijective (e2FiberRestr n q)
      (e2FiberRestr_bijective n q (emPathE1IdentWitness n hn))).symm

private lemma e2FiberRestr_emFiberEdgeEquiv (n : ℕ) (hn : 1 ≤ n) (q : ℕ)
    (x : SingCohomology (emSpace n) q) :
    e2FiberRestr n q (emFiberEdgeEquiv n hn q x) =
      geomRealUnitCohom (emSimpSet n) q x := by
  let eFib := LinearEquiv.ofBijective (e2FiberRestr n q)
    (e2FiberRestr_bijective n q (emPathE1IdentWitness n hn))
  exact eFib.apply_symm_apply (geomRealUnitCohom (emSimpSet n) q x)

/-- Construct the `E2TensorWitness` for `emPathDGA n` (`1 ≤ n`). -/
noncomputable def emPathE2TensorWitness (n : ℕ) (hn : 1 ≤ n) :
    E2TensorWitness (emPathDGA n) (emSpace (n + 1)) (emSpace n) where
  edgeBase p := (e2EdgeBaseNorm n p).comp (emBaseNormEquiv n p).toLinearMap
  edgeBase_one := e2EdgeBaseNorm_one n (emBaseNormEquiv n 0 (cohomologyOne (emSpace (n + 1))))
    (normToSimpCohom_emBaseNormEquiv n 0 (cohomologyOne (emSpace (n + 1))))
  edgeBase_mul p₁ p₂ b₁ b₂ :=
    e2EdgeBaseNorm_mul n p₁ p₂ b₁ b₂
      (emBaseNormEquiv n p₁ b₁) (emBaseNormEquiv n p₂ b₂)
      (emBaseNormEquiv n (p₁ + p₂) (cupProduct p₁ p₂ b₁ b₂))
      (normToSimpCohom_emBaseNormEquiv n p₁ b₁)
      (normToSimpCohom_emBaseNormEquiv n p₂ b₂)
      (normToSimpCohom_emBaseNormEquiv n (p₁ + p₂) (cupProduct p₁ p₂ b₁ b₂))
  edgeFiber q := (emFiberEdgeEquiv n hn q).toLinearMap
  edgeFiber_one := by
    apply (e2FiberRestr_bijective n 0 (emPathE1IdentWitness n hn)).1
    change e2FiberRestr n 0 (emFiberEdgeEquiv n hn 0 (cohomologyOne (emSpace n))) =
      e2FiberRestr n 0 (e2One (emPathDGA n))
    rw [e2FiberRestr_emFiberEdgeEquiv, e2FiberRestr_one]
  edgeFiber_mul q₁ q₂ f₁ f₂ := by
    apply (e2FiberRestr_bijective n (q₁ + q₂) (emPathE1IdentWitness n hn)).1
    change e2FiberRestr n (q₁ + q₂) (emFiberEdgeEquiv n hn (q₁ + q₂) (cupProduct q₁ q₂ f₁ f₂)) =
      e2FiberRestr n (q₁ + q₂) (e2Mul (emPathDGA n) 0 q₁ 0 q₂
        (emFiberEdgeEquiv n hn q₁ f₁) (emFiberEdgeEquiv n hn q₂ f₂))
    rw [e2FiberRestr_emFiberEdgeEquiv,
      e2FiberRestr_mul n q₁ q₂ f₁ f₂
        (emFiberEdgeEquiv n hn q₁ f₁) (emFiberEdgeEquiv n hn q₂ f₂)
        (e2FiberRestr_emFiberEdgeEquiv n hn q₁ f₁)
        (e2FiberRestr_emFiberEdgeEquiv n hn q₂ f₂)]
  e2_tensor_bijective p q := by
    dsimp only
    let eLeft : SingCohomology (emSpace (n + 1)) p ⊗[ZMod 2] SingCohomology (emSpace n) q ≃ₗ[ZMod 2]
        NormSimpCohomology (emSimpSet (n + 1)) p ⊗[ZMod 2] filtPage (emPathDGA n) 2 0 q :=
      TensorProduct.congr (emBaseNormEquiv n p) (emFiberEdgeEquiv n hn q)
    have hcomp :
        TensorProduct.lift
          (LinearMap.mk₂ (ZMod 2)
            (fun (b : SingCohomology (emSpace (n + 1)) p) (f : SingCohomology (emSpace n) q) =>
              filtPageCast (emPathDGA n) (Nat.add_zero p) (Nat.zero_add q)
                (e2Mul (emPathDGA n) p 0 0 q
                  ((e2EdgeBaseNorm n p).comp (emBaseNormEquiv n p).toLinearMap b)
                  ((emFiberEdgeEquiv n hn q).toLinearMap f)))
            (fun _ _ _ => by simp [map_add])
            (fun _ _ _ => by simp [map_smul])
            (fun _ _ _ => by simp [map_add])
            (fun _ _ _ => by simp [map_smul])) =
        (TensorProduct.lift (e2TensorNormBilin n p q)).comp eLeft.toLinearMap := by
      apply TensorProduct.ext'
      intro b f
      rfl
    rw [hcomp]
    exact (e2TensorNorm_bijective n p q (emPathE1IdentWitness n hn)).comp eLeft.bijective
  e2_comm := emPathDGA_e2_comm n
  total_cohom_vanish := emPathDGA_total_cohom_vanish n

/-- Main theorem for `M10M_STEP23_EM16_KUDO_PATH_SSS_E2_PAGE`. -/
theorem emPathE2Page : EMPathE2PageStatement := by
  intro n hn
  refine ⟨emPathDGA n, emPathE2TensorWitness n hn, fun q x => ?_⟩
  constructor
  · rintro ⟨φ, hfilt, hmk⟩
    let φZ : filtZ (emPathDGA n) 2 0 q :=
      ⟨φ, by rw [(emPathDGA n).filt_zero]; trivial,
        filt_mono (emPathDGA n) (Nat.le_max_left 2 (q + 1)) (0 + q + 1) hfilt⟩
    have hres_cls : simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q φZ) =
        geomRealUnitCohom (emSimpSet n) q x := by
      have h1 := congrArg (e2FiberRestr n q) hmk
      simpa [emPathE2TensorWitness, e2FiberRestr_emFiberEdgeEquiv] using h1
    let φ' : SimpCochain (emPathSimpSet n) q := cochainCastDGA (emPathDGA n) (Nat.zero_add q) φ
    have hres : simpCoboundary (emSimpSet n) q (simpCochainPullback (emPathFiberIncl n) q φ') = 0 :=
      (e2FiberRestrZ n q φZ).2
    refine ⟨φ', hres, hres_cls, ?_⟩
    have hd : (emPathDGA n).d q φ' =
        cochainCastDGA (emPathDGA n) (congrArg (· + 1) (Nat.zero_add q)) ((emPathDGA n).d (0 + q) φ) :=
      d_cochainCastDGA (emPathDGA n) (Nat.zero_add q) φ
    change (emPathDGA n).d q φ' ∈ (emPathDGA n).filt (max 2 (q + 1)) (q + 1)
    rw [hd]
    exact cochainCastDGA_mem_filt (emPathDGA n) _ hfilt
  · rintro ⟨φ', hres, hcls, hd⟩
    let φ : (emPathDGA n).cochain (0 + q) :=
      cochainCastDGA (emPathDGA n) (Nat.zero_add q).symm φ'
    have hfilt : (emPathDGA n).d (0 + q) φ ∈ (emPathDGA n).filt (max 2 (q + 1)) (0 + q + 1) := by
      rw [d_cochainCastDGA]
      exact cochainCastDGA_mem_filt (emPathDGA n) _ hd
    refine ⟨φ, hfilt, ?_⟩
    apply (e2FiberRestr_bijective n q (emPathE1IdentWitness n hn)).1
    change simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q _) =
      e2FiberRestr n q (emFiberEdgeEquiv n hn q x)
    rw [e2FiberRestr_emFiberEdgeEquiv, ← hcls]
    congr 1; apply Subtype.ext
    change simpCochainPullback (emPathFiberIncl n) q
        (cochainCastDGA (emPathDGA n) (Nat.zero_add q)
          (cochainCastDGA (emPathDGA n) (Nat.zero_add q).symm φ')) =
      simpCochainPullback (emPathFiberIncl n) q φ'
    rw [cochainCastDGA_symm_cancel]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Basic
