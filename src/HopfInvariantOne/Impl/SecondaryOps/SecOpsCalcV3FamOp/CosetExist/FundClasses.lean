import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic

/-!
# Fundamental classes and Postnikov classifying maps on `emSpace`

Uses the mainline theorems `geomRealCohomIso` (`M10M_SQFAM_SQ_UNIQUE_EM_SIMP_COHO`) and
`emSimpCohoAndNorm` (`M10M_SQFAM_SQ_UNIQUE_EM_COHO_REP`) to construct:
1. `emFundClasses : EMFundClasses` (the unique singular fundamental classes `ι_n ∈ H^n(emSpace n; ℤ₂)`),
2. CW-approximation representability for every `u ∈ H^n(X; ℤ₂)` (`n ≥ 1`),
3. Direct classifying maps `emSpace m → emSpace q` for every `x ∈ H^q(emSpace m; ℤ₂)` (`q ≥ 1`),
4. The two-stage Postnikov k-invariant map `kMap : emSpace m → ∏_{r ≤ J} emSpace (m + 2^r)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.FundClasses

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic

/-- The unique family of singular fundamental classes `ι_n ∈ H^n(emSpace n; ℤ₂)` mapping to
`emFundSimpClass n` under `geomRealUnitCohom`. -/
noncomputable def emFundClasses : EMFundClasses where
  ι n := (geomRealCohomIso (emSimpSet n) n).2 (emFundSimpClass n) |>.choose
  hι n := (geomRealCohomIso (emSimpSet n) n).2 (emFundSimpClass n) |>.choose_spec

/-- Composition of morphisms of simplicial sets. -/
def simpMapComp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T) : SimpMap S U where
  toFun n x := ψ.toFun n (φ.toFun n x)
  naturality α x := by dsimp only; rw [φ.naturality, ψ.naturality]

theorem simpCohomologyMap_comp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T) (n : ℕ)
    (x : SimpCohomology U n) :
    simpCohomologyMap (simpMapComp ψ φ) n x =
      simpCohomologyMap φ n (simpCohomologyMap ψ n x) := by
  cases n with
  | zero => apply Subtype.ext; ext s; rfl
  | succ n => refine Submodule.Quotient.induction_on _ x fun c => rfl

/-- CW-approximation representability: every `u ∈ H^n(X; ℤ₂)` (`n ≥ 1`) pulls back along
`geomRealCounit X : |Sing(X)| → X` to `(geomRealMap φ)^* (ι_n)`. -/
theorem rep_on_cwApprox (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X]
    (u : SingCohomology X n) :
    ∃ φ : SimpMap (singSimpSet X) (emSimpSet n),
      cohomologyMap (geomRealCounit X) n u =
        cohomologyMap (geomRealMap φ) n (emFundClasses.ι n) := by
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 n hn u
  refine ⟨φ, ?_⟩
  apply (geomRealCohomIso (singSimpSet X) n).1
  rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, emFundClasses.hι, hφ]

/-- Every cohomology class `x ∈ H^q(|S|; ℤ₂)` (`q ≥ 1`) on the geometric realization of a
simplicial set `S` is represented by a direct simplicial map `ψ : S → emSimpSet q`. -/
theorem rep_on_geomReal (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (x : SingCohomology (GeomReal S) q) :
    ∃ ψ : SimpMap S (emSimpSet q),
      cohomologyMap (geomRealMap ψ) q (emFundClasses.ι q) = x := by
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 q hq x
  refine ⟨simpMapComp φ (geomRealUnit S), ?_⟩
  apply (geomRealCohomIso S q).1
  rw [geomRealUnitCohom_natural, emFundClasses.hι, simpCohomologyMap_comp, hφ]
  rfl

/-- Classifying map `kMap : emSpace m → ∏_{r ≤ J} emSpace (m + 2^r)` realizing
`(Sq^{2^0}, ..., Sq^{2^J})` on `emFundClasses.ι m`. -/
theorem exists_kMap (S : SteenrodSquareOperations) (m J : ℕ) (hm : 1 ≤ m) :
    ∃ kMap : C(emSpace m, ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)),
      ∀ r : Fin (J + 1),
        cohomologyMap ((emProdProj m J r).comp kMap) (m + 2 ^ r.1)
          (emFundClasses.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (emFundClasses.ι m) := by
  have hcoord : ∀ r : Fin (J + 1),
      ∃ f : C(emSpace m, emSpace (m + 2 ^ r.1)),
        cohomologyMap f (m + 2 ^ r.1) (emFundClasses.ι (m + 2 ^ r.1)) =
          S.sq (2 ^ r.1) m (emFundClasses.ι m) := by
    intro r
    obtain ⟨ψ, hψ⟩ := rep_on_geomReal (emSimpSet m) (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
      (S.sq (2 ^ r.1) m (emFundClasses.ι m))
    exact ⟨geomRealMap ψ, hψ⟩
  choose f hf using hcoord
  refine ⟨{ toFun := fun x r => f r x, continuous_toFun := continuous_pi fun r => (f r).continuous }, ?_⟩
  intro r
  have hcomp : (emProdProj m J r).comp
      { toFun := fun x j => f j x, continuous_toFun := continuous_pi fun j => (f j).continuous } = f r := by
    ext x; rfl
  rw [hcomp]
  exact hf r

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.FundClasses
