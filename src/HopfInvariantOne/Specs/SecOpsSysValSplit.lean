import HopfInvariantOne.Specs.SecOpsCalcV3Std
import HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-!
# Split contracts for `M10M_SYS_VAL` (Adams §§3.6–4.5)

Packages a universal two-stage Postnikov coset-additive secondary operation system
`UniversalCosetSystem` defined on *all* minimal cycles `(z, N, hN, J, hcut, hz, hrel)`
over a single shared coordinate family `sqMap m hm r : C(emSpace m, emSpace (m + 2^r))`
realizing `Sq^{2^r}`, and decomposes `M10M_SYS_VAL` (`SecOpsValuesStatement`) into three
independent flat `PROOF` obligations:

1. `UniversalCosetSystemExists` (`M10M_SYS_VAL_UNIV`): Adams §§3.3–3.6 existence of
   fundamental classes `ι` and a `UniversalCosetSystem S α σ ι`.
2. `UniversalCosetSysLin` (`M10M_SYS_VAL_SYSLIN`): Adams Theorem 3.7.1 linearity modulo
   `linIndet` for any `UniversalCosetSystem`.
3. `UniversalCosetVanishK2` (`M10M_SYS_VAL_K2VANISH`): Adams Theorem 4.5.1 vanishing of
   universal `Φ_{0,2}` on `y^{2^{k'}}` in `ℂP^∞` for all `k' ≥ 3`.
-/

namespace HopfInvariantOne.Specs.SecOpsSysValSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Product classifying map `K(ℤ₂, m) → ∏_{r ≤ J} K(ℤ₂, m + 2^r)` built coordinatewise from a
shared family `sqMap m hm r : C(emSpace m, emSpace (m + 2^r))`. -/
def prodSqMap
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (m : ℕ) (hm : 1 ≤ m) (J : ℕ) :
    C(emSpace m, ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) where
  toFun x r := sqMap m hm r.1 x
  continuous_toFun := continuous_pi fun r => (sqMap m hm r.1).continuous

/-- Two-stage Postnikov universal example for an arbitrary minimal cycle `(z, N, hN, J)` in
degree `m ≥ 1` over the shared product classifying map `prodSqMap sqMap m hm J`. -/
structure GenTwoStageUniversalData (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
    (m : ℕ) (hm : 1 ≤ m) : Type where
  φ : SingCohomology
        (HomotopyFiber (prodSqMap sqMap m hm J) (prodSqMap sqMap m hm J (emBasepoint m)))
        (m + (N - 1))
  hφ_fiber :
    cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m hm J) (emBasepoint m))
        (m + (N - 1)) φ =
      ∑ r : Fin (J + 1),
        if hr : 2 ^ r.1 ≤ N then
          coefActLow S α z N hN m r.1 hr
            (loopClass S σ ι m J hm (prodSqMap sqMap m hm J (emBasepoint m)) r)
        else 0

/-- A coset-additive stable secondary operation associated with an arbitrary minimal cycle
`(z, N, hN, J)` equipped with Adams universal two-stage Postnikov examples over `sqMap`. -/
structure GenUniversalCosetOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ) : Type 1 where
  op : CosetSecondaryOp S α σ z N hN J
  univ : ∀ (m : ℕ) (hm : 1 ≤ m),
      GenTwoStageUniversalData S α σ ι sqMap z N hN J m hm
  compat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
                  (prodSqMap sqMap m hm J (emBasepoint m)))),
      op.val m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) -
        cohomologyMap g (m + (N - 1)) (univ m hm).φ ∈
        indeterminacy S α z N hN m

/-- A complete system of universal two-stage Postnikov coset-additive secondary operations
for all minimal cycles over a single shared coordinate classifying family `sqMap`. -/
structure UniversalCosetSystem (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses) : Type 1 where
  sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))
  hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m)
  genOp : ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
      (_hcut : ∀ r : ℕ, J < r → z r = 0) (_hz : IsMinimalCycle z)
      (_hrel : RelHolds S α z N hN),
      GenUniversalCosetOp S α σ ι sqMap z N hN J

/-- Restrict a `UniversalCosetSystem` to a `UniversalCosetOp` on any standard cycle
`d : StdCycle S α k` (`k ≥ 3`). -/
def UniversalCosetSystem.toUniversalCosetOp
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (U : UniversalCosetSystem S α σ ι) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k) :
    UniversalCosetOp S α σ ι k hk d where
  op := (U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).op
  univ m hm :=
    { kMap := prodSqMap U.sqMap m hm d.J
      hkMap := fun r => by
        have hcomp : (emProdProj m d.J r).comp (prodSqMap U.sqMap m hm d.J) = U.sqMap m hm r.1 :=
          ContinuousMap.ext fun _ => rfl
        rw [hcomp]
        exact U.hsqMap m hm r.1
      φ := ((U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).univ m hm).φ
      hφ_fiber := by
        have hf := ((U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).univ m hm).hφ_fiber
        refine hf.trans ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        have hle : 2 ^ r.1 ≤ d.N := by
          have hr : r.1 ≤ k := by
            have := Nat.lt_succ_iff.mp r.2
            have hJk := d.hJk
            omega
          have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hr
          have hNk := d.hNk
          omega
        exact dif_pos hle }
  compat m hm := (U.genOp d.z d.N d.hN d.J d.hcut d.hz d.hrel).compat m hm

/-- Single term `a_p · Φ_p(u)` of a syzygy linear combination for a `UniversalCosetSystem`. -/
noncomputable def cosetLinTerm (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses) (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) (p : PairIdx k) :
    SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1)) :=
  cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
    ((α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1)))
      ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val m u))

/-- Linear combination `∑_p a_p · Φ_p(u)` of Adams Theorem 3.7.1 for a `UniversalCosetSystem`. -/
noncomputable def cosetLinSum (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses) (U : UniversalCosetSystem S α σ ι)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1)) :=
  ∑ p : PairIdx k, cosetLinTerm S α σ ι U d hrel m u p

/-- Child 1 (`M10M_SYS_VAL_UNIV`): existence of fundamental classes `ι` and a
`UniversalCosetSystem S α σ ι` over a shared coordinate classifying family `sqMap`. -/
def UniversalCosetSystemExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∃ ι : EMFundClasses, Nonempty (UniversalCosetSystem S α σ ι)

/-- Child 2 (`M10M_SYS_VAL_SYSLIN`): Adams Theorem 3.7.1 linearity for any
`UniversalCosetSystem`. -/
noncomputable def UniversalCosetSysLin : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (U : UniversalCosetSystem S α σ ι)
      (k : ℕ), 3 ≤ k → ∀ (d : SyzygyData S α k) (hrel : RelOf S α d),
      ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1))),
        ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (_hm : 1 ≤ m)
          (u : SingCohomology X m),
          (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
          cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
              (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
            cosetLinSum S α σ ι U d hrel m u ∈ linIndet S α d m

/-- Child 3 (`M10M_SYS_VAL_K2VANISH`): Adams Theorem 4.5.1 vanishing of universal `Φ_{0,2}`
on `y^{2^{k'}}` in `ℂP^∞` for all `k' ≥ 3`. -/
def UniversalCosetVanishK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (U : UniversalCosetSystem S α σ ι)
      (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z 5)
      (hcut : ∀ r : ℕ, 2 < r → z r = 0) (hz : IsMinimalCycle z)
      (hrel : RelHolds S α z 5 hN) (_hstd : z 2 = SteenrodAlgebra.sq 1)
      (k' : ℕ) (_hk' : 3 ≤ k')
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (U.genOp z 5 hN 2 hcut hz hrel).op.val (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) = 0

end HopfInvariantOne.Specs.SecOpsSysValSplit
