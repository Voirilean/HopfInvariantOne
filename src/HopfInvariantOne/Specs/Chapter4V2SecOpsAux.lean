import HopfInvariantOne.Specs.Chapter4V2Split
import HopfInvariantOne.Specs.SteenrodMilnorFacts

/-!
# Auxiliary contracts for card `M10L_SECOPS` (left-action `SecondaryOpsV2`)

Adams (1960), *On the non-existence of elements of Hopf invariant one*,
Annals of Math. **72**, §§3.6–4.6 (paper pp. 68–100).

Factorization of `HopfInvariantOne.Specs.Chapter4V2Split.SecOpsLinearityAndEvalStatement`:

* `AlgSyzygyStatement` — the algebraic syzygy of internal degree `2^{k+1} + 1`
  (Adams §4.2, Lemma 2.2.2, Theorem 2.5.1, Theorem 4.6.1);
* `RelOfStatement` — the relation `∑_r (z r) Sq^{2^r} = 0` carried by a minimal cycle
  (Adams §3.6);
* `CPActionStatement` — the Steenrod action on `H^*(ℂP^∞; ℤ₂)` (Adams §4.5, Lemma 4.3.3);
* `SecOpsCalcStatement` — the secondary operations `Φ_{i,j}` together with the linearity
  relation of Theorem 3.7.1 and the values of Theorem 4.5.1 in `ℂP^∞`;
* `NonVanishingStatement` — the evaluation of the relation of Theorem 4.6.1 in `ℂP^∞`.
-/

namespace HopfInvariantOne.Specs.Chapter4V2SecOpsAux

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- The distinguished pair `(0, k) : PairIdx k` for `k ≥ 3`. -/
def pair0k {k : ℕ} (hk : 3 ≤ k) : PairIdx k :=
  ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by
    refine ⟨by simp, ?_⟩
    simp only
    omega⟩

/-- The algebraic data of Adams's Chapter 4 relation of internal degree `2^{k+1}+1`:
cycles `Z_p` (`p = (i,j)`) of internal degrees `pairDeg p = 2^i + 2^j`, supported in
`r ≤ j`, minimal cycles satisfying `FreeHomogDeg`, together with coefficients
`a_p ∈ A_{2^{k+1}+1 - pairDeg p}` whose linear combination vanishes
(`∑_p a_p Z_p = 0`).  The relation `RelHolds` carried by each `Z_p` is the subject of the
separate predicate `RelOf`. -/
structure SyzygyData (S : SteenrodSquareOperations) (α : SteenrodAction S) (k : ℕ) where
  Z : PairIdx k → (ℕ →₀ SteenrodAlgebra)
  hN : ∀ p : PairIdx k, FreeHomogDeg (Z p) (pairDeg p)
  hcut : ∀ p : PairIdx k, ∀ r, p.1.2.val < r → Z p r = 0
  hz : ∀ p : PairIdx k, IsMinimalCycle (Z p)
  a : PairIdx k → SteenrodAlgebra
  ha : ∀ p : PairIdx k, a p ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - pairDeg p)
  hlin : ∀ r : ℕ, ∑ p : PairIdx k, a p * Z p r = 0
  hN1 : ∀ p : PairIdx k, 1 ≤ pairDeg p
  hQ : ∀ p : PairIdx k, pairDeg p ≤ 2 ^ (k + 1) + 1

/-- The relation `∑_r (Z_p r) Sq^{2^r} = 0` holds as identity of cohomology operations
for every pair `p : PairIdx k` of a syzygy (Adams 1960, §3.6). -/
def RelOf (S : SteenrodSquareOperations) (α : SteenrodAction S) {k : ℕ}
    (d : SyzygyData S α k) : Prop :=
  ∀ p : PairIdx k, RelHolds S α (d.Z p) (pairDeg p) (d.hN p)

/-- The standard normalization of the cycles: `Z_{i,j}` has top coefficient `Sq^{2^i}`
on `c_j` (Adams 1960, §4.2, p. 88). -/
def StandardCycles {S : SteenrodSquareOperations} {α : SteenrodAction S} {k : ℕ}
    (d : SyzygyData S α k) : Prop :=
  ∀ p : PairIdx k, d.Z p p.1.2.val = SteenrodAlgebra.sq (2 ^ p.1.1.val)

/-- The Milnor normalization of Adams (1960), §4.6, p. 99 and Lemma 4.3.4:
`⟨ξ₁(2^k), a_{0,k,k}⟩ = 1`, where `ξ₁(2^k) = ξ₁^{2^k} ∈ A*_{2^k}` and
`a_{0,k,k} ∈ A_{2^k}`. -/
noncomputable def MilnorNormalized
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {k : ℕ} (hk : 3 ≤ k)
    (d : SyzygyData S α k) : Prop :=
  P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) 1) (d.a (pair0k hk)) = 1

/-- The linear combination `∑_p a_p Φ_p(u)` of Adams's Theorem 4.6.1, expressed through
the secondary operations of `sys` on the cycles `d.Z p`. -/
noncomputable def linSum (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {σ : SuspensionStructure S} (sys : SecondarySystem S α σ)
    {k : ℕ} (d : SyzygyData S α k) (hrel : RelOf S α d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1)) :=
  ∑ p : PairIdx k,
    linTerm S α (σ := σ) d.Z (fun p => pairDeg p) d.hN (fun p => p.1.2.val)
      (fun p => sys.op (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p)
        (d.hz p) (hrel p))
      (2 ^ (k + 1) + 1) d.hN1 d.hQ d.a d.ha m u p

/-- The total indeterminacy of the linear combination `linSum`. -/
noncomputable def linIndet (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {k : ℕ} (d : SyzygyData S α k) {X : Type} [TopologicalSpace X] (m : ℕ) :
    Submodule (ZMod 2) (SingCohomology X (m + ((2 ^ (k + 1) + 1) - 1))) :=
  totalIndeterminacy S α d.Z (fun p => pairDeg p) d.hN (2 ^ (k + 1) + 1)
    d.hN1 d.hQ d.a d.ha (X := X) m

/-- Adams (1960), §4.3/§4.5: for `a ∈ A_{2^k}` (`k ≥ 3`), the action of `a` on
`y^{2^k + 2^{k-1}} ∈ H^{2^{k+1}+2^k}(ℂP^∞; ℤ₂)` is computed by the Milnor functional
`ξ₁^{2^k}` (the coefficient of `Sq^{2^k}` in `a`). -/
noncomputable def MilnorActionCP
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (_hα : SteenrodActionProps S α) : Prop :=
  ∀ (k : ℕ) (_hk : 3 ≤ k),
    ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (2 ^ k)),
        α.act (2 ^ k) ⟨a, ha⟩ (2 * (2 ^ k + 2 ^ (k - 1)))
            (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) =
          cohomologyCast
            (by
              have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
                rw [← Nat.pow_succ]; congr 1; omega
              have h2 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [← Nat.pow_succ]
              calc 2 * 2 ^ (k + 1)
                  = 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by rw [← h2]; ring
                _ = 2 ^ k * 2 + 2 ^ (k - 1) * 2 + 2 ^ k := by rw [h1, h2]
                _ = 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k := by ring
              : 2 * 2 ^ (k + 1) = 2 * (2 ^ k + 2 ^ (k - 1)) + 2 ^ k)
            (P (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) 1) a •
              cupPowEven CP.y (2 ^ (k + 1)))

/-- Adams (1960) Theorem 3.7.1 (linearity of a linear combination of secondary operations
whose cycles satisfy `∑_p a_p Z_p = 0`): the combination `linSum` of the operations of `sys`
is congruent to a primary operation `c ∈ A_{2^{k+1}}` modulo the total indeterminacy. -/
noncomputable def SysLin (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {σ : SuspensionStructure S} (sys : SecondarySystem S α σ) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (d : SyzygyData S α k) (hrel : RelOf S α d),
    ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1))),
      ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (_hm : 1 ≤ m)
        (u : SingCohomology X m),
        (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
        cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
          linSum S α (σ := σ) sys d hrel m u ∈ linIndet S α d m

/-- Adams (1960) Theorem 4.5.1: the values of the secondary operations `Φ_{i,j}` of `sys`
on `y^{2^k} ∈ H^{2·2^k}(ℂP^∞; ℤ₂)`.  Only the operation `Φ_{0,k}` (the pair `(0,k)`) is
non-zero: it takes the value `y^{2^k + 2^{k-1}}`; for every other pair the value vanishes
(by degree reasons, or because the coefficient `t/2^j` of Theorem 4.5.1 is even). -/
noncomputable def CPValue
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {σ : SuspensionStructure S} (sys : SecondarySystem S α σ) : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (d : SyzygyData S α k), StandardCycles d →
    MilnorNormalized P hk d → ∀ (hrel : RelOf S α d)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ p : PairIdx k,
        (sys.op (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p)
            (hrel p)).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
          if h : p.1.1.val = 0 ∧ p.1.2.val = k then
            cohomologyCast
              (by
                have hd : pairDeg p = 2 ^ p.1.1.val + 2 ^ p.1.2.val := rfl
                have h1 : 2 ^ p.1.1.val = 1 := by rw [h.1]; rfl
                have h2 : 2 ^ p.1.2.val = 2 ^ k := by rw [h.2]
                have hdd : pairDeg p - 1 = 2 ^ k := by
                  rw [hd, h1, h2]
                  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
                  omega
                have hk1 : 1 ≤ k := by omega
                have h3 : 2 * 2 ^ (k - 1) = 2 ^ k := by
                  rw [mul_comm, ← Nat.pow_succ]
                  congr 1
                  omega
                rw [hdd]
                rw [show 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + 2 * 2 ^ (k - 1) by ring, h3]
                : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (pairDeg p - 1))
              (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))
          else 0

/-- The algebraic half of Adams §4.6 (Lemma 2.2.2, Theorem 2.5.1, Lemma 4.3.4):
for `k ≥ 3` there is a syzygy `∑_p a_p Z_p = 0` of internal degree `2^{k+1}+1` formed by
standard minimal cycles `Z_p` of internal degree `pairDeg p`, with `⟨ξ₁^{2^k}, a_{0,k}⟩ = 1`. -/
def AlgSyzygyStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
    MilnorPairingProps P →
      ∀ (k : ℕ) (hk : 3 ≤ k),
        ∃ d : SyzygyData S α k, StandardCycles d ∧ MilnorNormalized P hk d

/-- Adams (1960) §3.6: the relation `∑_r (z r) Sq^{2^r} = 0` of a minimal cycle holds as an
identity of cohomology operations. -/
def RelOfStatement : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∀ (α : SteenrodAction S), SteenrodActionProps S α →
      ∀ {k : ℕ} (d : SyzygyData S α k), RelOf S α d

/-- The Steenrod action on `H^*(ℂP^∞; ℤ₂)` (Adams 1960, §4.5, p. 97):
(1) the Milnor functional computation of `a · y^{2^k + 2^{k-1}}` for `a ∈ A_{2^k}`;
(2) every class `b ∈ A_e` with `e < 2^{k+1}` annihilates `y^{2^k}` (used to show that the
    total indeterminacy vanishes on `ℂP^∞` in degree `2·2^k`). -/
def CPActionStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
    MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (hα : SteenrodActionProps S α),
      MilnorActionCP P S hS α hα ∧
        (∀ (k : ℕ), 1 ≤ k → ∀ (e : ℕ), 1 ≤ e → e < 2 ^ (k + 1) →
          ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
            ∀ (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece e),
              α.act e ⟨b, hb⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0)

/-- Adams (1960) §4.2–§4.5: there is a system `sys` of secondary operations such that
(1) every linear combination of the operations of `sys` along a syzygy `∑_p a_p Z_p = 0`
    is congruent to a primary operation `c ·` modulo the total indeterminacy
    (Theorem 3.7.1);
(2) the operations of `sys` take on `y^{2^k} ∈ H^{2·2^k}(ℂP^∞; ℤ₂)` the values prescribed by
    Theorem 4.5.1 (`Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}`, all other `Φ_{i,j}` vanish). -/
def SecOpsCalcStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
    MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (_hα : SteenrodActionProps S α)
      (σ : SuspensionStructure S) (_hσ : SuspensionProps S σ),
      ∃ sys : SecondarySystem S α σ, SysLin S α sys ∧ CPValue P S α sys

/-- Adams (1960) §4.6, Theorem 4.6.1 and Theorem 4.5.1: for every syzygy of standard cycles
normalized by the Milnor pairing, the linear combination `linSum` of secondary operations is
non-zero modulo the total indeterminacy on every model of `ℂP^∞`, evaluated on the class
`y^{2^k} ∈ H^{2·2^k}(ℂP^∞; ℤ₂)`. -/
def NonVanishingStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
    MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (hα : SteenrodActionProps S α)
      {σ : SuspensionStructure S} (sys : SecondarySystem S α σ),
      MilnorActionCP P S hS α hα → CPValue P S α sys →
        ∀ (k : ℕ) (hk : 3 ≤ k) (d : SyzygyData S α k),
          StandardCycles d → MilnorNormalized P hk d → ∀ (hrel : RelOf S α d)
            (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
              linSum S α (σ := σ) sys d hrel (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) ∉
                linIndet S α d (X := CP.space) (2 * 2 ^ k)

end HopfInvariantOne.Specs.Chapter4V2SecOpsAux
