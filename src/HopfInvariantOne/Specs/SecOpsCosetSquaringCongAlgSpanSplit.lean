import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.Chapter2ExtCorrected

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN`

Decomposes `SquaringAlgDecompSpan` (`k ≥ 3`) into three flat, independent purely algebraic
proof obligations:
1. `BarToC0SectionExists`: constructs the degree-preserving linear section `s₁` from
   `B₁(A) ⊗ M(k + 1)` to `C_0''` up to internal degree `2^{k+2} + 1`.
2. `KerC0FunctionalVanishing`: uses `s₁`, Milnor duality, and `Theorem262StatementCorrected (k + 1)`
   to show that linear functionals on `KerC0'' k N` vanishing on decomposable cycles (and on
   `iotaK d₁.z` at `N = 2^k + 1`, or `rhoK M d₁.z` at `N = 3·2^k + 1`) vanish identically.
3. `SquaringAlgSpanFromVanishing`: deduces `Nonempty (SquaringAlgDataRaw S α k hk M d₁ d₂)`
   from `KerFunctionalVanishingData` by strong induction on `N ≤ 2^{k+2} + 1`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit

/-- Auxiliary degree predicate `hN_range` for `SquaringAlgDataRaw`. -/
def InHNRang (k N : ℕ) : Prop :=
  (Even N ∧ 2 ≤ N ∧ N ≤ 2 ^ (k + 2)) ∨
  N = 2 ^ (k + 1) + 1 ∨
  (∃ r : ℕ, 2 ≤ r ∧ r < k ∧ (N = 2 ^ r + 1 ∨ N = 2 ^ (k + 1) + 2 ^ r + 1))

/-- The `ZMod 2`-submodule of homogeneous cycles in `C_0''` of internal degree `N`. -/
def kerC0Submodule (k N : ℕ) :
    Submodule (ZMod 2) (Fin (2 * (k + 1)) → SteenrodAlgebra) where
  carrier := { w |
    (∀ i : Fin (2 * (k + 1)),
      (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i)) ∧
    ∑ i : Fin (2 * (k + 1)), w i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0 }
  add_mem' := by
    intro u v hu hv
    refine ⟨fun i => ⟨fun hlt => by simp [Pi.add_apply, (hu.1 i).1 hlt, (hv.1 i).1 hlt],
      Submodule.add_mem _ (hu.1 i).2 (hv.1 i).2⟩, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu.2, hv.2, add_zero]
  zero_mem' := by
    refine ⟨fun i => ⟨fun _ => rfl, Submodule.zero_mem _⟩, by simp⟩
  smul_mem' := by
    intro c u hu
    refine ⟨fun i => ⟨fun hlt => by simp [Pi.smul_apply, (hu.1 i).1 hlt],
      Submodule.smul_mem _ c (hu.1 i).2⟩, ?_⟩
    simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, hu.2, smul_zero]

/-- The `ZMod 2`-subspace of `kerC0Submodule k N` spanned by `Ā`-multiples `b * w'` of
strictly lower-degree cycles `w' ∈ kerC0Submodule k N'` (`N' < N`, `b ∈ A_{N - N'}`). -/
def decomposableKerSubmodule (k N : ℕ) :
    Submodule (ZMod 2) (kerC0Submodule k N) :=
  Submodule.span (ZMod 2)
    { w : kerC0Submodule k N |
      ∃ (N' : ℕ), N' < N ∧
        ∃ (b : SteenrodAlgebra), b ∈ steenrodDegreePiece (N - N') ∧
        ∃ (w' : kerC0Submodule k N'),
          ∀ i : Fin (2 * (k + 1)), w.1 i = b * w'.1 i }

/-- Degree-preserving `ZMod 2`-linear section `s₁` from `B₁(A) ⊗ M(k + 1)` to `C_0''`
up to internal degree `2^{k+2} + 1`. -/
structure BarToC0Section (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) : Type where
  s1 : ∀ (q : Fin 3) (d : ℕ), 1 ≤ d → d + mStarDeg (k + 1) q ≤ 2 ^ (k + 2) + 1 →
    (steenrodDegreePiece d) →ₗ[ZMod 2] (Fin (2 * (k + 1)) → SteenrodAlgebra)
  hs1_deg : ∀ (q : Fin 3) (d : ℕ) (hd : 1 ≤ d) (hle : d + mStarDeg (k + 1) q ≤ 2 ^ (k + 2) + 1)
      (x : steenrodDegreePiece d) (i : Fin (2 * (k + 1))),
    (d + mStarDeg (k + 1) q < degC0'' k i → s1 q d hd hle x i = 0) ∧
    s1 q d hd hle x i ∈ steenrodDegreePiece (d + mStarDeg (k + 1) q - degC0'' k i)
  hs1_diff0 : ∀ (d : ℕ) (hd : 1 ≤ d) (hle : d + mStarDeg (k + 1) 0 ≤ 2 ^ (k + 2) + 1)
      (x : steenrodDegreePiece d),
    ∑ i : Fin (2 * (k + 1)), s1 0 d hd hle x i * Specs.SteenrodAlgebra.sq (degC0'' k i) =
      x.1 -
        (if d = 2 ^ (k + 1) then
          P (xiOnePowTwo (k + 1)).1 x.1 • Specs.SteenrodAlgebra.sq (2 ^ (k + 1))
        else 0) -
        (if d = 2 ^ (k + 2) then
          P (xiOnePowTwo (k + 2)).1 x.1 • Specs.SteenrodAlgebra.sq (2 ^ (k + 2))
        else 0)
  hs1_diff1 : ∀ (d : ℕ) (hd : 1 ≤ d) (hle : d + mStarDeg (k + 1) 1 ≤ 2 ^ (k + 2) + 1)
      (x : steenrodDegreePiece d),
    ∑ i : Fin (2 * (k + 1)), s1 1 d hd hle x i * Specs.SteenrodAlgebra.sq (degC0'' k i) =
      x.1 * Specs.SteenrodAlgebra.sq (2 ^ (k + 1))
  hs1_diff2 : ∀ (d : ℕ) (hd : 1 ≤ d) (hle : d + mStarDeg (k + 1) 2 ≤ 2 ^ (k + 2) + 1)
      (x : steenrodDegreePiece d),
    ∑ i : Fin (2 * (k + 1)), s1 2 d hd hle x i * Specs.SteenrodAlgebra.sq (degC0'' k i) =
      x.1 * Specs.SteenrodAlgebra.sq (2 ^ (k + 2))
  hs1_gen0 : ∀ (i : Fin (2 * (k + 1))) (hd : 1 ≤ degC0'' k i)
      (hle : degC0'' k i + mStarDeg (k + 1) 0 ≤ 2 ^ (k + 2) + 1),
    s1 0 (degC0'' k i) hd hle ⟨Specs.SteenrodAlgebra.sq (degC0'' k i), sq_mem_degreePiece _⟩ =
      fun j => if j = i then 1 else 0
  hs1_gen1 : ∀ (r : Fin (k + 1)) (hd : 1 ≤ 2 ^ r.1)
      (hle : 2 ^ r.1 + mStarDeg (k + 1) 1 ≤ 2 ^ (k + 2) + 1),
    s1 1 (2 ^ r.1) hd hle ⟨Specs.SteenrodAlgebra.sq (2 ^ r.1), sq_mem_degreePiece _⟩ =
      M.entry ⟨r.1, by omega⟩

/-- The three functional-vanishing properties on `kerC0Submodule k N` (`N ≤ 2^{k+2} + 1`)
that imply the strong-induction spanning theorem. -/
structure KerFunctionalVanishingData {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k) (d₁ : StdCycle S α k) : Prop where
  vanish_other : ∀ (N : ℕ), 2 ≤ N → N ≤ 2 ^ (k + 2) + 1 →
    ¬ InHNRang k N → N ≠ 2 ^ k + 1 → N ≠ 3 * 2 ^ k + 1 →
    ∀ φ : kerC0Submodule k N →ₗ[ZMod 2] ZMod 2,
      (∀ w ∈ decomposableKerSubmodule k N, φ w = 0) → φ = 0
  vanish_z1 : ∀ φ : kerC0Submodule k (2 ^ k + 1) →ₗ[ZMod 2] ZMod 2,
    (∀ w ∈ decomposableKerSubmodule k (2 ^ k + 1), φ w = 0) →
    (∀ (hz₁ : iotaK k d₁.z ∈ kerC0Submodule k (2 ^ k + 1)), φ ⟨iotaK k d₁.z, hz₁⟩ = 0) →
    φ = 0
  vanish_z2 : ∀ φ : kerC0Submodule k (3 * 2 ^ k + 1) →ₗ[ZMod 2] ZMod 2,
    (∀ w ∈ decomposableKerSubmodule k (3 * 2 ^ k + 1), φ w = 0) →
    (∀ (hz₂ : rhoK k M d₁.z ∈ kerC0Submodule k (3 * 2 ^ k + 1)), φ ⟨rhoK k M d₁.z, hz₂⟩ = 0) →
    φ = 0

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_SECTION`): existence of `BarToC0Section`. -/
def BarToC0SectionExists : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
    MilnorPairingProps P → Nonempty (BarToC0Section k hk M P)

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_COBAR`): functional vanishing via
cobar duality and Adams Theorem 2.6.2 for `M(k + 1)`. -/
def KerC0FunctionalVanishing : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
      (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
      MilnorPairingProps P →
      BarToC0Section k hk M P →
      Theorem262StatementCorrected (k + 1) (by omega) →
      ∀ (d₁ : StdCycle S α k),
        KerFunctionalVanishingData k hk M d₁

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_INDUCT`): strong-induction assembly
of `SquaringAlgDataRaw` from `KerFunctionalVanishingData`. -/
def SquaringAlgSpanFromVanishing : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1)),
      KerFunctionalVanishingData k hk M d₁ →
      Nonempty (SquaringAlgDataRaw S α k hk M d₁ d₂)

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
