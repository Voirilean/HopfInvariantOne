import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCanonicalModel
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_MODEL`

Defines the canonical topological homotopy fiber `HomotopyFiber k b₀` and loop-space evaluation
counit `evalLoop` on the mainline Eilenberg–MacLane model `emSpace n = |emSimpSet n|`, and
packages Adams's universal two-stage Postnikov coset-additive secondary operations
(`UniversalCosetOp`) into four independent flat proof obligations:
1. `UniversalCosetOpExists` (Adams §§3.3–3.6, Theorem 3.6.1),
2. `UniversalCosetCartanPow` (Adams §3.9, Theorem 3.9.4),
3. `UniversalCosetBaseK3` (Adams §§4.4–4.5, Theorem 4.4.1 / 4.5.1),
4. `UniversalCosetSquaringStep` (Adams §4.5).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetModelSplit

open CategoryTheory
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

/-- The unique point of the standard `0`-simplex `Δ⁰`. -/
def stdSimplexZeroPt : StdSimplex 0 :=
  ⟨fun _ => 1, by simp [SimplexCategory.toTopObj]; rfl⟩

/-- The zero `n`-cocycle on `Δ⁰`, serving as the canonical `0`-simplex of `emSimpSet n`. -/
def emZeroCocycle (n : ℕ) : EMCocycle n 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- The canonical basepoint of `emSpace n = |emSimpSet n|`. -/
def emBasepoint (n : ℕ) : emSpace n :=
  Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨0, emZeroCocycle n⟩, stdSimplexZeroPt⟩

/-- The based loop space `Ω(Y, y₀)` with the subspace topology from the compact-open topology on
`C(unitInterval, Y)`. -/
def LoopSpace (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Type :=
  { γ : C(unitInterval, Y) // γ 0 = y₀ ∧ γ 1 = y₀ }

instance instTopologicalSpaceLoopSpace (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    TopologicalSpace (LoopSpace Y y₀) :=
  inferInstanceAs (TopologicalSpace { γ : C(unitInterval, Y) // γ 0 = y₀ ∧ γ 1 = y₀ })

/-- The canonical evaluation counit `Σ(Ω(Y, y₀)) → Y`, `(γ, t) ↦ γ(t)`. -/
def evalLoop (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(Suspension (LoopSpace Y y₀), Y) where
  toFun := Quot.lift
    (fun p : LoopSpace Y y₀ × unitInterval => p.1.1 p.2)
    (by
      intro a b h
      cases h with
      | zero γ₁ γ₂ =>
        change γ₁.1 0 = γ₂.1 0
        rw [γ₁.2.1, γ₂.2.1]
      | one γ₁ γ₂ =>
        change γ₁.1 1 = γ₂.1 1
        rw [γ₁.2.2, γ₂.2.2])
  continuous_toFun := by
    apply continuous_quot_lift
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)

/-- The canonical topological homotopy fiber `hofib(k, b₀) = {(b, γ) ∈ B × P(K) | γ(0) = b₀, γ(1) = k(b)}`
of a continuous map `k : B → K` over `b₀ : K`. -/
def HomotopyFiber {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) : Type :=
  { p : B × C(unitInterval, K) // p.2 0 = b₀ ∧ p.2 1 = k p.1 }

instance instTopologicalSpaceHomotopyFiber {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) : TopologicalSpace (HomotopyFiber k b₀) :=
  inferInstanceAs (TopologicalSpace { p : B × C(unitInterval, K) // p.2 0 = b₀ ∧ p.2 1 = k p.1 })

/-- The fibration projection `p : HomotopyFiber k b₀ → B`. -/
def homotopyFiberProj {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) : C(HomotopyFiber k b₀, B) where
  toFun p := p.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- The fiber inclusion `i : Ω(K, k(x₀)) → HomotopyFiber k (k(x₀))`. -/
def homotopyFiberIncl {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) : C(LoopSpace K (k x₀), HomotopyFiber k (k x₀)) where
  toFun γ := ⟨(x₀, γ.1), γ.2⟩
  continuous_toFun :=
    (continuous_const.prod_mk continuous_subtype_val).subtype_mk _

/-- Coordinate projection from the finite product `∏_{r ≤ J} K(ℤ₂, m + 2^r)`. -/
def emProdProj (m J : ℕ) (r : Fin (J + 1)) :
    C(∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1), emSpace (m + 2 ^ r.1)) where
  toFun f := f r
  continuous_toFun := continuous_apply r

/-- A family of fundamental singular cohomology classes `ι_n ∈ H^n(emSpace n; ℤ₂)` matching the
tautological simplicial fundamental classes `emFundSimpClass n`. -/
structure EMFundClasses : Type 1 where
  ι : ∀ n : ℕ, SingCohomology (emSpace n) n
  hι : ∀ n : ℕ, geomRealUnitCohom (emSimpSet n) n (ι n) = emFundSimpClass n

/-- The `r`-th canonical loop-space fiber class `σ⁻¹((proj_r ∘ evalLoop)^* ι_{m + 2^r})` in
`H^{m + 2^r - 1}(Ω(∏_{j ≤ J} emSpace (m + 2^j), b₀); ℤ₂)`. -/
noncomputable def loopClass (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (m J : ℕ) (hm : 1 ≤ m)
    (b₀ : ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) (r : Fin (J + 1)) :
    SingCohomology (LoopSpace (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) b₀)
      (m + 2 ^ r.1 - 1) :=
  (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)).symm
    (cohomologyCast
      (by have := Nat.two_pow_pos r.1; omega : m + 2 ^ r.1 = (m + 2 ^ r.1 - 1) + 1)
      (cohomologyMap
        ((emProdProj m J r).comp
          (evalLoop (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) b₀))
        (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))

/-- Two-stage Postnikov universal example for a standard cycle `d : StdCycle S α k` in degree
`m ≥ 1` (Adams 1960, §§3.3–3.6): a classifying map `kMap : K(ℤ₂, m) → ∏_{r ≤ J} K(ℤ₂, m + 2^r)`
realizing `(Sq^{2^0}, ..., Sq^{2^J})` together with a universal class `φ ∈ H^{m + N - 1}(hofib kMap)`
restricting on the fiber `Ω(∏ K(ℤ₂, m + 2^r))` to `∑_{r ≤ J} (d.z r) · loopClass r`. -/
structure TwoStageUniversalData (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    {k : ℕ} (d : StdCycle S α k) (m : ℕ) (hm : 1 ≤ m) : Type where
  kMap : C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))
  hkMap : ∀ r : Fin (d.J + 1),
    cohomologyMap ((emProdProj m d.J r).comp kMap) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
      S.sq (2 ^ r.1) m (ι.ι m)
  φ : SingCohomology (HomotopyFiber kMap (kMap (emBasepoint m))) (m + (d.N - 1))
  hφ_fiber :
    cohomologyMap (homotopyFiberIncl kMap (emBasepoint m)) (m + (d.N - 1)) φ =
      ∑ r : Fin (d.J + 1),
        coefActLow S α d.z d.N d.hN m r.1
          (by
            have hle : r.1 ≤ k := by
              have hr := Nat.lt_succ_iff.mp r.2
              have hJk := d.hJk
              omega
            have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
            have hNk := d.hNk
            omega)
          (loopClass S σ ι m d.J hm (kMap (emBasepoint m)) r)

/-- A coset-additive stable secondary operation associated with `d : StdCycle S α k` equipped with
its Adams universal two-stage Postnikov examples in all degrees `m ≥ 1`. -/
structure UniversalCosetOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k) : Type 1 where
  op : CosetSecondaryOp S α σ d.z d.N d.hN d.J
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), TwoStageUniversalData S α σ ι d m hm
  compat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
      op.val m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) -
        cohomologyMap g (m + (d.N - 1)) (univ m hm).φ ∈
        indeterminacy S α d.z d.N d.hN m

/-- Child 1 (`M10M_SQFAM_COSET_EXIST`): Adams §§3.3–3.6 existence of fundamental classes
on `emSpace` and universal two-stage Postnikov coset-additive secondary operations for all
standard cycles `d : StdCycle S α k` (`k ≥ 3`). -/
def UniversalCosetOpExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∃ ι : EMFundClasses,
      ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
        Nonempty (UniversalCosetOp S α σ ι k hk d)

/-- Child 2 (`M10M_SQFAM_COSET_CARTAN`): Adams §3.9 (Theorem 3.9.4) Cartan-power formula
on `ℂP^∞` for any universal two-stage Postnikov coset-additive secondary operation. -/
def UniversalCosetCartanPow : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d),
      CosetCartanPow S α σ k hk d u.op

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3`): Adams §§4.4–4.5 (Theorem 4.4.1 / 4.5.1)
`k = 3` base evaluation `Φ_{0,3}(y^8) = y^{12}` on `ℂP^∞` for any universal two-stage Postnikov
coset-additive secondary operation. -/
def UniversalCosetBaseK3 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d : StdCycle S α 3)
      (u : UniversalCosetOp S α σ ι 3 (le_refl 3) d),
      CosetBaseValue S α σ 3 (le_refl 3) d u.op

/-- Child 4 (`M10M_SQFAM_COSET_SQUARING`): Adams §4.5 squaring relation
`Φ_{0,k+1}(y^{2^{k+1}}) = (Φ_{0,k}(y^{2^k}))^2` on `ℂP^∞` for any universal two-stage Postnikov
coset-additive secondary operations. -/
def UniversalCosetSquaringStep : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
      (u₁ : UniversalCosetOp S α σ ι k hk d₁)
      (u₂ : UniversalCosetOp S α σ ι (k + 1) (by omega) d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (u₂.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))) =
        cohomologyCast
          (by
            have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
            have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
            rw [h1, h2, Nat.pow_succ]
            ring)
          (cupProduct (2 * 2 ^ k + (d₁.N - 1)) (2 * 2 ^ k + (d₁.N - 1))
            ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))
            ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))

end HopfInvariantOne.Specs.SecOpsCosetModelSplit
