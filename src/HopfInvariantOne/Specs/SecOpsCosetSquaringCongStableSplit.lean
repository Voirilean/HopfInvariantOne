import HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE`

Decomposes Adams Theorem 3.7.2 (`CosetSquaringStableRelation` for `k ≥ 3`) in stable degree
`m = 3 * 2 ^ (k + 1)` into four flat, parallel proof obligations on the universal
`2(k + 1)`-stage Postnikov fibration `F'' -> E'' -> K(ℤ₂, m)` classifying
`(Sq^{2^0}, ..., Sq^{2^k}, Sq^{2^{k+1} + 2^0}, ..., Sq^{2^{k+1} + 2^k})`:
1. `CosetSquaringStableMaps`: construction of the classifying map `k''` and the three fibration
   maps `f₁ : E'' → E_{d₁, m}`, `f₂ : E'' → E_{d₁, m + 2^{k+1}}`, `f₃ : E'' → E_{d₂, m + 2^{k+1}}`.
2. `CosetSquaringStableSerre`: stable Serre cycle lifting on `E''` (`2 ≤ N ≤ 2^{k+2}`) and
   primary factorization `ker(incl^* : H^{5·2^{k+1}}(E'') → H^{5·2^{k+1}}(F'')) ⊆ (p'')^*(A_{2^{k+2}} · ι_m)`.
3. `CosetSquaringStablePullback`: CW-approximation lift `g : |Sing(Σ^{2^{k+2}} ℂP^∞)| → E''`
   representing `Σ^{2^{k+2}}(y^{2^k})`, pullback of the universal degree-`5·2^{k+1}` relation on
   `E''` along `g`, and `2^{k+2}`-fold desuspension to `H^{3·2^{k+1}}(ℂP^∞; ℤ₂)` modulo
   indeterminacy.
4. `CosetSquaringStableAuxVanish`: vanishing of the pulled-back auxiliary secondary-operation
   terms `b · ψ = 0` in `H^{3·2^{k+1}}(ℂP^∞; ℤ₂)` for every allowed auxiliary degree `N`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

lemma degC0''_pos (k : ℕ) (i : Fin (2 * (k + 1))) : 1 ≤ degC0'' k i := by
  unfold degC0''
  split_ifs
  · exact Nat.one_le_two_pow
  · exact le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)

lemma degC0''_le (k : ℕ) (i : Fin (2 * (k + 1))) : degC0'' k i ≤ 2 ^ (k + 1) + 2 ^ k := by
  unfold degC0''
  split_ifs with h
  · have h1 : 2 ^ i.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h1 (Nat.le_add_left _ _)
  · have h1 : 2 ^ (i.1 - (k + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.add_le_add_left h1 _

lemma algN_bounds (k : ℕ) (hk : 3 ≤ k) (N : ℕ)
    (hN : (Even N ∧ 2 ≤ N ∧ N ≤ 2 ^ (k + 2)) ∨
      N = 2 ^ (k + 1) + 1 ∨
      (∃ r : ℕ, 2 ≤ r ∧ r < k ∧ (N = 2 ^ r + 1 ∨ N = 2 ^ (k + 1) + 2 ^ r + 1))) :
    2 ≤ N ∧ N ≤ 2 ^ (k + 2) := by
  rcases hN with ⟨_, hlo, hhi⟩ | rfl | ⟨r, hr2, hrk, rfl | rfl⟩
  · exact ⟨hlo, hhi⟩
  · have hpow : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
    have h2 : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hlo : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr2
    have hhi : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega
  · have hlo : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr2
    have hhi : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega

lemma iotaK_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (d₁ : StdCycle S α k) (i : Fin (2 * (k + 1))) :
    (2 ^ k + 1 < degC0'' k i → iotaK k d₁.z i = 0) ∧
    iotaK k d₁.z i ∈ steenrodDegreePiece (2 ^ k + 1 - degC0'' k i) := by
  unfold iotaK degC0''
  split_ifs with h
  · have hi : i.1 ≤ k := by omega
    have hpow : 2 ^ i.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hi
    refine ⟨fun hlt => by omega, ?_⟩
    have hdeg := (d₁.hN i.1).2
    rw [d₁.hNk] at hdeg
    exact hdeg
  · exact ⟨fun _ => rfl, Submodule.zero_mem _⟩

lemma rhoK_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (M : AdemRightMulMatrix k) (d₁ : StdCycle S α k) (i : Fin (2 * (k + 1))) :
    rhoK k M d₁.z i ∈ steenrodDegreePiece (3 * 2 ^ k + 1 - degC0'' k i) := by
  unfold rhoK
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hlt : 2 ^ r.1 + 2 ^ (k + 1) < degC0'' k i
  · rw [(M.hdeg ⟨r.1, by omega⟩ i).1 hlt, mul_zero]
    exact Submodule.zero_mem _
  · have h1 := (d₁.hN r.1).2
    rw [d₁.hNk] at h1
    have h2 := (M.hdeg ⟨r.1, by omega⟩ i).2
    have hmul := steenrodDegreePiece_mul_mem h1 h2
    have hr : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have heq : (2 ^ k + 1 - 2 ^ r.1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
        3 * 2 ^ k + 1 - degC0'' k i := by omega
    rw [heq] at hmul
    exact hmul

lemma rhoKSucc_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (M : AdemRightMulMatrix k) (d₂ : StdCycle S α (k + 1)) (i : Fin (2 * (k + 1))) :
    rhoKSucc k M d₂.z i ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - degC0'' k i) := by
  unfold rhoKSucc
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hlt : 2 ^ r.1 + 2 ^ (k + 1) < degC0'' k i
  · rw [(M.hdeg r i).1 hlt, mul_zero]
    exact Submodule.zero_mem _
  · have h1 := (d₂.hN r.1).2
    rw [d₂.hNk] at h1
    have h2 := (M.hdeg r i).2
    have hmul := steenrodDegreePiece_mul_mem h1 h2
    have hr : 2 ^ r.1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have heq : (2 ^ (k + 1) + 1 - 2 ^ r.1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
        2 ^ (k + 2) + 1 - degC0'' k i := by omega
    rw [heq] at hmul
    exact hmul

/-- Coordinate projection from the `2(k + 1)`-fold Eilenberg–MacLane product
`∏_{i < 2(k+1)} K(ℤ₂, m + degC0'' k i)`. -/
def emMultiProdProj (k m : ℕ) (i : Fin (2 * (k + 1))) :
    C(∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j), emSpace (m + degC0'' k i)) where
  toFun f := f i
  continuous_toFun := continuous_apply i

/-- The `i`-th canonical loop-space fiber class on
`Ω(∏_{j < 2(k+1)} emSpace (m + degC0'' k j), b₀)`. -/
noncomputable def multiLoopClass (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (k m : ℕ) (hm : 1 ≤ m)
    (b₀ : ∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) (i : Fin (2 * (k + 1))) :
    SingCohomology (LoopSpace (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) b₀)
      (m + degC0'' k i - 1) :=
  (σ.susp (m + degC0'' k i - 1) (by have := degC0''_pos k i; omega)).symm
    (cohomologyCast
      (by have := degC0''_pos k i; omega : m + degC0'' k i = (m + degC0'' k i - 1) + 1)
      (cohomologyMap
        ((emMultiProdProj k m i).comp
          (evalLoop (∀ j : Fin (2 * (k + 1)), emSpace (m + degC0'' k j)) b₀))
        (m + degC0'' k i) (ι.ι (m + degC0'' k i))))

/-- Action of a `2(k + 1)`-coordinate homogeneous cycle coefficient `w i ∈ A_{N - degC0'' k i}`
on a class of degree `m + degC0'' k i - 1`, cast into degree `m + (N - 1)`. -/
noncomputable def multiCoefAct (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (k m N : ℕ) (hN : 1 ≤ N)
    (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hw : ∀ i : Fin (2 * (k + 1)),
      (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i))
    {X : Type} [TopologicalSpace X] (i : Fin (2 * (k + 1)))
    (y : SingCohomology X (m + degC0'' k i - 1)) :
    SingCohomology X (m + (N - 1)) :=
  if hle : degC0'' k i ≤ N then
    cohomologyCast (by have := degC0''_pos k i; omega)
      (α.act (N - degC0'' k i) ⟨w i, (hw i).2⟩ (m + degC0'' k i - 1) y)
  else 0

/-- The `2(k + 1)`-stage universal Postnikov classifying map
`k'' : K(ℤ₂, m) → ∏_{i < 2(k+1)} K(ℤ₂, m + degC0'' k i)` realizing `Sq^{degC0'' k i}`. -/
structure MultiStageBase (S : SteenrodSquareOperations) (ι : EMFundClasses)
    (k m : ℕ) : Type where
  kMap : C(emSpace m, ∀ i : Fin (2 * (k + 1)), emSpace (m + degC0'' k i))
  hkMap : ∀ i : Fin (2 * (k + 1)),
    cohomologyMap ((emMultiProdProj k m i).comp kMap) (m + degC0'' k i) (ι.ι (m + degC0'' k i)) =
      S.sq (degC0'' k i) m (ι.ι m)

/-- The three fibration maps `f₁ : E'' → E_{d₁, 3·2^{k+1}}`, `f₂ : E'' → E_{d₁, 4·2^{k+1}}`,
`f₃ : E'' → E_{d₂, 4·2^{k+1}}` compatible with the base projections and inducing `iotaK`, `rhoK`,
`rhoKSucc` on the fiber `F''`. -/
structure MultiStageFibrationMaps (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (k : ℕ) (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1) (M : AdemRightMulMatrix k)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
    (u₁ : UniversalCosetOp S α σ ι k hk d₁)
    (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))) : Type where
  f₁ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))),
          HomotopyFiber (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
            ((u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
              (emBasepoint (3 * 2 ^ (k + 1)))))
  f₂ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))),
          HomotopyFiber (u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
            ((u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
              (emBasepoint (4 * 2 ^ (k + 1)))))
  f₃ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))),
          HomotopyFiber (u₂.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
            ((u₂.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
              (emBasepoint (4 * 2 ^ (k + 1)))))
  hf₁_base :
    cohomologyMap ((homotopyFiberProj _ _).comp f₁) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))) =
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))
  hf₂_base :
    cohomologyMap ((homotopyFiberProj _ _).comp f₂) (4 * 2 ^ (k + 1)) (ι.ι (4 * 2 ^ (k + 1))) =
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (4 * 2 ^ (k + 1))
        (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
          (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))))
  hf₃_base :
    cohomologyMap ((homotopyFiberProj _ _).comp f₃) (4 * 2 ^ (k + 1)) (ι.ι (4 * 2 ^ (k + 1))) =
      cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (4 * 2 ^ (k + 1))
        (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
          (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))))
  hf₁_fiber :
    cohomologyCast
        (by rw [d₁.hNk]; simp : 3 * 2 ^ (k + 1) + (d₁.N - 1) = 3 * 2 ^ (k + 1) + 2 ^ k)
      (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (3 * 2 ^ (k + 1) + (d₁.N - 1))
        (cohomologyMap f₁ (3 * 2 ^ (k + 1) + (d₁.N - 1))
          (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)) =
    ∑ i : Fin (2 * (k + 1)),
      multiCoefAct S α k (3 * 2 ^ (k + 1)) (2 ^ k + 1) (Nat.succ_pos _)
        (iotaK k d₁.z) (iotaK_deg d₁) i
        (multiLoopClass S σ ι k (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)
          (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)
  hf₂_fiber :
    cohomologyCast
        (by rw [d₁.hNk]; simp : 4 * 2 ^ (k + 1) + (d₁.N - 1) = 4 * 2 ^ (k + 1) + 2 ^ k)
      (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (4 * 2 ^ (k + 1) + (d₁.N - 1))
        (cohomologyMap f₂ (4 * 2 ^ (k + 1) + (d₁.N - 1))
          (u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)) =
    ∑ i : Fin (2 * (k + 1)),
      cohomologyCast
        (by
          have h1 := degC0''_pos k i
          have h2 := degC0''_le k i
          have _ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
          omega :
          (3 * 2 ^ (k + 1) + degC0'' k i - 1) + (3 * 2 ^ k + 1 - degC0'' k i) =
            4 * 2 ^ (k + 1) + 2 ^ k)
        (α.act (3 * 2 ^ k + 1 - degC0'' k i) ⟨rhoK k M d₁.z i, rhoK_deg M d₁ i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1)
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i))
  hf₃_fiber :
    cohomologyCast
        (by rw [d₂.hNk]; simp only [Nat.add_sub_cancel]; omega :
          4 * 2 ^ (k + 1) + (d₂.N - 1) = 5 * 2 ^ (k + 1))
      (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (4 * 2 ^ (k + 1) + (d₂.N - 1))
        (cohomologyMap f₃ (4 * 2 ^ (k + 1) + (d₂.N - 1))
          (u₂.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)) =
    ∑ i : Fin (2 * (k + 1)),
      cohomologyCast
        (by
          have h1 := degC0''_pos k i
          have h2 := degC0''_le k i
          have _ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
          have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
          omega :
          (3 * 2 ^ (k + 1) + degC0'' k i - 1) + (2 ^ (k + 2) + 1 - degC0'' k i) =
            5 * 2 ^ (k + 1))
        (α.act (2 ^ (k + 2) + 1 - degC0'' k i) ⟨rhoKSucc k M d₂.z i, rhoKSucc_deg M d₂ i⟩
          (3 * 2 ^ (k + 1) + degC0'' k i - 1)
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i))

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_MAPS`): existence of `k''` and the three
fibration maps `f₁, f₂, f₃`. -/
def CosetSquaringStableMaps : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1),
      Nonempty (MultiStageBase S ι k (3 * 2 ^ (k + 1))) ∧
      ∀ (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))) (M : AdemRightMulMatrix k)
        (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
        (u₁ : UniversalCosetOp S α σ ι k hk d₁)
        (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂),
        Nonempty (MultiStageFibrationMaps S α σ ι k hk hk1 M d₁ d₂ u₁ u₂ k'')

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE`): stable Serre cycle lifting on `E''`
for `2 ≤ N ≤ 2 ^ (k + 2)` and primary factorization in degree `5 * 2 ^ (k + 1)`. -/
def CosetSquaringStableSerre : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k)
      (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))),
      (∀ (N : ℕ) (hN_lo : 2 ≤ N) (_hN_hi : N ≤ 2 ^ (k + 2))
        (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
        (hw_deg : ∀ i : Fin (2 * (k + 1)),
          (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i)),
        ∑ i : Fin (2 * (k + 1)), w i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0 →
        ∃ ψ : SingCohomology
            (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
            (3 * 2 ^ (k + 1) + (N - 1)),
          cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
            (3 * 2 ^ (k + 1) + (N - 1)) ψ =
            ∑ i : Fin (2 * (k + 1)),
              multiCoefAct S α k (3 * 2 ^ (k + 1)) N (by omega) w hw_deg i
                (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
                  (by have := Nat.two_pow_pos (k + 1); omega)
                  (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) ∧
      (∀ (D : SingCohomology
          (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (5 * 2 ^ (k + 1))),
        cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (5 * 2 ^ (k + 1)) D = 0 →
        ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2))),
          D = cohomologyMap
            (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
            (5 * 2 ^ (k + 1))
            (cohomologyCast
              (by rw [Nat.pow_succ]; ring :
                3 * 2 ^ (k + 1) + 2 ^ (k + 2) = 5 * 2 ^ (k + 1))
              (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))))

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_PULLBACK`): CW-approximation lift
`g : |Sing(Σ^{2^{k+2}} ℂP^∞)| → E''`, pullback of the universal degree-`5·2^{k+1}` relation on
`E''`, and `2^{k+2}`-fold desuspension to `ℂP^∞` modulo indeterminacy. -/
def CosetSquaringStablePullback : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (hk1 : 3 ≤ k + 1)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
      (u₁ : UniversalCosetOp S α σ ι k hk d₁)
      (u₂ : UniversalCosetOp S α σ ι (k + 1) hk1 d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (alg : SquaringAlgData S α k hk d₁ d₂)
        (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
        (maps : MultiStageFibrationMaps S α σ ι k hk hk1 alg.M d₁ d₂ u₁ u₂ k'')
        (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2)))
        (ψ_univ : (j : Fin alg.numAux) →
          SingCohomology
            (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
            (3 * 2 ^ (k + 1) + (alg.N j - 1))),
        cohomologyCast
            (by rw [d₂.hNk]; simp only [Nat.add_sub_cancel]; omega :
              4 * 2 ^ (k + 1) + (d₂.N - 1) = 5 * 2 ^ (k + 1))
          (cohomologyMap maps.f₃ (4 * 2 ^ (k + 1) + (d₂.N - 1))
            (u₂.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ) -
        cohomologyCast
            (by
              have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
              omega : (3 * 2 ^ (k + 1) + 2 ^ k) + 3 * 2 ^ k = 5 * 2 ^ (k + 1))
          (α.act (3 * 2 ^ k) ⟨alg.a0k, alg.ha0k⟩ (3 * 2 ^ (k + 1) + 2 ^ k)
            (cohomologyCast
              (by rw [d₁.hNk]; simp : 3 * 2 ^ (k + 1) + (d₁.N - 1) = 3 * 2 ^ (k + 1) + 2 ^ k)
              (cohomologyMap maps.f₁ (3 * 2 ^ (k + 1) + (d₁.N - 1))
                (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ))) -
        cohomologyCast
            (by
              have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
              omega : (4 * 2 ^ (k + 1) + 2 ^ k) + 2 ^ k = 5 * 2 ^ (k + 1))
          (α.act (2 ^ k) ⟨alg.a0k', alg.ha0k'⟩ (4 * 2 ^ (k + 1) + 2 ^ k)
            (cohomologyCast
              (by rw [d₁.hNk]; simp : 4 * 2 ^ (k + 1) + (d₁.N - 1) = 4 * 2 ^ (k + 1) + 2 ^ k)
              (cohomologyMap maps.f₂ (4 * 2 ^ (k + 1) + (d₁.N - 1))
                (u₁.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ))) -
        (∑ j : Fin alg.numAux,
          cohomologyCast
            (by
              have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
              have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
              omega :
              (3 * 2 ^ (k + 1) + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
                5 * 2 ^ (k + 1))
            (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
              (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j))) =
        cohomologyMap
          (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (5 * 2 ^ (k + 1))
          (cohomologyCast
            (by rw [Nat.pow_succ]; ring :
              3 * 2 ^ (k + 1) + 2 ^ (k + 2) = 5 * 2 ^ (k + 1))
            (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) →
        ∃ (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
              HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))))
          (ψ : (j : Fin alg.numAux) → SingCohomology CP.space (2 * 2 ^ k + (alg.N j - 1))),
          cohomologyMap ((homotopyFiberProj _ _).comp g) (3 * 2 ^ (k + 1))
              (ι.ι (3 * 2 ^ (k + 1))) =
            cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
              (cohomologyCast
                (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
                  2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
                (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
                  (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))) ∧
          (∀ j : Fin alg.numAux,
            cohomologyMap g (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j) =
              cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
                (3 * 2 ^ (k + 1) + (alg.N j - 1))
                (cohomologyCast
                  (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
                    2 * 2 ^ k + (alg.N j - 1) + 2 ^ (k + 2) =
                      3 * 2 ^ (k + 1) + (alg.N j - 1))
                  (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + (alg.N j - 1))
                    (by have := Nat.two_pow_pos k; omega) (ψ j)))) ∧
          (u₂.op).val (2 * 2 ^ (k + 1))
              (cohomologyCast
                (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
                (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
            cohomologyCast
              (by
                have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h1, h2, Nat.pow_succ]; ring)
              (α.act (3 * 2 ^ k) ⟨alg.a0k, alg.ha0k⟩ (2 * 2 ^ k + (d₁.N - 1))
                ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
            cohomologyCast
              (by
                have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h1, h2, Nat.pow_succ]; ring)
              (α.act (2 ^ k) ⟨alg.a0k', alg.ha0k'⟩ (2 * 2 ^ (k + 1) + (d₁.N - 1))
                ((u₁.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))))) -
            cohomologyCast
              (by
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h2, Nat.pow_succ, Nat.pow_succ]; ring)
              (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) -
            (∑ j : Fin alg.numAux,
              cohomologyCast
                (by
                  have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
                  have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
                  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
                  omega :
                  (2 * 2 ^ k + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
                    2 * 2 ^ (k + 1) + (d₂.N - 1))
                (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
                  (2 * 2 ^ k + (alg.N j - 1)) (ψ j))) ∈
            indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ (k + 1))

/-- Child 4 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH`): vanishing of each pulled-back
auxiliary secondary-operation term `b · ψ = 0` on `ℂP^∞`. -/
def CosetSquaringStableAuxVanish : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
        (g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
          HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) (3 * 2 ^ (k + 1))
            (ι.ι (3 * 2 ^ (k + 1))) =
          cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
            (cohomologyCast
              (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
                2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
              (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
                (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))) →
        ∀ (N : ℕ)
          (hN : (Even N ∧ 2 ≤ N ∧ N ≤ 2 ^ (k + 2)) ∨
            N = 2 ^ (k + 1) + 1 ∨
            (∃ r : ℕ, 2 ≤ r ∧ r < k ∧ (N = 2 ^ r + 1 ∨ N = 2 ^ (k + 1) + 2 ^ r + 1)))
          (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
          (hw_deg : ∀ i : Fin (2 * (k + 1)),
            (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i)),
          ∑ i : Fin (2 * (k + 1)), w i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0 →
          ∀ (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - N))
            (ψ_univ : SingCohomology
              (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
              (3 * 2 ^ (k + 1) + (N - 1))),
            cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
              (3 * 2 ^ (k + 1) + (N - 1)) ψ_univ =
              ∑ i : Fin (2 * (k + 1)),
                multiCoefAct S α k (3 * 2 ^ (k + 1)) N
                  (by have := algN_bounds k hk N hN; omega) w hw_deg i
                  (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
                    (by have := Nat.two_pow_pos (k + 1); omega)
                    (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i) →
            ∀ (ψ : SingCohomology CP.space (2 * 2 ^ k + (N - 1))),
              cohomologyMap g (3 * 2 ^ (k + 1) + (N - 1)) ψ_univ =
                cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space))
                  (3 * 2 ^ (k + 1) + (N - 1))
                  (cohomologyCast
                    (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
                      2 * 2 ^ k + (N - 1) + 2 ^ (k + 2) = 3 * 2 ^ (k + 1) + (N - 1))
                    (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k + (N - 1))
                      (by have := Nat.two_pow_pos k; omega) ψ)) →
              α.act (2 ^ (k + 2) + 1 - N) ⟨b, hb⟩ (2 * 2 ^ k + (N - 1)) ψ = 0

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
