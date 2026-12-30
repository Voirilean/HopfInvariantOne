import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Lift.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Basic

open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Lift.Basic

/-! ### Reduction proof helpers -/

private lemma abel_add_sub_cancel {G : Type*} [AddCommGroup G] (a b c : G) :
    a - c = (a - b) + (b - c) := by abel

private lemma abel_sub_add_sub_sub {G : Type*} [AddCommGroup G] (a b c d : G) :
    a - b = (a - c) + ((d - b) - (d - c)) := by abel

private lemma abel_sub_sub_sub {G : Type*} [AddCommGroup G] (a b c d : G) :
    a - b = ((c - b) - (c - d)) - (d - a) := by abel

private lemma abel_sub_eq_add_sub {G : Type*} [AddCommGroup G] (a b c : G) :
    a - b = (a - c) - (b - c) := by abel

private lemma abel_sub_cancel_add {G : Type*} [AddCommGroup G] (p q : G) :
    p + q - q = p := by abel

private lemma abel_four_sub_cancel {G : Type*} [AddCommGroup G] (a b c d : G) :
    a + b + c + d - a - b - c - d = 0 := by abel

private lemma cast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; simp [cohomologyCast]

private lemma cast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) :
    cohomologyCast h x = x := by
  simp [cohomologyCast]

private lemma cast_cohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; simp [cohomologyCast]

private lemma sq_cast {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) =
      cohomologyCast (by omega : a + k = b + k) (S.sq k a x) := by
  subst h; simp [cohomologyCast]

private lemma act_cast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
    {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    α.act d a n (cohomologyCast h x) =
      cohomologyCast (by omega : m + d = n + d) (α.act d a m x) := by
  subst h; simp [cohomologyCast]

private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (d n : ℕ) (x : SingCohomology X n) :
    α.act d ⟨0, Submodule.zero_mem _⟩ n x = 0 := by
  have h := hα.act_add d ⟨0, Submodule.zero_mem _⟩ ⟨0, Submodule.zero_mem _⟩ n x
  have h0 : (⟨0, Submodule.zero_mem _⟩ : ↥(steenrodDegreePiece d)) +
      ⟨0, Submodule.zero_mem _⟩ = ⟨0, Submodule.zero_mem _⟩ := by ext; simp
  rw [h0] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma act_smul_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (d : ℕ) (c : ZMod 2) (a : ↥(steenrodDegreePiece d)) (n : ℕ) (x : SingCohomology X n) :
    α.act d (c • a) n x = c • α.act d a n x := by
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · have h0 : (0 : ZMod 2) • a = ⟨0, Submodule.zero_mem _⟩ := by ext; simp
    rw [h0, act_zero_elem hα, zero_smul]
  · simp

private lemma susp_cast {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {X : Type} [TopologicalSpace X] {a b : ℕ} (hab : a = b) (ha1 : 1 ≤ a)
    (y : SingCohomology X a) :
    σ.susp b (by omega) (cohomologyCast hab y) =
      cohomologyCast (by omega : a + 1 = b + 1) (σ.susp a ha1 y) := by
  subst hab; simp [cohomologyCast]

private lemma susp_act_sqMonomial {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {X : Type} [TopologicalSpace X] :
    ∀ (I : List ℕ) (m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m),
      cohomologyCast (by omega : (m + I.sum) + 1 = (m + 1) + I.sum)
          (σ.susp (m + I.sum) (by omega)
            (α.act I.sum ⟨sqMonomial I, Submodule.subset_span ⟨I, rfl, rfl⟩⟩ m x)) =
        α.act I.sum ⟨sqMonomial I, Submodule.subset_span ⟨I, rfl, rfl⟩⟩ (m + 1) (σ.susp m hm x)
  | [], m, hm, x => by
    simp only [List.sum_nil]
    have h1 : sqMonomial ([] : List ℕ) = HopfInvariantOne.Specs.SteenrodAlgebra.sq 0 := by
      simp [sqMonomial, HopfInvariantOne.Specs.SteenrodAlgebra.sq_zero]
    have hmem : sqMonomial ([] : List ℕ) ∈ steenrodDegreePiece 0 :=
      Submodule.subset_span ⟨[], rfl, rfl⟩
    have heq : (⟨sqMonomial [], hmem⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by ext; exact h1
    rw [heq, hα.act_sq, hα.act_sq]
    exact hσ.props.susp_sq 0 m hm x
  | k :: J, m, hm, x => by
    have hJ : sqMonomial J ∈ steenrodDegreePiece J.sum :=
      Submodule.subset_span ⟨J, rfl, rfl⟩
    have hcons : sqMonomial (k :: J) =
        HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial J := by
      simp [sqMonomial]
    have hmul1 : cohomologyCast (by omega : m + (k + J.sum) = (m + J.sum) + k)
        (α.act (k + J.sum) ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial J,
          steenrodDegreePiece_mul_mem (sq_mem_degreePiece k) hJ⟩ m x) =
        S.sq k (m + J.sum) (α.act J.sum ⟨sqMonomial J, hJ⟩ m x) := by
      rw [hα.act_mul k J.sum ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
        ⟨sqMonomial J, hJ⟩ m x _, hα.act_sq]
    have hmul2 : cohomologyCast (by omega : (m + 1) + (k + J.sum) = ((m + 1) + J.sum) + k)
        (α.act (k + J.sum) ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial J,
          steenrodDegreePiece_mul_mem (sq_mem_degreePiece k) hJ⟩ (m + 1) (σ.susp m hm x)) =
        S.sq k ((m + 1) + J.sum) (α.act J.sum ⟨sqMonomial J, hJ⟩ (m + 1) (σ.susp m hm x)) := by
      rw [hα.act_mul k J.sum ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
        ⟨sqMonomial J, hJ⟩ (m + 1) (σ.susp m hm x) _, hα.act_sq]
    have heq_sub : (⟨sqMonomial (k :: J), Submodule.subset_span ⟨k :: J, rfl, rfl⟩⟩ :
        ↥(steenrodDegreePiece (k + J.sum))) =
        ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial J,
          steenrodDegreePiece_mul_mem (sq_mem_degreePiece k) hJ⟩ := by
      ext; exact hcons
    change cohomologyCast (by omega : (m + (k + J.sum)) + 1 = (m + 1) + (k + J.sum))
        (σ.susp (m + (k + J.sum)) (by omega)
          (α.act (k + J.sum) ⟨sqMonomial (k :: J), _⟩ m x)) =
      α.act (k + J.sum) ⟨sqMonomial (k :: J), _⟩ (m + 1) (σ.susp m hm x)
    rw [heq_sub]
    apply (cohomologyCast (by omega : (m + 1) + (k + J.sum) = ((m + 1) + J.sum) + k)).injective
    rw [hmul2, ← susp_act_sqMonomial hα hσ J m hm x, sq_cast]
    rw [← hσ.props.susp_sq k (m + J.sum) (by omega) (α.act J.sum ⟨sqMonomial J, hJ⟩ m x)]
    rw [← hmul1, susp_cast _ (by omega)]
    simp only [cast_trans]

private lemma susp_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {X : Type} [TopologicalSpace X] {d : ℕ} (a : ↥(steenrodDegreePiece d))
    (m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m) :
    cohomologyCast (by omega : (m + d) + 1 = (m + 1) + d)
        (σ.susp (m + d) (by omega) (α.act d a m x)) =
      α.act d a (m + 1) (σ.susp m hm x) := by
  rcases a with ⟨a, ha⟩
  revert m hm x
  refine Submodule.span_induction (p := fun a ha =>
      ∀ (m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m),
        cohomologyCast (by omega : (m + d) + 1 = (m + 1) + d)
            (σ.susp (m + d) (by omega) (α.act d ⟨a, ha⟩ m x)) =
          α.act d ⟨a, ha⟩ (m + 1) (σ.susp m hm x)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨I, hI, rfl⟩
    subst hI
    exact susp_act_sqMonomial hα hσ I
  · intro m hm x
    rw [act_zero_elem hα, act_zero_elem hα, map_zero, map_zero]
  · intro a₁ a₂ ha₁ ha₂ ih₁ ih₂ m hm x
    have hadd1 := hα.act_add d ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ m x
    have hadd2 := hα.act_add d ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (m + 1) (σ.susp m hm x)
    change cohomologyCast _ (σ.susp _ _ (α.act d (⟨a₁, ha₁⟩ + ⟨a₂, ha₂⟩) m x)) =
      α.act d (⟨a₁, ha₁⟩ + ⟨a₂, ha₂⟩) (m + 1) (σ.susp m hm x)
    rw [hadd1, hadd2, map_add, map_add, ih₁ m hm x, ih₂ m hm x]
  · intro c a ha ih m hm x
    change cohomologyCast _ (σ.susp _ _ (α.act d (c • ⟨a, ha⟩) m x)) =
      α.act d (c • ⟨a, ha⟩) (m + 1) (σ.susp m hm x)
    rw [act_smul_elem hα, act_smul_elem hα, map_smul, map_smul, ih m hm x]

private lemma iterSuspEquiv_sq {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (k m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m),
      cohomologyCast (by omega : (m + k) + n = (m + n) + k)
          (iterSuspEquiv S σ n (m + k) (by omega) (S.sq k m x)) =
        S.sq k (m + n) (iterSuspEquiv S σ n m hm x)
  | 0, _, _, k, m, _, x => by
    change cohomologyCast _ (S.sq k m x) = S.sq k m x
    exact cast_self _ _
  | n + 1, X, _, k, m, hm, x => by
    simp only [iterSuspEquiv, LinearEquiv.trans_apply]
    have ih := iterSuspEquiv_sq hσ n k m hm x
    have hs := hσ.props.susp_sq k (m + n) (by omega) (iterSuspEquiv S σ n m hm x)
    change cohomologyCast _ (σ.susp ((m + k) + n) _ _) =
      S.sq k ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x))
    rw [← hs, ← ih, susp_cast _ (by omega), cast_trans]

private lemma iterSuspEquiv_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
      (m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m),
      cohomologyCast (by omega : (m + d) + n = (m + n) + d)
          (iterSuspEquiv S σ n (m + d) (by omega) (α.act d a m x)) =
        α.act d a (m + n) (iterSuspEquiv S σ n m hm x)
  | 0, _, _, d, a, m, _, x => by
    change cohomologyCast _ (α.act d a m x) = α.act d a m x
    exact cast_self _ _
  | n + 1, X, _, d, a, m, hm, x => by
    simp only [iterSuspEquiv, LinearEquiv.trans_apply]
    have ih := iterSuspEquiv_act hα hσ n d a m hm x
    have hs := susp_act hα hσ a (m + n) (by omega) (iterSuspEquiv S σ n m hm x)
    change cohomologyCast _ (σ.susp ((m + d) + n) _ _) =
      α.act d a ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x))
    rw [← hs, ← ih, susp_cast _ (by omega), cast_trans]

/-! ### Vanishing of `A_{10} · u` and domain check on spaces with vanishing odd cohomology -/

private lemma odd_eq_zero {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    {n : ℕ} (hn : n % 2 = 1) (x : SingCohomology X n) : x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  exact @Subsingleton.elim _ (hodd k) x 0

private lemma sq_two_sq_two_eq_zero {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) :
    S.sq 2 4 (S.sq 2 2 u) = 0 := by
  have had := hS.sq_adem (a := 2) (b := 2) (by omega) (by omega) 2 u
  rw [had]
  simp only [show (2 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have h1 : S.sq 1 2 u = 0 := odd_eq_zero hodd (by omega) (S.sq 1 2 u)
  simp [h1]

private lemma sq_two_sq_four_sq_two_eq_zero {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) :
    S.sq 2 8 (S.sq 4 4 (S.sq 2 2 u)) = 0 := by
  have had := hS.sq_adem (a := 2) (b := 4) (by omega) (by omega) 4 (S.sq 2 2 u)
  rw [had]
  simp only [show (2 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have h1 : S.sq 1 4 (S.sq 2 2 u) = 0 := odd_eq_zero hodd (by omega) (S.sq 1 4 (S.sq 2 2 u))
  have h6 : S.sq 6 4 (S.sq 0 4 (S.sq 2 2 u)) = 0 := hS.sq_instability 6 _ (by omega)
  simp [h1, h6]

private lemma sq_four_sq_four_sq_two_eq_zero {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) :
    S.sq 4 8 (S.sq 4 4 (S.sq 2 2 u)) = 0 := by
  have had := hS.sq_adem (a := 4) (b := 4) (by omega) (by omega) 4 (S.sq 2 2 u)
  rw [had]
  simp only [show (4 : ℕ) / 2 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have h1 : S.sq 1 4 (S.sq 2 2 u) = 0 := odd_eq_zero hodd (by omega) (S.sq 1 4 (S.sq 2 2 u))
  have h2 : S.sq 2 4 (S.sq 2 2 u) = 0 := sq_two_sq_two_eq_zero hS hodd u
  simp [h1, h2]

private lemma sq_six_sq_four_sq_two_eq_zero {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) :
    S.sq 6 8 (S.sq 4 4 (S.sq 2 2 u)) = 0 := by
  have had := hS.sq_adem (a := 6) (b := 4) (by omega) (by omega) 4 (S.sq 2 2 u)
  rw [had]
  simp only [show (6 : ℕ) / 2 + 1 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have h1 : S.sq 1 4 (S.sq 2 2 u) = 0 := odd_eq_zero hodd (by omega) (S.sq 1 4 (S.sq 2 2 u))
  have h2 : S.sq 2 4 (S.sq 2 2 u) = 0 := sq_two_sq_two_eq_zero hS hodd u
  have h3 : S.sq 3 4 (S.sq 2 2 u) = 0 := odd_eq_zero hodd (by omega) (S.sq 3 4 (S.sq 2 2 u))
  simp [h1, h2, h3, Nat.choose]

private lemma inDomain_sq4_sq2 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (d₂ : StdCycle S α 2)
    {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) :
    InDomain S d₂.J 8 (S.sq 4 4 (S.sq 2 2 u)) := by
  intro r hr
  have hJ : d₂.J = 2 := d₂.hJk
  rw [hJ] at hr
  interval_cases r
  · exact odd_eq_zero hodd (by omega) (S.sq (2 ^ 0) 8 (S.sq 4 4 (S.sq 2 2 u)))
  · exact sq_two_sq_four_sq_two_eq_zero hS hodd u
  · exact sq_four_sq_four_sq_two_eq_zero hS hodd u

private lemma sqMonomial_act_le_12 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) :
    ∀ (I : List ℕ), 2 + I.sum ≤ 12 →
      let y := α.act I.sum ⟨sqMonomial I, Submodule.subset_span ⟨I, rfl, rfl⟩⟩ 2 u
      y = 0 ∨
      (∃ h : 2 + I.sum = 2, cohomologyCast h y = u) ∨
      (∃ h : 2 + I.sum = 4, cohomologyCast h y = S.sq 2 2 u) ∨
      (∃ h : 2 + I.sum = 8, cohomologyCast h y = S.sq 4 4 (S.sq 2 2 u))
  | [], _ => by
    right; left
    refine ⟨rfl, ?_⟩
    have h1 : (⟨sqMonomial [], Submodule.subset_span ⟨[], rfl, rfl⟩⟩ :
        ↥(steenrodDegreePiece 0)) =
        ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by
      ext; simp [sqMonomial, HopfInvariantOne.Specs.SteenrodAlgebra.sq_zero]
    simp only [List.sum_nil]
    rw [h1, hα.act_sq, hS.sq_zero]
    exact cast_self _ u
  | k :: J, hle => by
    have hJle : 2 + J.sum ≤ 12 := by simp at hle; omega
    have ih := sqMonomial_act_le_12 hS hα hodd u J hJle
    have hJmem : sqMonomial J ∈ steenrodDegreePiece J.sum :=
      Submodule.subset_span ⟨J, rfl, rfl⟩
    have hcons : sqMonomial (k :: J) =
        HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial J := by
      simp [sqMonomial]
    have hmul : cohomologyCast (by simp; omega : 2 + (k :: J).sum = (2 + J.sum) + k)
        (α.act (k :: J).sum ⟨sqMonomial (k :: J), Submodule.subset_span ⟨k :: J, rfl, rfl⟩⟩ 2 u) =
        S.sq k (2 + J.sum) (α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u) := by
      have heq : (⟨sqMonomial (k :: J), Submodule.subset_span ⟨k :: J, rfl, rfl⟩⟩ :
          ↥(steenrodDegreePiece (k + J.sum))) =
          ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial J,
            steenrodDegreePiece_mul_mem (sq_mem_degreePiece k) hJmem⟩ := by
        ext; exact hcons
      change cohomologyCast _ (α.act (k + J.sum) ⟨sqMonomial (k :: J), _⟩ 2 u) = _
      rw [heq, hα.act_mul k J.sum ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
        ⟨sqMonomial J, hJmem⟩ 2 u _, hα.act_sq]
    have hstep_zero : S.sq k (2 + J.sum) (α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u) = 0 →
        α.act (k :: J).sum ⟨sqMonomial (k :: J), Submodule.subset_span ⟨k :: J, rfl, rfl⟩⟩ 2 u = 0 := by
      intro hz
      apply (cohomologyCast (by simp; omega : 2 + (k :: J).sum = (2 + J.sum) + k)).injective
      rw [hmul, hz, map_zero]
    rcases ih with hz | ⟨h2, hu2⟩ | ⟨h4, hu4⟩ | ⟨h8, hu8⟩
    · left; exact hstep_zero (by rw [hz, map_zero])
    · have hk : k ≤ 10 := by simp at hle; omega
      have hinner : α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u = cohomologyCast h2.symm u := by
        apply (cohomologyCast h2).injective
        rw [hu2, cast_trans, cast_self]
      have hsq : S.sq k (2 + J.sum) (α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u) =
          cohomologyCast (by omega : 2 + k = (2 + J.sum) + k) (S.sq k 2 u) := by
        rw [hinner, sq_cast]
      interval_cases k
      · right; left; refine ⟨by simp; omega, ?_⟩
        rw [← cast_trans (by simp : 2 + (0 :: J).sum = (2 + J.sum) + 0)
            (by omega : (2 + J.sum) + 0 = 2), hmul, hsq, hS.sq_zero]
        simp only [cast_trans]
        exact cast_self _ u
      · left; exact hstep_zero (by rw [hsq, odd_eq_zero hodd (by omega) (S.sq 1 2 u), map_zero])
      · right; right; left; refine ⟨by simp; omega, ?_⟩
        rw [← cast_trans (by simp; omega : 2 + (2 :: J).sum = (2 + J.sum) + 2)
            (by omega : (2 + J.sum) + 2 = 4), hmul, hsq]
        simp only [cast_trans]
        exact cast_self _ (S.sq 2 2 u)
      all_goals (left; exact hstep_zero (by rw [hsq, hS.sq_instability _ _ (by omega), map_zero]))
    · have hk : k ≤ 8 := by simp at hle; omega
      have hinner : α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u = cohomologyCast h4.symm (S.sq 2 2 u) := by
        apply (cohomologyCast h4).injective
        rw [hu4, cast_trans, cast_self]
      have hsq : S.sq k (2 + J.sum) (α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u) =
          cohomologyCast (by omega : 4 + k = (2 + J.sum) + k) (S.sq k 4 (S.sq 2 2 u)) := by
        rw [hinner, sq_cast]
      interval_cases k
      · right; right; left; refine ⟨by simp; omega, ?_⟩
        rw [← cast_trans (by simp : 2 + (0 :: J).sum = (2 + J.sum) + 0)
            (by omega : (2 + J.sum) + 0 = 4), hmul, hsq, hS.sq_zero]
        simp only [cast_trans]
        exact cast_self _ (S.sq 2 2 u)
      · left; exact hstep_zero (by rw [hsq, odd_eq_zero hodd (by omega) (S.sq 1 4 (S.sq 2 2 u)), map_zero])
      · left; exact hstep_zero (by rw [hsq, sq_two_sq_two_eq_zero hS hodd u, map_zero])
      · left; exact hstep_zero (by rw [hsq, odd_eq_zero hodd (by omega) (S.sq 3 4 (S.sq 2 2 u)), map_zero])
      · right; right; right; refine ⟨by simp; omega, ?_⟩
        rw [← cast_trans (by simp; omega : 2 + (4 :: J).sum = (2 + J.sum) + 4)
            (by omega : (2 + J.sum) + 4 = 8), hmul, hsq]
        simp only [cast_trans]
        exact cast_self _ (S.sq 4 4 (S.sq 2 2 u))
      all_goals (left; exact hstep_zero (by rw [hsq, hS.sq_instability _ _ (by omega), map_zero]))
    · have hk : k ≤ 4 := by simp at hle; omega
      have hinner : α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u =
          cohomologyCast h8.symm (S.sq 4 4 (S.sq 2 2 u)) := by
        apply (cohomologyCast h8).injective
        rw [hu8, cast_trans, cast_self]
      have hsq : S.sq k (2 + J.sum) (α.act J.sum ⟨sqMonomial J, hJmem⟩ 2 u) =
          cohomologyCast (by omega : 8 + k = (2 + J.sum) + k)
            (S.sq k 8 (S.sq 4 4 (S.sq 2 2 u))) := by
        rw [hinner, sq_cast]
      interval_cases k
      · right; right; right; refine ⟨by simp; omega, ?_⟩
        rw [← cast_trans (by simp : 2 + (0 :: J).sum = (2 + J.sum) + 0)
            (by omega : (2 + J.sum) + 0 = 8), hmul, hsq, hS.sq_zero]
        simp only [cast_trans]
        exact cast_self _ (S.sq 4 4 (S.sq 2 2 u))
      · left; exact hstep_zero (by rw [hsq, odd_eq_zero hodd (by omega) (S.sq 1 8 (S.sq 4 4 (S.sq 2 2 u))), map_zero])
      · left; exact hstep_zero (by rw [hsq, sq_two_sq_four_sq_two_eq_zero hS hodd u, map_zero])
      · left; exact hstep_zero (by rw [hsq, odd_eq_zero hodd (by omega) (S.sq 3 8 (S.sq 4 4 (S.sq 2 2 u))), map_zero])
      · left; exact hstep_zero (by rw [hsq, sq_four_sq_four_sq_two_eq_zero hS hodd u, map_zero])

private lemma act_degreePiece_ten_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X]
    (hodd : ∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1)))
    (u : SingCohomology X 2) (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 10) :
    α.act 10 ⟨c, hc⟩ 2 u = 0 := by
  have hgen : ∀ (d : ℕ) (hd : d = 10) (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece d),
      α.act d ⟨c, hc⟩ 2 u = 0 := by
    intro d hd c hc
    refine Submodule.span_induction (p := fun c hc => α.act d ⟨c, hc⟩ 2 u = 0) ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨I, hI, rfl⟩
      subst hI
      have h := sqMonomial_act_le_12 hS hα hodd u I (by omega)
      rcases h with hz | ⟨h2, _⟩ | ⟨h4, _⟩ | ⟨h8, _⟩
      · exact hz
      · omega
      · omega
      · omega
    · exact act_zero_elem hα d 2 u
    · intro a b ha hb iha ihb
      change α.act d (⟨a, ha⟩ + ⟨b, hb⟩) 2 u = 0
      rw [hα.act_add, iha, ihb, add_zero]
    · intro r a ha iha
      change α.act d (r • ⟨a, ha⟩) 2 u = 0
      rw [act_smul_elem hα, iha, smul_zero]
  exact hgen 10 rfl c hc

/-! ### Indeterminacy transport under suspension and counit -/

private lemma susp_mem_indet {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + (N - 1))} (hy : y ∈ indeterminacy S α z N hN m) :
    cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
        (σ.susp (m + (N - 1)) (by omega) y) ∈
      indeterminacy S α z N hN (m + 1) := by
  refine Submodule.span_induction (p := fun y _ =>
      cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) y) ∈
        indeterminacy S α z N hN (m + 1)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, hr, w, rfl⟩
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hmem : coefActLow S α z N hN (m + 1) r hr
        (cohomologyCast (by omega : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1)
          (σ.susp (m + 2 ^ r - 1) (by omega) w)) ∈
        indeterminacy S α z N hN (m + 1) :=
      Submodule.subset_span ⟨r, hr, _, rfl⟩
    have heq : cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) (coefActLow S α z N hN m r hr w)) =
        coefActLow S α z N hN (m + 1) r hr
          (cohomologyCast (by omega : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1)
            (σ.susp (m + 2 ^ r - 1) (by omega) w)) := by
      simp only [coefActLow]
      rw [act_cast, ← susp_act hα hσ ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) (by omega) w,
        susp_cast _ (by omega), cast_trans, cast_trans, cast_trans]
    rw [heq]
    exact hmem
  · simp
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add, map_add]; exact Submodule.add_mem _ hx₁ hx₂
  · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

private lemma mem_indet_of_susp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + (N - 1))}
    (hy : cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
        (σ.susp (m + (N - 1)) (by omega) y) ∈ indeterminacy S α z N hN (m + 1)) :
    y ∈ indeterminacy S α z N hN m := by
  have hex : ∃ y' ∈ indeterminacy S α z N hN m,
      cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) y') =
        cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) y) := by
    refine Submodule.span_induction (p := fun u _ =>
        ∃ y' ∈ indeterminacy S α z N hN m,
          cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
              (σ.susp (m + (N - 1)) (by omega) y') = u) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r, hr, w, rfl⟩
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      let v := (σ.susp (m + 2 ^ r - 1) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + 2 ^ r - 1 = (m + 2 ^ r - 1) + 1) w)
      refine ⟨coefActLow S α z N hN m r hr v, Submodule.subset_span ⟨r, hr, v, rfl⟩, ?_⟩
      simp only [coefActLow]
      rw [susp_cast _ (by omega), cast_trans]
      have hsa := susp_act hα hσ ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) (by omega) v
      have hv : σ.susp (m + 2 ^ r - 1) (by omega) v =
          cohomologyCast (by omega : (m + 1) + 2 ^ r - 1 = (m + 2 ^ r - 1) + 1) w :=
        LinearEquiv.apply_symm_apply _ _
      rw [hv] at hsa
      rw [← cast_trans (by omega : ((m + 2 ^ r - 1) + (N - 2 ^ r)) + 1 =
          ((m + 2 ^ r - 1) + 1) + (N - 2 ^ r))
          (by omega : ((m + 2 ^ r - 1) + 1) + (N - 2 ^ r) = (m + 1) + (N - 1)),
        hsa, act_cast, cast_trans]
    · exact ⟨0, Submodule.zero_mem _, by simp⟩
    · rintro u₁ u₂ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, map_add, h₁, h₂]⟩
    · rintro c u _ ⟨y', hy', h'⟩
      exact ⟨c • y', Submodule.smul_mem _ c hy', by rw [map_smul, map_smul, h']⟩
  obtain ⟨y', hy', heq⟩ := hex
  have h1 := (cohomologyCast _).injective heq
  have h2 := (σ.susp (m + (N - 1)) (by omega)).injective h1
  rwa [← h2]

private lemma susp_mem_indetPsi {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + 4)} (hy : y ∈ indeterminacyPsi S m) :
    cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) y) ∈
      indeterminacyPsi S (m + 1) := by
  let L :=
    ((σ.susp (X := X) (m + 4) (by omega)).trans
      (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4))).toLinearMap
  have hle : indeterminacyPsi S m ≤ Submodule.comap L (indeterminacyPsi S (m + 1)) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    change L _ ∈ indeterminacyPsi S (m + 1)
    refine Submodule.mem_iSup_of_mem i
      ⟨cohomologyCast (by omega : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1)
        (σ.susp (m + psiDeg i - 1) (by omega) w), ?_⟩
    simp only [L, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [sq_cast, ← hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) (by omega) w,
      susp_cast _ (by omega), cast_trans, cast_trans, cast_trans]
  exact hle hy

private lemma mem_indetPsi_of_susp {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + 4)}
    (hy : cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) y) ∈ indeterminacyPsi S (m + 1)) :
    y ∈ indeterminacyPsi S m := by
  let L :=
    ((σ.susp (X := X) (m + 4) (by omega)).trans
      (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4))).toLinearMap
  have hle : indeterminacyPsi S (m + 1) ≤ Submodule.map L (indeterminacyPsi S m) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    let v := (σ.susp (m + psiDeg i - 1) (by omega)).symm
      (cohomologyCast (by omega : (m + 1) + psiDeg i - 1 = (m + psiDeg i - 1) + 1) w)
    refine ⟨cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
        (S.sq (psiCoefDeg i) (m + psiDeg i - 1) v),
      Submodule.mem_iSup_of_mem i ⟨v, rfl⟩, ?_⟩
    simp only [L, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [susp_cast _ (by omega), cast_trans]
    have hss := hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) (by omega) v
    have hv : σ.susp (m + psiDeg i - 1) (by omega) v =
        cohomologyCast (by omega : (m + 1) + psiDeg i - 1 = (m + psiDeg i - 1) + 1) w :=
      LinearEquiv.apply_symm_apply _ _
    rw [hv] at hss
    rw [← cast_trans (by omega : ((m + psiDeg i - 1) + psiCoefDeg i) + 1 =
        ((m + psiDeg i - 1) + 1) + psiCoefDeg i)
        (by omega : ((m + psiDeg i - 1) + 1) + psiCoefDeg i = (m + 1) + 4),
      hss, sq_cast, cast_trans]
  obtain ⟨y', hy', heq⟩ := hle hy
  simp only [L, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] at heq
  have h1 := (cohomologyCast _).injective heq
  have h2 := (σ.susp (m + 4) (by omega)).injective h1
  rwa [← h2]

private lemma iterSusp_u2_stable {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {d₂ : StdCycle S α 2} (u₂ : UniversalCosetOpK2 S α σ ι d₂) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
      (x : SingCohomology X m), InDomain S d₂.J m x →
      cohomologyCast (by omega : (m + (d₂.N - 1)) + n = (m + n) + (d₂.N - 1))
          (iterSuspEquiv S σ n (m + (d₂.N - 1)) (by omega) (u₂.op.val m x)) -
        u₂.op.val (m + n) (iterSuspEquiv S σ n m hm x) ∈
      indeterminacy S α d₂.z d₂.N d₂.hN (m + n)
  | 0, _, _, m, _, x, _ => by
    change cohomologyCast (rfl : m + (d₂.N - 1) = m + (d₂.N - 1)) (u₂.op.val m x) -
      u₂.op.val m x ∈ indeterminacy S α d₂.z d₂.N d₂.hN m
    rw [cast_self, sub_self]
    exact Submodule.zero_mem _
  | n + 1, X, _, m, hm, x, hx => by
    have ih := iterSusp_u2_stable hα hσ u₂ n m hm x hx
    have hdom : InDomain S d₂.J (m + n) (iterSuspEquiv S σ n m hm x) := by
      intro r hr
      rw [← iterSuspEquiv_sq hσ n (2 ^ r) m hm x, hx r hr, map_zero, map_zero]
    have hst := u₂.op.stable (m + n) (by omega) (iterSuspEquiv S σ n m hm x) hdom
    have hih_susp := susp_mem_indet hα hσ (m := m + n) (by omega) ih
    have hadd := Submodule.add_mem (indeterminacy S α d₂.z d₂.N d₂.hN ((m + n) + 1)) hih_susp hst
    have heq : cohomologyCast (by omega : (m + (d₂.N - 1)) + (n + 1) = (m + (n + 1)) + (d₂.N - 1))
          (iterSuspEquiv S σ (n + 1) (m + (d₂.N - 1)) (by omega) (u₂.op.val m x)) -
        u₂.op.val (m + (n + 1)) (iterSuspEquiv S σ (n + 1) m hm x) =
      cohomologyCast (by omega : ((m + n) + (d₂.N - 1)) + 1 = ((m + n) + 1) + (d₂.N - 1))
          (σ.susp ((m + n) + (d₂.N - 1)) (by omega)
            (cohomologyCast (by omega : (m + (d₂.N - 1)) + n = (m + n) + (d₂.N - 1))
              (iterSuspEquiv S σ n (m + (d₂.N - 1)) (by omega) (u₂.op.val m x)) -
            u₂.op.val (m + n) (iterSuspEquiv S σ n m hm x))) +
      (cohomologyCast (by omega : ((m + n) + (d₂.N - 1)) + 1 = ((m + n) + 1) + (d₂.N - 1))
          (σ.susp ((m + n) + (d₂.N - 1)) (by omega) (u₂.op.val (m + n) (iterSuspEquiv S σ n m hm x))) -
        u₂.op.val ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x))) := by
      simp only [iterSuspEquiv, LinearEquiv.trans_apply, map_sub]
      rw [susp_cast _ (by omega), cast_trans]
      exact abel_add_sub_cancel _ _ _
    change _ ∈ indeterminacy S α d₂.z d₂.N d₂.hN ((m + n) + 1)
    rw [heq]
    exact hadd

private lemma iterSusp_psi_stable {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {ι : EMFundClasses} (ψ : UniversalPsiOp S σ ι) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
      (x : SingCohomology X m), InDomainPsi S m x →
      ψ.val (m + n) (iterSuspEquiv S σ n m hm x) -
        cohomologyCast (by omega : (m + 4) + n = (m + n) + 4)
          (iterSuspEquiv S σ n (m + 4) (by omega) (ψ.val m x)) ∈
      indeterminacyPsi S (m + n)
  | 0, _, _, m, _, x, _ => by
    change ψ.val m x - cohomologyCast (rfl : m + 4 = m + 4) (ψ.val m x) ∈ indeterminacyPsi S m
    rw [cast_self, sub_self]
    exact Submodule.zero_mem _
  | n + 1, X, _, m, hm, x, hx => by
    have ih := iterSusp_psi_stable hσ ψ n m hm x hx
    have hdom : InDomainPsi S (m + n) (iterSuspEquiv S σ n m hm x) := by
      intro i
      rw [← iterSuspEquiv_sq hσ n (psiDeg i) m hm x, hx i, map_zero, map_zero]
    have hst := ψ.stable (m + n) (by omega) (iterSuspEquiv S σ n m hm x) hdom
    have hih_susp := susp_mem_indetPsi hσ (m := m + n) (by omega) ih
    have hadd := Submodule.add_mem (indeterminacyPsi S ((m + n) + 1)) hst hih_susp
    have heq : ψ.val ((m + n) + 1) (iterSuspEquiv S σ (n + 1) m hm x) -
        cohomologyCast (by omega : (m + 4) + (n + 1) = ((m + n) + 1) + 4)
          (iterSuspEquiv S σ (n + 1) (m + 4) (by omega) (ψ.val m x)) =
      (ψ.val ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x)) -
        cohomologyCast (by omega : ((m + n) + 4) + 1 = ((m + n) + 1) + 4)
          (σ.susp ((m + n) + 4) (by omega) (ψ.val (m + n) (iterSuspEquiv S σ n m hm x)))) +
      cohomologyCast (by omega : ((m + n) + 4) + 1 = ((m + n) + 1) + 4)
          (σ.susp ((m + n) + 4) (by omega)
            (ψ.val (m + n) (iterSuspEquiv S σ n m hm x) -
              cohomologyCast (by omega : (m + 4) + n = (m + n) + 4)
                (iterSuspEquiv S σ n (m + 4) (by omega) (ψ.val m x)))) := by
      simp only [iterSuspEquiv, LinearEquiv.trans_apply, map_sub]
      rw [susp_cast (by omega : (m + 4) + n = (m + n) + 4) (by omega), cast_trans]
      exact abel_add_sub_cancel _ _ _
    change ψ.val ((m + n) + 1) (iterSuspEquiv S σ (n + 1) m hm x) -
        cohomologyCast (by omega : (m + 4) + (n + 1) = ((m + n) + 1) + 4)
          (iterSuspEquiv S σ (n + 1) (m + 4) (by omega) (ψ.val m x)) ∈
      indeterminacyPsi S ((m + n) + 1)
    rw [heq]
    exact hadd

private lemma iterSusp_mem_indet {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
      {y : SingCohomology X (m + (N - 1))},
      cohomologyCast (by omega : (m + (N - 1)) + n = (m + n) + (N - 1))
          (iterSuspEquiv S σ n (m + (N - 1)) (by omega) y) ∈
        indeterminacy S α z N hN (m + n) →
      y ∈ indeterminacy S α z N hN m
  | 0, _, _, m, _, y, hy => by
    change cohomologyCast (rfl : m + (N - 1) = m + (N - 1)) y ∈ indeterminacy S α z N hN m at hy
    rwa [cast_self] at hy
  | n + 1, X, _, m, hm, y, hy => by
    apply iterSusp_mem_indet hα hσ n hm
    apply mem_indet_of_susp hα hσ (m := m + n) (by omega)
    have heq : cohomologyCast (by omega : ((m + n) + (N - 1)) + 1 = ((m + n) + 1) + (N - 1))
        (σ.susp ((m + n) + (N - 1)) (by omega)
          (cohomologyCast (by omega : (m + (N - 1)) + n = (m + n) + (N - 1))
            (iterSuspEquiv S σ n (m + (N - 1)) (by omega) y))) =
      cohomologyCast (by omega : (m + (N - 1)) + (n + 1) = ((m + n) + 1) + (N - 1))
        (iterSuspEquiv S σ (n + 1) (m + (N - 1)) (by omega) y) := by
      simp only [iterSuspEquiv, LinearEquiv.trans_apply]
      rw [susp_cast (by omega : (m + (N - 1)) + n = (m + n) + (N - 1)) (by omega), cast_trans]
      rfl
    rw [heq]
    exact hy

private lemma iterSusp_cast_step {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (n : ℕ) {X : Type} [TopologicalSpace X] {m k : ℕ} (hm : 1 ≤ m)
    (y : SingCohomology X (m + k)) :
    cohomologyCast (by omega : ((m + n) + k) + 1 = ((m + n) + 1) + k)
      (σ.susp ((m + n) + k) (by omega)
        (cohomologyCast (by omega : (m + k) + n = (m + n) + k)
          (iterSuspEquiv S σ n (m + k) (by omega) y))) =
    cohomologyCast (by omega : (m + k) + (n + 1) = (m + (n + 1)) + k)
      (iterSuspEquiv S σ (n + 1) (m + k) (by omega) y) := by
  simp only [iterSuspEquiv, LinearEquiv.trans_apply]
  rw [susp_cast (by omega : (m + k) + n = (m + n) + k) (by omega)]
  exact cast_trans _ _ _

private lemma iterSusp_mem_submod {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (F : ∀ {Y : Type} [TopologicalSpace Y] (k : ℕ), Submodule (ZMod 2) (SingCohomology Y (k + 4)))
    (hstep : ∀ {Y : Type} [TopologicalSpace Y] {k : ℕ} (_ : 1 ≤ k) {y : SingCohomology Y (k + 4)},
      cohomologyCast (by omega : (k + 4) + 1 = (k + 1) + 4) (σ.susp (k + 4) (by omega) y) ∈ F (k + 1) →
      y ∈ F k) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
      {y : SingCohomology X (m + 4)},
      cohomologyCast (by omega : (m + 4) + n = (m + n) + 4)
          (iterSuspEquiv S σ n (m + 4) (by omega) y) ∈ F (m + n) →
      y ∈ F m
  | 0, _, _, m, _, y, hy => by
    change cohomologyCast (rfl : m + 4 = m + 4) y ∈ F m at hy
    rwa [cast_self] at hy
  | n + 1, X, _, m, hm, y, hy => by
    apply iterSusp_mem_submod F hstep n hm
    apply hstep (k := m + n) (by omega)
    rw [iterSusp_cast_step n hm y]
    exact hy

private lemma iterSusp_mem_indetPsi {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (n : ℕ) {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + 4)}
    (hy : cohomologyCast (by omega : (m + 4) + n = (m + n) + 4)
        (iterSuspEquiv S σ n (m + 4) (by omega) y) ∈ indeterminacyPsi S (m + n)) :
    y ∈ indeterminacyPsi S m :=
  iterSusp_mem_submod (fun k => indeterminacyPsi S k) (fun hk => mem_indetPsi_of_susp hσ hk) n hm hy

private lemma cohomologyMap_mem_indetPsi {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m : ℕ} {y : SingCohomology Y (m + 4)} (hy : y ∈ indeterminacyPsi S m) :
    cohomologyMap f (m + 4) y ∈ indeterminacyPsi S m := by
  have hle : indeterminacyPsi S m ≤
      Submodule.comap (cohomologyMap f (m + 4)) (indeterminacyPsi S m) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    change cohomologyMap f (m + 4) _ ∈ indeterminacyPsi S m
    refine Submodule.mem_iSup_of_mem i ⟨cohomologyMap f (m + psiDeg i - 1) w, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [cast_cohomologyMap, hS.natural]
  exact hle hy

private lemma mem_indetPsi_of_counit {S : SteenrodSquareOperations}
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X] {m : ℕ}
    {y : SingCohomology X (m + 4)}
    (hy : cohomologyMap (geomRealCounit X) (m + 4) y ∈ indeterminacyPsi S m) :
    y ∈ indeterminacyPsi S m := by
  have hle : indeterminacyPsi S m ≤
      Submodule.map (cohomologyMap (geomRealCounit X) (m + 4)) (indeterminacyPsi S m) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (counit_cohomology_bijective X (m + psiDeg i - 1)).2 w
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    refine ⟨cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
        (S.sq (psiCoefDeg i) (m + psiDeg i - 1) v),
      Submodule.mem_iSup_of_mem i ⟨v, rfl⟩, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [cast_cohomologyMap, hS.natural]
  obtain ⟨y', hy', heq⟩ := hle hy
  rwa [← (counit_cohomology_bijective X (m + 4)).1 heq]

set_option maxHeartbeats 600000 in
private lemma step1_incl_D_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (d₂ : StdCycle S α 2) (hN5 : d₂.N = 5)
    (hm14 : 1 ≤ 14) (hm20 : 1 ≤ 20)
    (u₂ : UniversalCosetOpK2 S α σ ι d₂)
    (ψ : UniversalPsiOp S σ ι)
    (b₀ b₁ b₂ : SteenrodAlgebra)
    (hb₀ : b₀ ∈ steenrodDegreePiece 9)
    (hb₁ : b₁ ∈ steenrodDegreePiece 7)
    (hb₂ : b₂ ∈ steenrodDegreePiece 1)
    (hdecomp : ∀ i : Fin 3,
      rho42 d₂.z i =
        HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * psiZ i +
        b₀ * psiCycle0 i + b₁ * psiCycle1 i + b₂ * psiCycle2 i)
    (f : C(HomotopyFiber (ψ.univ 14 hm14).kMap
          ((ψ.univ 14 hm14).kMap (emBasepoint 14)),
        HomotopyFiber (u₂.univ 20 hm20).kMap
          ((u₂.univ 20 hm20).kMap (emBasepoint 20))))
    (hf_fiber :
      cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
        (cohomologyMap (homotopyFiberIncl (ψ.univ 14 hm14).kMap (emBasepoint 14))
          (20 + (d₂.N - 1))
          (cohomologyMap f (20 + (d₂.N - 1)) (u₂.univ 20 hm20).φ)) =
      ∑ i : Fin 3,
        cohomologyCast
          (by have := psiDeg_pos i; have := psiDeg_le i; omega :
            (14 + psiDeg i - 1) + (11 - psiDeg i) = 24)
          (α.act (11 - psiDeg i) ⟨rho42 d₂.z i, rho42_deg d₂ i⟩ (14 + psiDeg i - 1)
            (psiLoopClass S σ ι 14 hm14
              ((ψ.univ 14 hm14).kMap (emBasepoint 14)) i)))
    (θ₀ : SingCohomology (HomotopyFiber (ψ.univ 14 hm14).kMap
        ((ψ.univ 14 hm14).kMap (emBasepoint 14))) 15)
    (hθ₀ : cohomologyMap (homotopyFiberIncl (ψ.univ 14 hm14).kMap (emBasepoint 14)) 15 θ₀ =
      cohomologyCast deg_psi0
        (S.sq 1 (14 + psiDeg 0 - 1)
          (psiLoopClass S σ ι 14 hm14
            ((ψ.univ 14 hm14).kMap (emBasepoint 14)) 0)))
    (θ₁ : SingCohomology (HomotopyFiber (ψ.univ 14 hm14).kMap
        ((ψ.univ 14 hm14).kMap (emBasepoint 14))) 17)
    (hθ₁ : cohomologyMap (homotopyFiberIncl (ψ.univ 14 hm14).kMap (emBasepoint 14)) 17 θ₁ =
      cohomologyCast deg_psi1
        (S.sq 1 (14 + psiDeg 1 - 1)
          (psiLoopClass S σ ι 14 hm14
            ((ψ.univ 14 hm14).kMap (emBasepoint 14)) 1)))
    (θ₂ : SingCohomology (HomotopyFiber (ψ.univ 14 hm14).kMap
        ((ψ.univ 14 hm14).kMap (emBasepoint 14))) 23)
    (hθ₂ : cohomologyMap (homotopyFiberIncl (ψ.univ 14 hm14).kMap (emBasepoint 14)) 23 θ₂ =
      cohomologyCast deg_psi1_7
        (S.sq 7 (14 + psiDeg 1 - 1)
          (psiLoopClass S σ ι 14 hm14
            ((ψ.univ 14 hm14).kMap (emBasepoint 14)) 1)) +
      cohomologyCast deg_psi2_6
        (S.sq 6 (14 + psiDeg 2 - 1)
          (psiLoopClass S σ ι 14 hm14
            ((ψ.univ 14 hm14).kMap (emBasepoint 14)) 2))) :
    let U := ψ.univ 14 hm14
    let incl := homotopyFiberIncl U.kMap (emBasepoint 14)
    cohomologyMap incl 24
      (cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
          (cohomologyMap f (20 + (d₂.N - 1)) (u₂.univ 20 hm20).φ) -
        cohomologyCast (by omega : (14 + 4) + 6 = 24) (S.sq 6 (14 + 4) U.φ) -
        cohomologyCast (by omega : 15 + 9 = 24) (α.act 9 ⟨b₀, hb₀⟩ 15 θ₀) -
        cohomologyCast (by omega : 17 + 7 = 24) (α.act 7 ⟨b₁, hb₁⟩ 17 θ₁) -
        cohomologyCast (by omega : 23 + 1 = 24) (α.act 1 ⟨b₂, hb₂⟩ 23 θ₂)) = 0 := by
  let U := ψ.univ 14 hm14
  let incl := homotopyFiberIncl U.kMap (emBasepoint 14)
  let v := psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14))
  dsimp only [U, incl]
  rw [map_sub, map_sub, map_sub, map_sub,
    cast_cohomologyMap, cast_cohomologyMap, cast_cohomologyMap,
    cast_cohomologyMap, cast_cohomologyMap]
  rw [hf_fiber]
  have hsq6_incl : cohomologyCast (by omega : (14 + 4) + 6 = 24)
      (cohomologyMap incl ((14 + 4) + 6) (S.sq 6 (14 + 4) U.φ)) =
    ∑ i : Fin 3,
      cohomologyCast
        (by have := psiDeg_pos i; have := psiDeg_le i; omega :
          (14 + psiDeg i - 1) + (11 - psiDeg i) = 24)
        (α.act (11 - psiDeg i)
          ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * psiZ i, by
            have hdeg : psiZ i ∈ steenrodDegreePiece (psiCoefDeg i) := by
              fin_cases i <;> exact sq_mem_degreePiece _
            have hm := steenrodDegreePiece_mul_mem (sq_mem_degreePiece 6) hdeg
            have hsum := psiDeg_add_psiCoefDeg i
            have hle := psiDeg_le i
            rwa [show 6 + psiCoefDeg i = 11 - psiDeg i by omega] at hm⟩
          (14 + psiDeg i - 1) (v i)) := by
    rw [← hS.natural, U.hφ_fiber, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos := psiDeg_pos i
    have hle := psiDeg_le i
    have hsum := psiDeg_add_psiCoefDeg i
    have hmul := hα.act_mul 6 (psiCoefDeg i)
      ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6, sq_mem_degreePiece 6⟩
      ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq (psiCoefDeg i),
        sq_mem_degreePiece (psiCoefDeg i)⟩
      (14 + psiDeg i - 1) (v i)
      (steenrodDegreePiece_mul_mem (sq_mem_degreePiece 6) (sq_mem_degreePiece (psiCoefDeg i)))
    rw [hα.act_sq, hα.act_sq] at hmul
    rw [sq_cast, cast_trans, ← hmul, cast_trans]
    fin_cases i <;> rfl
  have hb0_incl : cohomologyCast (by omega : 15 + 9 = 24)
      (cohomologyMap incl (15 + 9) (α.act 9 ⟨b₀, hb₀⟩ 15 θ₀)) =
    ∑ i : Fin 3,
      cohomologyCast
        (by have := psiDeg_pos i; have := psiDeg_le i; omega :
          (14 + psiDeg i - 1) + (11 - psiDeg i) = 24)
        (α.act (11 - psiDeg i)
          ⟨b₀ * psiCycle0 i, by
            fin_cases i
            · have hm := steenrodDegreePiece_mul_mem hb₀ (sq_mem_degreePiece 1)
              rwa [show (9 : ℕ) + 1 = 11 - psiDeg 0 by decide] at hm
            · simp [psiCycle0]
            · simp [psiCycle0]⟩
          (14 + psiDeg i - 1) (v i)) := by
    rw [Fin.sum_univ_three]
    have h1 : α.act (11 - psiDeg 1) ⟨b₀ * psiCycle0 1, by simp [psiCycle0]⟩ (14 + psiDeg 1 - 1) (v 1) = 0 := by
      have hz : (⟨b₀ * psiCycle0 1, by simp [psiCycle0]⟩ : ↥(steenrodDegreePiece (11 - psiDeg 1))) =
          ⟨0, Submodule.zero_mem _⟩ := by ext; simp [psiCycle0]
      rw [hz, act_zero_elem hα]
    have h2 : α.act (11 - psiDeg 2) ⟨b₀ * psiCycle0 2, by simp [psiCycle0]⟩ (14 + psiDeg 2 - 1) (v 2) = 0 := by
      have hz : (⟨b₀ * psiCycle0 2, by simp [psiCycle0]⟩ : ↥(steenrodDegreePiece (11 - psiDeg 2))) =
          ⟨0, Submodule.zero_mem _⟩ := by ext; simp [psiCycle0]
      rw [hz, act_zero_elem hα]
    rw [h1, h2, map_zero, map_zero, add_zero, add_zero]
    rw [← hα.act_natural, hθ₀, act_cast, cast_trans]
    have hmul := hα.act_mul 9 1 ⟨b₀, hb₀⟩
      ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 1, sq_mem_degreePiece 1⟩
      (14 + psiDeg 0 - 1) (v 0)
      (steenrodDegreePiece_mul_mem hb₀ (sq_mem_degreePiece 1))
    rw [hα.act_sq 1 (14 + psiDeg 0 - 1) (v 0)] at hmul
    rw [← hmul, cast_trans]
    rfl
  have hb1_incl : cohomologyCast (by omega : 17 + 7 = 24)
      (cohomologyMap incl (17 + 7) (α.act 7 ⟨b₁, hb₁⟩ 17 θ₁)) =
    ∑ i : Fin 3,
      cohomologyCast
        (by have := psiDeg_pos i; have := psiDeg_le i; omega :
          (14 + psiDeg i - 1) + (11 - psiDeg i) = 24)
        (α.act (11 - psiDeg i)
          ⟨b₁ * psiCycle1 i, by
            fin_cases i
            · simp [psiCycle1]
            · have hm := steenrodDegreePiece_mul_mem hb₁ (sq_mem_degreePiece 1)
              rwa [show (7 : ℕ) + 1 = 11 - psiDeg 1 by decide] at hm
            · simp [psiCycle1]⟩
          (14 + psiDeg i - 1) (v i)) := by
    rw [Fin.sum_univ_three]
    have h0 : α.act (11 - psiDeg 0) ⟨b₁ * psiCycle1 0, by simp [psiCycle1]⟩ (14 + psiDeg 0 - 1) (v 0) = 0 := by
      have hz : (⟨b₁ * psiCycle1 0, by simp [psiCycle1]⟩ : ↥(steenrodDegreePiece (11 - psiDeg 0))) =
          ⟨0, Submodule.zero_mem _⟩ := by ext; simp [psiCycle1]
      rw [hz, act_zero_elem hα]
    have h2 : α.act (11 - psiDeg 2) ⟨b₁ * psiCycle1 2, by simp [psiCycle1]⟩ (14 + psiDeg 2 - 1) (v 2) = 0 := by
      have hz : (⟨b₁ * psiCycle1 2, by simp [psiCycle1]⟩ : ↥(steenrodDegreePiece (11 - psiDeg 2))) =
          ⟨0, Submodule.zero_mem _⟩ := by ext; simp [psiCycle1]
      rw [hz, act_zero_elem hα]
    rw [h0, h2, map_zero, map_zero, zero_add, add_zero]
    rw [← hα.act_natural, hθ₁, act_cast, cast_trans]
    have hmul := hα.act_mul 7 1 ⟨b₁, hb₁⟩
      ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 1, sq_mem_degreePiece 1⟩
      (14 + psiDeg 1 - 1) (v 1)
      (steenrodDegreePiece_mul_mem hb₁ (sq_mem_degreePiece 1))
    rw [hα.act_sq 1 (14 + psiDeg 1 - 1) (v 1)] at hmul
    rw [← hmul, cast_trans]
    rfl
  have hb2_incl : cohomologyCast (by omega : 23 + 1 = 24)
      (cohomologyMap incl (23 + 1) (α.act 1 ⟨b₂, hb₂⟩ 23 θ₂)) =
    ∑ i : Fin 3,
      cohomologyCast
        (by have := psiDeg_pos i; have := psiDeg_le i; omega :
          (14 + psiDeg i - 1) + (11 - psiDeg i) = 24)
        (α.act (11 - psiDeg i)
          ⟨b₂ * psiCycle2 i, by
            fin_cases i
            · simp [psiCycle2]
            · have hm := steenrodDegreePiece_mul_mem hb₂ (sq_mem_degreePiece 7)
              rwa [show (1 : ℕ) + 7 = 11 - psiDeg 1 by decide] at hm
            · have hm := steenrodDegreePiece_mul_mem hb₂ (sq_mem_degreePiece 6)
              rwa [show (1 : ℕ) + 6 = 11 - psiDeg 2 by decide] at hm⟩
          (14 + psiDeg i - 1) (v i)) := by
    rw [Fin.sum_univ_three]
    have h0 : α.act (11 - psiDeg 0) ⟨b₂ * psiCycle2 0, by simp [psiCycle2]⟩ (14 + psiDeg 0 - 1) (v 0) = 0 := by
      have hz : (⟨b₂ * psiCycle2 0, by simp [psiCycle2]⟩ : ↥(steenrodDegreePiece (11 - psiDeg 0))) =
          ⟨0, Submodule.zero_mem _⟩ := by ext; simp [psiCycle2]
      rw [hz, act_zero_elem hα]
    rw [h0, map_zero, zero_add]
    rw [← hα.act_natural, hθ₂, map_add, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [act_cast, cast_trans]
      have hmul1 := hα.act_mul 1 7 ⟨b₂, hb₂⟩
        ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, sq_mem_degreePiece 7⟩
        (14 + psiDeg 1 - 1) (v 1)
        (steenrodDegreePiece_mul_mem hb₂ (sq_mem_degreePiece 7))
      rw [hα.act_sq 7 (14 + psiDeg 1 - 1) (v 1)] at hmul1
      rw [← hmul1, cast_trans]
      rfl
    · rw [act_cast, cast_trans]
      have hmul2 := hα.act_mul 1 6 ⟨b₂, hb₂⟩
        ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6, sq_mem_degreePiece 6⟩
        (14 + psiDeg 2 - 1) (v 2)
        (steenrodDegreePiece_mul_mem hb₂ (sq_mem_degreePiece 6))
      rw [hα.act_sq 6 (14 + psiDeg 2 - 1) (v 2)] at hmul2
      rw [← hmul2, cast_trans]
      rfl
  rw [hsq6_incl, hb0_incl, hb1_incl, hb2_incl]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← map_sub, ← map_sub, ← map_sub, ← map_sub]
  suffices hterm :
      α.act (11 - psiDeg i) ⟨rho42 d₂.z i, rho42_deg d₂ i⟩ (14 + psiDeg i - 1) (v i) =
      α.act (11 - psiDeg i) ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * psiZ i, _⟩
        (14 + psiDeg i - 1) (v i) +
      α.act (11 - psiDeg i) ⟨b₀ * psiCycle0 i, _⟩ (14 + psiDeg i - 1) (v i) +
      α.act (11 - psiDeg i) ⟨b₁ * psiCycle1 i, _⟩ (14 + psiDeg i - 1) (v i) +
      α.act (11 - psiDeg i) ⟨b₂ * psiCycle2 i, _⟩ (14 + psiDeg i - 1) (v i) by
    rw [hterm, abel_four_sub_cancel, map_zero]
  rw [← hα.act_add, ← hα.act_add, ← hα.act_add]
  exact congrArg (fun a => α.act (11 - psiDeg i) a (14 + psiDeg i - 1) (v i))
    (Subtype.ext (hdecomp i))

set_option maxHeartbeats 800000 in
theorem lemma431StableRelation_of_split
    (hMap : Lemma431StableMap)
    (hSerre : Lemma431StableSerre)
    (hLift : Lemma431StableLift) :
    Lemma431StableRelation := by
  intro S α σ hS hα hσ ι d₂ u₂ ψ b₀ b₁ b₂ hb₀ hb₁ hb₂ hdecomp X _ hodd u hu
  have hN5 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have hN4 : d₂.N - 1 = 4 := by omega
  obtain ⟨f, hf_base, hf_fiber⟩ := hMap S α σ hS hα hσ ι d₂ u₂ ψ
  obtain ⟨⟨θ₀, hθ₀⟩, ⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩, hprim⟩ := hSerre S α σ hS hα hσ ι ψ
  let U := ψ.univ 14 (by omega)
  let incl := homotopyFiberIncl U.kMap (emBasepoint 14)
  let D : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 24 :=
    cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
      (cohomologyMap f (20 + (d₂.N - 1)) (u₂.univ 20 (by omega)).φ) -
    cohomologyCast (by omega : (14 + 4) + 6 = 24) (S.sq 6 (14 + 4) U.φ) -
    cohomologyCast (by omega : 15 + 9 = 24) (α.act 9 ⟨b₀, hb₀⟩ 15 θ₀) -
    cohomologyCast (by omega : 17 + 7 = 24) (α.act 7 ⟨b₁, hb₁⟩ 17 θ₁) -
    cohomologyCast (by omega : 23 + 1 = 24) (α.act 1 ⟨b₂, hb₂⟩ 23 θ₂)
  have hD_ker : cohomologyMap incl 24 D = 0 :=
    step1_incl_D_zero hS hα ι d₂ hN5 (by omega) (by omega) u₂ ψ b₀ b₁ b₂ hb₀ hb₁ hb₂ hdecomp f hf_fiber θ₀ hθ₀ θ₁ hθ₁ θ₂ hθ₂
  obtain ⟨c, hc, hD_eq⟩ := hprim D hD_ker
  obtain ⟨g, hg⟩ := hLift S σ hS hσ ι ψ X u hu
  let Z := GeomReal (singSimpSet (iterSusp 12 X))
  let ε := geomRealCounit (iterSusp 12 X)
  have hZ_odd : ∀ (k : ℕ) (hk : 1 ≤ 2 * k + 1) (y : SingCohomology Z ((2 * k + 1) + 12)), y = 0 := by
    intro k hk y
    obtain ⟨y₁, rfl⟩ := (counit_cohomology_bijective (iterSusp 12 X) ((2 * k + 1) + 12)).2 y
    obtain ⟨y₀, rfl⟩ := (iterSuspEquiv S σ 12 (2 * k + 1) hk).surjective y₁
    have h0 : y₀ = 0 := @Subsingleton.elim _ (hodd k) y₀ 0
    rw [h0, map_zero, map_zero]
  have hgD : cohomologyMap g 24 D = 0 := by
    rw [hD_eq, ← LinearMap.comp_apply, ← cohomologyMap_comp, cast_cohomologyMap,
      ← hα.act_natural, hg, hα.act_natural,
      ← iterSuspEquiv_act hα hσ 12 10 ⟨c, hc⟩ 2 (by omega) u,
      act_degreePiece_ten_eq_zero hS hα hodd u c hc, map_zero, map_zero, map_zero, map_zero]
  have hg_rel :
      cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
        (cohomologyMap (f.comp g) (20 + (d₂.N - 1)) (u₂.univ 20 (by omega)).φ) =
      cohomologyCast (by omega : (14 + 4) + 6 = 24)
        (S.sq 6 (14 + 4) (cohomologyMap g (14 + 4) U.φ)) := by
    have h0 := hgD
    dsimp only [D] at h0
    rw [map_sub, map_sub, map_sub, map_sub,
      cast_cohomologyMap, cast_cohomologyMap, cast_cohomologyMap,
      cast_cohomologyMap, cast_cohomologyMap,
      ← hS.natural, ← hα.act_natural, ← hα.act_natural, ← hα.act_natural] at h0
    have hθ0_z : cohomologyMap g 15 θ₀ = 0 := hZ_odd 1 (by omega) (cohomologyMap g 15 θ₀)
    have hθ1_z : cohomologyMap g 17 θ₁ = 0 := hZ_odd 2 (by omega) (cohomologyMap g 17 θ₁)
    have hθ2_z : cohomologyMap g 23 θ₂ = 0 := hZ_odd 5 (by omega) (cohomologyMap g 23 θ₂)
    rw [hθ0_z, hθ1_z, hθ2_z, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero,
      sub_zero, sub_zero, sub_zero, sub_eq_zero] at h0
    rw [cohomologyMap_comp, LinearMap.comp_apply]
    exact h0
  let w_X : SingCohomology X 8 := S.sq 4 4 (S.sq 2 2 u)
  have hw_dom : InDomain S d₂.J 8 w_X := inDomain_sq4_sq2 hS d₂ hodd u
  have hfg_base :
      cohomologyMap ((homotopyFiberProj _ _).comp (f.comp g)) 20 (ι.ι 20) =
        cohomologyMap ε 20 (iterSuspEquiv S σ 12 8 (by omega) w_X) := by
    have hcomp : (homotopyFiberProj _ _).comp (f.comp g) =
        ((homotopyFiberProj _ _).comp f).comp g := by ext _; rfl
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, hf_base,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    change cohomologyMap ((homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))).comp g) (16 + 4)
        (S.sq 4 16 (S.sq 2 14 (ι.ι 14))) =
      cohomologyMap ε (16 + 4) (iterSuspEquiv S σ 12 8 (by omega) w_X)
    rw [← hS.natural]
    change S.sq 4 16 (cohomologyMap ((homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))).comp g)
        (14 + 2) (S.sq 2 14 (ι.ι 14))) = _
    rw [← hS.natural, hg, hS.natural, hS.natural]
    congr 1
    have h1 := iterSuspEquiv_sq hσ 12 2 2 (by omega) u
    have h2 := iterSuspEquiv_sq hσ 12 4 4 (by omega) (S.sq 2 2 u)
    rw [← h1, sq_cast, ← h2, cast_trans, cast_self]
  have hu2_c :
      u₂.op.val 20 (cohomologyMap ε 20 (iterSuspEquiv S σ 12 8 (by omega) w_X)) -
        cohomologyMap (f.comp g) (20 + (d₂.N - 1)) (u₂.univ 20 (by omega)).φ ∈
      indeterminacy S α d₂.z d₂.N d₂.hN 20 := by
    rw [← hfg_base]
    exact u₂.compat 20 (by omega) (f.comp g)
  have hu2_nat :
      u₂.op.val 20 (cohomologyMap ε 20 (iterSuspEquiv S σ 12 8 (by omega) w_X)) -
        cohomologyMap ε (20 + (d₂.N - 1))
          (u₂.op.val 20 (iterSuspEquiv S σ 12 8 (by omega) w_X)) ∈
      indeterminacy S α d₂.z d₂.N d₂.hN 20 := by
    refine u₂.op.natural ε 20 (iterSuspEquiv S σ 12 8 (by omega) w_X) ?_
    intro r hr
    rw [← iterSuspEquiv_sq hσ 12 (2 ^ r) 8 (by omega) w_X, hw_dom r hr, map_zero, map_zero]
  have hu2_st :
      cohomologyMap ε (20 + (d₂.N - 1))
        (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
          (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) (u₂.op.val 8 w_X)) -
        u₂.op.val 20 (iterSuspEquiv S σ 12 8 (by omega) w_X)) ∈
      indeterminacy S α d₂.z d₂.N d₂.hN 20 :=
    cohomologyMap_mem_indet hα ε (iterSusp_u2_stable hα hσ u₂ 12 8 (by omega) w_X hw_dom)
  have hu2_diff :
      cohomologyMap ε (20 + (d₂.N - 1))
        (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
          (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) (u₂.op.val 8 w_X))) -
        cohomologyMap (f.comp g) (20 + (d₂.N - 1)) (u₂.univ 20 (by omega)).φ ∈
      indeterminacy S α d₂.z d₂.N d₂.hN 20 := by
    have hcomb := Submodule.add_mem (indeterminacy S α d₂.z d₂.N d₂.hN 20) hu2_st
      (Submodule.sub_mem (indeterminacy S α d₂.z d₂.N d₂.hN 20) hu2_c hu2_nat)
    rw [map_sub] at hcomb
    rw [abel_sub_add_sub_sub _ _
      (cohomologyMap ε (20 + (d₂.N - 1)) (u₂.op.val 20 (iterSuspEquiv S σ 12 8 (by omega) w_X)))
      (u₂.op.val 20 (cohomologyMap ε 20 (iterSuspEquiv S σ 12 8 (by omega) w_X)))]
    exact hcomb
  have hpsi_c :
      ψ.val 14 (cohomologyMap ε 14 (iterSuspEquiv S σ 12 2 (by omega) u)) -
        cohomologyMap g (14 + 4) U.φ ∈
      indeterminacyPsi S 14 := by
    rw [← hg]
    exact ψ.compat 14 (by omega) g
  have hpsi_nat :
      ψ.val 14 (cohomologyMap ε 14 (iterSuspEquiv S σ 12 2 (by omega) u)) -
        cohomologyMap ε (14 + 4) (ψ.val 14 (iterSuspEquiv S σ 12 2 (by omega) u)) ∈
      indeterminacyPsi S 14 := by
    refine ψ.natural ε 14 (iterSuspEquiv S σ 12 2 (by omega) u) ?_
    intro i
    rw [← iterSuspEquiv_sq hσ 12 (psiDeg i) 2 (by omega) u, hu i, map_zero, map_zero]
  have hpsi_st :
      cohomologyMap ε (14 + 4)
        (ψ.val 14 (iterSuspEquiv S σ 12 2 (by omega) u) -
          cohomologyCast (by omega : (2 + 4) + 12 = 14 + 4)
            (iterSuspEquiv S σ 12 (2 + 4) (by omega) (ψ.val 2 u))) ∈
      indeterminacyPsi S 14 :=
    cohomologyMap_mem_indetPsi hS ε (iterSusp_psi_stable hσ ψ 12 2 (by omega) u hu)
  have hpsi_diff :
      cohomologyMap ε (14 + 4)
        (cohomologyCast (by omega : (2 + 4) + 12 = 14 + 4)
          (iterSuspEquiv S σ 12 (2 + 4) (by omega) (ψ.val 2 u))) -
        cohomologyMap g (14 + 4) U.φ ∈
      indeterminacyPsi S 14 := by
    have hcomb := Submodule.sub_mem (indeterminacyPsi S 14)
      (Submodule.sub_mem (indeterminacyPsi S 14) hpsi_c hpsi_nat) hpsi_st
    rw [map_sub] at hcomb
    rw [abel_sub_sub_sub _ _
      (ψ.val 14 (cohomologyMap ε 14 (iterSuspEquiv S σ 12 2 (by omega) u)))
      (cohomologyMap ε (14 + 4) (ψ.val 14 (iterSuspEquiv S σ 12 2 (by omega) u)))]
    exact hcomb
  let lhs_X : SingCohomology X (8 + (d₂.N - 1)) := u₂.op.val 8 w_X
  let rhs_X : SingCohomology X (8 + (d₂.N - 1)) :=
    cohomologyCast (by omega : (2 + 4) + 6 = 8 + (d₂.N - 1))
      (S.sq 6 (2 + 4) (ψ.val 2 u))
  have hic : ∀ {a b : ℕ} (hab : a = b) (ha1 : 1 ≤ a) (x : SingCohomology X a),
      iterSuspEquiv S σ 12 b (by omega) (cohomologyCast hab x) =
        cohomologyCast (by omega : a + 12 = b + 12) (iterSuspEquiv S σ 12 a ha1 x) := by
    intro a b hab ha1 x; subst hab; simp [cohomologyCast]
  have hZ_mem :
      cohomologyMap ε (20 + (d₂.N - 1))
        (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
          (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) (lhs_X - rhs_X))) ∈
      indeterminacy S α d₂.z d₂.N d₂.hN 20 ⊔
        Submodule.map
          ((cohomologyCast (by omega : (14 + 4) + 6 = 20 + (d₂.N - 1))).toLinearMap.comp
            (S.sq 6 (14 + 4)))
          (indeterminacyPsi S 14) := by
    have h1 : cohomologyMap ε (20 + (d₂.N - 1))
        (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
          (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) (lhs_X - rhs_X))) =
      (cohomologyMap ε (20 + (d₂.N - 1))
        (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
          (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) (u₂.op.val 8 w_X))) -
        cohomologyMap (f.comp g) (20 + (d₂.N - 1)) (u₂.univ 20 (by omega)).φ) -
      cohomologyCast (by omega : (14 + 4) + 6 = 20 + (d₂.N - 1))
        (S.sq 6 (14 + 4)
          (cohomologyMap ε (14 + 4)
            (cohomologyCast (by omega : (2 + 4) + 12 = 14 + 4)
              (iterSuspEquiv S σ 12 (2 + 4) (by omega) (ψ.val 2 u))) -
            cohomologyMap g (14 + 4) U.φ)) := by
      have hg_rel' :
          cohomologyMap (f.comp g) (20 + (d₂.N - 1)) (u₂.univ 20 (by omega)).φ =
            cohomologyCast (by omega : (14 + 4) + 6 = 20 + (d₂.N - 1))
              (S.sq 6 (14 + 4) (cohomologyMap g (14 + 4) U.φ)) := by
        apply (cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)).injective
        rw [hg_rel, cast_trans]
      rw [map_sub, map_sub, map_sub, map_sub, map_sub, hg_rel']
      have hrhs :
          cohomologyMap ε (20 + (d₂.N - 1))
            (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
              (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) rhs_X)) =
          cohomologyCast (by omega : (14 + 4) + 6 = 20 + (d₂.N - 1))
            (S.sq 6 (14 + 4)
              (cohomologyMap ε (14 + 4)
                (cohomologyCast (by omega : (2 + 4) + 12 = 14 + 4)
                  (iterSuspEquiv S σ 12 (2 + 4) (by omega) (ψ.val 2 u))))) := by
        simp only [rhs_X]
        rw [cast_cohomologyMap, hS.natural, sq_cast,
          ← iterSuspEquiv_sq hσ 12 6 (2 + 4) (by omega) (ψ.val 2 u),
          hic (by omega) (by omega), cast_cohomologyMap, cast_cohomologyMap,
          cast_cohomologyMap, cast_trans, cast_trans, cast_trans]
      rw [hrhs]
      exact abel_sub_eq_add_sub _ _ _
    rw [h1]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left hu2_diff)
      (Submodule.mem_sup_right ⟨_, hpsi_diff, rfl⟩)
  rw [Submodule.mem_sup] at hZ_mem
  rcases hZ_mem with ⟨pZ, hpZ, qZ, ⟨rZ, hrZ, rfl⟩, hsumZ⟩
  obtain ⟨r1, rfl⟩ := (counit_cohomology_bijective (iterSusp 12 X) (14 + 4)).2 rZ
  obtain ⟨r0, hr0⟩ := (iterSuspEquiv S σ 12 (2 + 4) (by omega)).surjective
    (cohomologyCast (by omega : 14 + 4 = (2 + 4) + 12) r1)
  have hr1_eq : r1 = cohomologyCast (by omega : (2 + 4) + 12 = 14 + 4)
      (iterSuspEquiv S σ 12 (2 + 4) (by omega) r0) := by
    rw [hr0, cast_trans, cast_self]
  have hr0_mem : r0 ∈ indeterminacyPsi S 2 := by
    apply iterSusp_mem_indetPsi hσ 12 (by omega)
    rw [← hr1_eq]
    exact mem_indetPsi_of_counit hS hrZ
  let qX : SingCohomology X (8 + (d₂.N - 1)) :=
    cohomologyCast (by omega : (2 + 4) + 6 = 8 + (d₂.N - 1)) (S.sq 6 (2 + 4) r0)
  have hqX_mem : qX ∈ Submodule.map
      ((cohomologyCast (by omega : (2 + 4) + 6 = 8 + (d₂.N - 1))).toLinearMap.comp
        (S.sq 6 (2 + 4)))
      (indeterminacyPsi S 2) := ⟨r0, hr0_mem, rfl⟩
  have hpX_mem : lhs_X - rhs_X - qX ∈ indeterminacy S α d₂.z d₂.N d₂.hN 8 := by
    apply iterSusp_mem_indet hα hσ 12 (by omega)
    apply mem_indet_of_counit hα
    have hq_trans :
        cohomologyMap ε (20 + (d₂.N - 1))
          (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
            (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) qX)) =
        cohomologyCast (by omega : (14 + 4) + 6 = 20 + (d₂.N - 1))
          (S.sq 6 (14 + 4) (cohomologyMap ε (14 + 4) r1)) := by
      simp only [qX]
      rw [hr1_eq, cast_cohomologyMap, hS.natural, sq_cast,
        ← iterSuspEquiv_sq hσ 12 6 (2 + 4) (by omega) r0,
        hic (by omega) (by omega), cast_cohomologyMap, cast_cohomologyMap,
        cast_cohomologyMap, cast_trans, cast_trans, cast_trans]
    have hpeq :
        cohomologyMap ε (20 + (d₂.N - 1))
          (cohomologyCast (by omega : (8 + (d₂.N - 1)) + 12 = 20 + (d₂.N - 1))
            (iterSuspEquiv S σ 12 (8 + (d₂.N - 1)) (by omega) (lhs_X - rhs_X - qX))) = pZ := by
      rw [map_sub, map_sub, map_sub, hq_trans]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsumZ
      rw [← hsumZ]
      exact abel_sub_cancel_add _ _
    rw [hpeq]
    exact hpZ
  have hfinal : lhs_X - rhs_X = (lhs_X - rhs_X - qX) + qX := by abel
  change lhs_X - rhs_X ∈ indeterminacy S α d₂.z d₂.N d₂.hN 8 ⊔
    Submodule.map
      ((cohomologyCast (by omega : (2 + 4) + 6 = 8 + (d₂.N - 1))).toLinearMap.comp
        (S.sq 6 (2 + 4)))
      (indeterminacyPsi S 2)
  rw [hfinal]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hpX_mem) (Submodule.mem_sup_right hqX_mem)

theorem lemma431StableRelation : Lemma431StableRelation :=
  lemma431StableRelation_of_split lemma431StableMap lemma431StableSerre lemma431StableLift

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Basic
