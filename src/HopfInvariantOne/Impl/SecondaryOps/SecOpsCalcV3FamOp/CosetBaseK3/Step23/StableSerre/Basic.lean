import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Ker.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Basic

/-!
# Parent reduction for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE`

Combines the three independent children:
1. `step23StableSerreTrans` (Serre transgression `tau` on `24 ≤ q ≤ 39` commuting with `Sq^k`
   and evaluating `tau(sixLoopClass i) = Sq^{deg6 i}(ι_{24})`),
2. `step23StableSerreKer` (`ker(i''^*) ⊆ im(p''^*)` in degree 40),
3. `step23StableSerreEMSpan` (`H^{40}(K(ℤ₂, 24); ℤ₂) = A_{16} · ι_{24}`),
to prove `Step23StableSerre` without `sorry`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Ker.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Basic

private lemma cast_cast {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; simp [cohomologyCast]

private lemma sq_cast (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) = cohomologyCast (by omega : a + k = b + k) (S.sq k a x) := by
  subst h; simp [cohomologyCast]

private lemma act_cast {S : SteenrodSquareOperations} (α : SteenrodAction S)
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : SingCohomology X n₁) :
    α.act d a n₂ (cohomologyCast h x) =
      cohomologyCast (by omega : n₁ + d = n₂ + d) (α.act d a n₁ x) := by
  subst h; simp [cohomologyCast]

private lemma act_deg_cast {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra) (ha₁ : a ∈ steenrodDegreePiece d₁)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d₁ ⟨a, ha₁⟩ n x =
      cohomologyCast (by omega : n + d₂ = n + d₁) (α.act d₂ ⟨a, hd ▸ ha₁⟩ n x) := by
  subst hd; simp [cohomologyCast]

private lemma act_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d ⟨0, Submodule.zero_mem _⟩ n x = 0 := by
  have h : α.act d 0 n x = α.act d 0 n x + α.act d 0 n x := by
    simpa using hα.act_add d 0 0 n x
  exact self_eq_add_right.mp h

private lemma act_smul {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (c : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d (c • a) n x = c • α.act d a n x := by
  fin_cases c
  · change α.act d ((0 : ZMod 2) • a) n x = (0 : ZMod 2) • α.act d a n x
    rw [zero_smul, zero_smul]
    exact act_zero hα d n x
  · change α.act d ((1 : ZMod 2) • a) n x = (1 : ZMod 2) • α.act d a n x
    rw [one_smul, one_smul]

private lemma act_sum {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d (∑ i ∈ s, f i) n x = ∑ i ∈ s, α.act d (f i) n x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using act_zero hα d n x
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hα.act_add, ih]

private lemma act_cons {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (k : ℕ) (rest : List ℕ)
    {X : Type} [TopologicalSpace X] (n : ℕ) (z : SingCohomology X n) :
    cohomologyCast (by simp [List.sum_cons]; omega : n + (k :: rest).sum = (n + rest.sum) + k)
      (α.act (k :: rest).sum ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ n z) =
    S.sq k (n + rest.sum)
      (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n z) := by
  have hsub : (⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ :
      ↥(steenrodDegreePiece (k + rest.sum))) =
      ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest,
        steenrodDegreePiece_mul_mem (sq_mem_degreePiece k) (sqMonomial_mem_degreePiece rest)⟩ :=
    Subtype.ext (by simp [sqMonomial])
  change cohomologyCast (by omega : n + (k + rest.sum) = (n + rest.sum) + k)
      (α.act (k + rest.sum) ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ n z) = _
  rw [hsub]
  rw [hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
    ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n z]
  rw [hα.act_sq]

private lemma tau_cast {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} {k'' : SixStageBase S ι 24}
    (trans : SixStageSerreTransgression S σ ι k'')
    {q₁ q₂ : ℕ} (h : q₁ = q₂) (hq₁lo : 24 ≤ q₁) (hq₁hi : q₁ ≤ 39)
    (y : SingCohomology (Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 6, emSpace (24 + deg6 j))
      (k''.kMap (emBasepoint 24))) q₁) :
    trans.tau q₂ (by omega) (by omega) (cohomologyCast h y) =
      cohomologyCast (by omega : q₁ + 1 = q₂ + 1) (trans.tau q₁ hq₁lo hq₁hi y) := by
  subst h; simp [cohomologyCast]

private lemma tau_act_monomial {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k'' : SixStageBase S ι 24}
    (hα : SteenrodActionProps S α) (trans : SixStageSerreTransgression S σ ι k'')
    (I : List ℕ) :
    ∀ (q : ℕ) (hqlo : 24 ≤ q) (hqhi : q + I.sum ≤ 39)
      (y : SingCohomology (Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 6, emSpace (24 + deg6 j))
        (k''.kMap (emBasepoint 24))) q),
      trans.tau (q + I.sum) (by omega) hqhi
        (α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ q y) =
      cohomologyCast (by omega : (q + 1) + I.sum = (q + I.sum) + 1)
        (α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (q + 1)
          (trans.tau q hqlo (by omega) y)) := by
  induction I with
  | nil =>
    intro q hqlo hqhi y
    have h1 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ :=
      Subtype.ext (by simp [sqMonomial, sq_zero])
    change trans.tau (q + 0) (by omega) (by simpa using hqhi)
        (α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ q y) =
      cohomologyCast (by omega : (q + 1) + 0 = (q + 0) + 1)
        (α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ (q + 1)
          (trans.tau q hqlo (by omega) y))
    rw [h1, hα.act_sq, hα.act_sq]
    exact trans.tau_sq 0 q hqlo (by simpa using hqhi) y
  | cons k rest ih =>
    intro q hqlo hqhi y
    have hsum : (k :: rest).sum = k + rest.sum := List.sum_cons
    have h_eq : (q + (k :: rest).sum) + 1 = ((q + rest.sum) + k) + 1 := by omega
    apply (cohomologyCast h_eq).injective
    have h1 : q + (k :: rest).sum = (q + rest.sum) + k := by omega
    rw [← tau_cast trans h1 (by omega) hqhi]
    rw [act_cons hα k rest q y]
    rw [trans.tau_sq k (q + rest.sum) (by omega) (by omega)]
    rw [ih q hqlo (by omega) y]
    rw [sq_cast S k (by omega : (q + 1) + rest.sum = (q + rest.sum) + 1)]
    rw [← act_cons hα k rest (q + 1) (trans.tau q hqlo (by omega) y)]
    rw [cast_cast, cast_cast, cast_cast]

private lemma tau_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k'' : SixStageBase S ι 24}
    (hα : SteenrodActionProps S α) (trans : SixStageSerreTransgression S σ ι k'')
    (d : ℕ) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d)
    (q : ℕ) (hqlo : 24 ≤ q) (hqhi : q + d ≤ 39)
    (y : SingCohomology (Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin 6, emSpace (24 + deg6 j))
      (k''.kMap (emBasepoint 24))) q) :
    trans.tau (q + d) (by omega) hqhi (α.act d ⟨a, ha⟩ q y) =
      cohomologyCast (by omega : (q + 1) + d = (q + d) + 1)
        (α.act d ⟨a, ha⟩ (q + 1) (trans.tau q hqlo (by omega) y)) := by
  refine Submodule.span_induction
    (p := fun x hx =>
      trans.tau (q + d) (by omega) hqhi (α.act d ⟨x, hx⟩ q y) =
        cohomologyCast (by omega : (q + 1) + d = (q + d) + 1)
          (α.act d ⟨x, hx⟩ (q + 1) (trans.tau q hqlo (by omega) y)))
    ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, rfl, rfl⟩
    exact tau_act_monomial hα trans I q hqlo hqhi y
  · dsimp only
    rw [act_zero hα, act_zero hα, map_zero, map_zero]
  · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
    dsimp only at ih₁ ih₂ ⊢
    change trans.tau (q + d) (by omega) hqhi
        (α.act d (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) q y) =
      cohomologyCast (by omega : (q + 1) + d = (q + d) + 1)
        (α.act d (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) (q + 1) (trans.tau q hqlo (by omega) y))
    rw [hα.act_add, hα.act_add, map_add, map_add, ih₁, ih₂]
  · intro c x hx ih
    dsimp only at ih ⊢
    change trans.tau (q + d) (by omega) hqhi
        (α.act d (c • ⟨x, hx⟩) q y) =
      cohomologyCast (by omega : (q + 1) + d = (q + d) + 1)
        (α.act d (c • ⟨x, hx⟩) (q + 1) (trans.tau q hqlo (by omega) y))
    rw [act_smul hα, act_smul hα, map_smul, map_smul, ih]

private lemma term_mem_degreePiece (N : ℕ) (w : Fin 6 → SteenrodAlgebra)
    (hw_deg : ∀ i : Fin 6, (N < deg6 i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - deg6 i))
    (i : Fin 6) :
    w i * Specs.SteenrodAlgebra.sq (deg6 i) ∈ steenrodDegreePiece N := by
  by_cases hle : deg6 i ≤ N
  · have h := steenrodDegreePiece_mul_mem (hw_deg i).2 (sq_mem_degreePiece (deg6 i))
    rwa [Nat.sub_add_cancel hle] at h
  · have h0 : w i = 0 := (hw_deg i).1 (by omega)
    rw [h0, zero_mul]
    exact Submodule.zero_mem _

private lemma tau_sixCoefAct {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k'' : SixStageBase S ι 24}
    (hα : SteenrodActionProps S α) (trans : SixStageSerreTransgression S σ ι k'')
    (N : ℕ) (hN_lo : 2 ≤ N) (hN_hi : N ≤ 16)
    (w : Fin 6 → SteenrodAlgebra)
    (hw_deg : ∀ i : Fin 6, (N < deg6 i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - deg6 i))
    (i : Fin 6) :
    trans.tau (24 + (N - 1)) (by omega) (by omega)
      (sixCoefAct S α 24 N (by omega) w hw_deg i
        (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i)) =
    cohomologyCast (by omega : 24 + N = (24 + (N - 1)) + 1)
      (α.act N ⟨w i * Specs.SteenrodAlgebra.sq (deg6 i), term_mem_degreePiece N w hw_deg i⟩
        24 (ι.ι 24)) := by
  have hpos := deg6_pos i
  unfold sixCoefAct
  by_cases hle : deg6 i ≤ N
  · rw [dif_pos hle]
    have hqeq : (24 + deg6 i - 1) + (N - deg6 i) = 24 + (N - 1) := by omega
    rw [tau_cast trans hqeq (by omega) (by omega)]
    rw [tau_act hα trans (N - deg6 i) (w i) (hw_deg i).2 (24 + deg6 i - 1) (by omega) (by omega)]
    rw [trans.tau_sixLoopClass i]
    rw [act_cast α (N - deg6 i) ⟨w i, (hw_deg i).2⟩
      (by omega : 24 + deg6 i = (24 + deg6 i - 1) + 1)]
    rw [← hα.act_sq (deg6 i) 24 (ι.ι 24)]
    have hmul : w i * Specs.SteenrodAlgebra.sq (deg6 i) ∈
        steenrodDegreePiece ((N - deg6 i) + deg6 i) :=
      steenrodDegreePiece_mul_mem (hw_deg i).2 (sq_mem_degreePiece (deg6 i))
    rw [← hα.act_mul (N - deg6 i) (deg6 i) ⟨w i, (hw_deg i).2⟩
      ⟨Specs.SteenrodAlgebra.sq (deg6 i), sq_mem_degreePiece (deg6 i)⟩ 24 (ι.ι 24) hmul]
    rw [act_deg_cast α (Nat.sub_add_cancel hle) (w i * Specs.SteenrodAlgebra.sq (deg6 i)) hmul
      24 (ι.ι 24)]
    rw [cast_cast, cast_cast, cast_cast, cast_cast]
  · rw [dif_neg hle, map_zero]
    have h0 : w i = 0 := (hw_deg i).1 (by omega)
    have hsub : (⟨w i * Specs.SteenrodAlgebra.sq (deg6 i),
        term_mem_degreePiece N w hw_deg i⟩ : ↥(steenrodDegreePiece N)) =
        ⟨0, Submodule.zero_mem _⟩ :=
      Subtype.ext (by simp [h0])
    rw [hsub, act_zero hα, map_zero]

theorem step23StableSerre : Step23StableSerre := by
  intro S α σ hS hα hσ ι k''
  rcases step23StableSerreTrans S α σ hS hα hσ ι k'' with ⟨trans⟩
  constructor
  · intro N hN_lo hN_hi w hw_deg hw_cyc
    apply trans.exact_fiber (24 + (N - 1)) (by omega) (by omega)
    rw [map_sum]
    have hterm :
        (∑ i : Fin 6, trans.tau (24 + (N - 1)) (by omega) (by omega)
          (sixCoefAct S α 24 N (by omega) w hw_deg i
            (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i))) =
        ∑ i : Fin 6, cohomologyCast (by omega : 24 + N = (24 + (N - 1)) + 1)
          (α.act N ⟨w i * Specs.SteenrodAlgebra.sq (deg6 i),
            term_mem_degreePiece N w hw_deg i⟩ 24 (ι.ι 24)) :=
      Finset.sum_congr rfl fun i _ => tau_sixCoefAct hα trans N hN_lo hN_hi w hw_deg i
    rw [hterm, ← map_sum, ← act_sum hα]
    have hsum0 : (∑ i : Fin 6, (⟨w i * Specs.SteenrodAlgebra.sq (deg6 i),
        term_mem_degreePiece N w hw_deg i⟩ : ↥(steenrodDegreePiece N))) =
        ⟨0, Submodule.zero_mem _⟩ := by
      apply Subtype.ext
      simpa using hw_cyc
    rw [hsum0, act_zero hα, map_zero]
  · intro D hD
    obtain ⟨z, hz⟩ := step23StableSerreKer S α σ hS hα hσ ι k'' D hD
    obtain ⟨c, hc, hzc⟩ := step23StableSerreEMSpan S α σ hS hα hσ ι z
    exact ⟨c, hc, by rw [hz, hzc]⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Basic
