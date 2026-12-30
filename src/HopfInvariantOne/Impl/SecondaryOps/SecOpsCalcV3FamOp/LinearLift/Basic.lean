import HopfInvariantOne.Specs.SecOpsCanonicalModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Strict `ZMod 2`-Linear Lift of a Coset-Additive Secondary Operation

Proves `HopfInvariantOne.Specs.SecOpsCanonicalModel.CosetSecondaryOpLift`:
any coset-additive stable secondary operation `op₀ : CosetSecondaryOp S α σ z N hN J`
lifts over the field `ZMod 2` to a strictly additive `SecondaryOp S α σ z N hN J`
agreeing with `op₀` modulo `indeterminacy S α z N hN m` on `InDomain S J m`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.LinearLift.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCanonicalModel

private theorem cohomologyCast_comp {X : Type} [TopologicalSpace X]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private theorem susp_cohomologyCast {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a)
    (x : SingCohomology X a) :
    σ.susp b (h ▸ ha) (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

private theorem act_cohomologyCast {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d : ℕ} (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    α.act d a n (cohomologyCast h x) =
      cohomologyCast (congrArg (· + d) h) (α.act d a m x) := by
  subst h; rfl

private theorem act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {d : ℕ} {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  have h' : α.act d 0 n x + 0 = α.act d 0 n x + α.act d 0 n x := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private theorem susp_act_sqMonomial {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X] :
    ∀ (I : List ℕ) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology X n),
      cohomologyCast (by omega : (n + I.sum) + 1 = (n + 1) + I.sum)
        (σ.susp (n + I.sum) (by omega)
          (α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ n x)) =
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (n + 1) (σ.susp n hn x)
  | [], n, hn, x => by
    have h0 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by
      ext; simp [sqMonomial, sq_zero]
    change cohomologyCast (by omega : (n + 0) + 1 = (n + 1) + 0)
        (σ.susp (n + 0) (by omega)
          (α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ n x)) =
      α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ (n + 1) (σ.susp n hn x)
    rw [h0, hα.act_sq, hα.act_sq]
    exact hσ.susp_sq 0 n hn x
  | k :: rest, n, hn, x => by
    have hsum : (k :: rest).sum = k + rest.sum := List.sum_cons
    have hmon : sqMonomial (k :: rest) = Specs.SteenrodAlgebra.sq k * sqMonomial rest := by
      simp [sqMonomial]
    have hmem : Specs.SteenrodAlgebra.sq k * sqMonomial rest ∈ steenrodDegreePiece (k + rest.sum) := by
      rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (k :: rest)
    have hmul_lhs := hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x hmem
    have hmul_rhs := hα.act_mul k rest.sum ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (n + 1) (σ.susp n hn x) hmem
    have hcast_eq :
        (⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ :
          ↥(steenrodDegreePiece (k + rest.sum))) =
        ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩ := by
      ext; exact hmon
    have h1 :
        cohomologyCast (by omega : (n + (k + rest.sum)) + 1 = ((n + rest.sum) + k) + 1)
          (σ.susp (n + (k + rest.sum)) (by omega)
            (α.act (k + rest.sum) ⟨Specs.SteenrodAlgebra.sq k * sqMonomial rest, hmem⟩ n x)) =
        σ.susp ((n + rest.sum) + k) (by omega)
          (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ (n + rest.sum)
            (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x)) := by
      rw [← hmul_lhs]
      exact (susp_cohomologyCast σ (by omega : n + (k + rest.sum) = (n + rest.sum) + k)
        (by omega) _).symm
    have h2 :
        cohomologyCast (by omega : ((n + rest.sum) + k) + 1 = ((n + rest.sum) + 1) + k)
          (σ.susp ((n + rest.sum) + k) (by omega)
            (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ (n + rest.sum)
              (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x))) =
        α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((n + rest.sum) + 1)
          (σ.susp (n + rest.sum) (by omega)
            (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x)) := by
      rw [hα.act_sq, hα.act_sq]
      exact hσ.susp_sq k (n + rest.sum) (by omega) _
    have h3 :
        cohomologyCast (by omega : ((n + rest.sum) + 1) + k = ((n + 1) + rest.sum) + k)
          (α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((n + rest.sum) + 1)
            (σ.susp (n + rest.sum) (by omega)
              (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x))) =
        α.act k ⟨Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((n + 1) + rest.sum)
          (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (n + 1)
            (σ.susp n hn x)) := by
      rw [← susp_act_sqMonomial hα hσ rest n hn x, act_cohomologyCast]
    have hcomb := congrArg
      (cohomologyCast (by omega : ((n + rest.sum) + 1) + k = ((n + 1) + rest.sum) + k)) h2
    rw [← h1, cohomologyCast_comp, cohomologyCast_comp, h3, ← hmul_rhs] at hcomb
    have hfinal := congrArg
      (cohomologyCast (by omega : ((n + 1) + rest.sum) + k = (n + 1) + (k + rest.sum))) hcomb
    rw [cohomologyCast_comp, cohomologyCast_comp] at hfinal
    change cohomologyCast (by omega : (n + (k + rest.sum)) + 1 = (n + 1) + (k + rest.sum))
        (σ.susp (n + (k + rest.sum)) (by omega)
          (α.act (k + rest.sum) ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ n x)) =
      α.act (k + rest.sum) ⟨sqMonomial (k :: rest), sqMonomial_mem_degreePiece (k :: rest)⟩ (n + 1)
        (σ.susp n hn x)
    rw [hcast_eq]
    simpa [cohomologyCast] using hfinal

private theorem susp_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X]
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology X n) :
    cohomologyCast (by omega : (n + d) + 1 = (n + 1) + d)
      (σ.susp (n + d) (by omega) (α.act d a n x)) =
    α.act d a (n + 1) (σ.susp n hn x) := by
  rcases a with ⟨a, ha⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨I, rfl, rfl⟩
    exact susp_act_sqMonomial hα hσ I n hn x
  · change cohomologyCast _ (σ.susp (n + d) _ (α.act d 0 n x)) = α.act d 0 (n + 1) (σ.susp n hn x)
    rw [act_zero_elem hα, act_zero_elem hα, map_zero, map_zero]
  · intro u v hu hv ihu ihv
    have hadd : (⟨u + v, (steenrodDegreePiece d).add_mem hu hv⟩ : ↥(steenrodDegreePiece d)) =
        ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, hα.act_add, hα.act_add, map_add, map_add, ihu, ihv]
  · intro c u hu ihu
    fin_cases c
    · change cohomologyCast _ (σ.susp (n + d) _ (α.act d (0 • ⟨u, hu⟩) n x)) =
        α.act d (0 • ⟨u, hu⟩) (n + 1) (σ.susp n hn x)
      rw [zero_smul, act_zero_elem hα, act_zero_elem hα, map_zero, map_zero]
    · change cohomologyCast _ (σ.susp (n + d) _ (α.act d (1 • ⟨u, hu⟩) n x)) =
        α.act d (1 • ⟨u, hu⟩) (n + 1) (σ.susp n hn x)
      rw [one_smul]; exact ihu

private noncomputable def domSubmodule (S : SteenrodSquareOperations) (J : ℕ)
    (X : Type) [TopologicalSpace X] (m : ℕ) : Submodule (ZMod 2) (SingCohomology X m) where
  carrier := { u | InDomain S J m u }
  add_mem' {u v} hu hv r hr := by rw [map_add, hu r hr, hv r hr, add_zero]
  zero_mem' r _ := map_zero _
  smul_mem' c {u} hu r hr := by rw [map_smul, hu r hr, smul_zero]

private theorem inDomain_cohomologyMap {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {J : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m : ℕ} {u : SingCohomology Y m} (hu : InDomain S J m u) :
    InDomain S J m (cohomologyMap f m u) := by
  intro r hr
  rw [← hα.act_sq, hα.act_natural, hα.act_sq, hu r hr, map_zero]

private theorem inDomain_susp {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionProps S σ) {J : ℕ} {X : Type} [TopologicalSpace X]
    {m : ℕ} (hm : 1 ≤ m) {u : SingCohomology X m} (hu : InDomain S J m u) :
    InDomain S J (m + 1) (σ.susp m hm u) := by
  intro r hr
  rw [← hσ.susp_sq (2 ^ r) m hm u, hu r hr, map_zero, map_zero]

private theorem cohomologyMap_mem_indeterminacy {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {m : ℕ} {y : SingCohomology Y (m + (N - 1))}
    (hy : y ∈ indeterminacy S α z N hN m) :
    cohomologyMap f (m + (N - 1)) y ∈ indeterminacy S α z N hN m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, hr, w, rfl⟩
    refine Submodule.subset_span ⟨r, hr, cohomologyMap f (m + 2 ^ r - 1) w, ?_⟩
    simp only [coefActLow]
    rw [cohomologyMap_cohomologyCast, ← hα.act_natural]
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ ihu ihv; rw [map_add]; exact Submodule.add_mem _ ihu ihv
  · intro c u _ ihu; rw [map_smul]; exact Submodule.smul_mem _ c ihu

private theorem susp_mem_indeterminacy {S : SteenrodSquareOperations}
    {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + (N - 1))}
    (hy : y ∈ indeterminacy S α z N hN m) :
    cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
      (σ.susp (m + (N - 1)) (by omega) y) ∈ indeterminacy S α z N hN (m + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, hr, w, rfl⟩
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hw_ge : 1 ≤ m + 2 ^ r - 1 := by omega
    let w' : SingCohomology (Suspension X) ((m + 1) + 2 ^ r - 1) :=
      cohomologyCast (by omega : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1)
        (σ.susp (m + 2 ^ r - 1) hw_ge w)
    refine Submodule.subset_span ⟨r, hr, w', ?_⟩
    simp only [coefActLow, w']
    rw [susp_cohomologyCast σ (by omega) (by omega), cohomologyCast_comp, act_cohomologyCast,
      ← susp_act hα hσ (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) hw_ge w,
      cohomologyCast_comp, cohomologyCast_comp]
  · rw [map_zero, map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ ihu ihv; rw [map_add, map_add]; exact Submodule.add_mem _ ihu ihv
  · intro c u _ ihu; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ihu

private noncomputable def cosetLinearMap {S : SteenrodSquareOperations}
    {α : SteenrodAction S} {σ : SuspensionStructure S}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (op₀ : CosetSecondaryOp S α σ z N hN J)
    (X : Type) [TopologicalSpace X] (m : ℕ) :
    domSubmodule S J X m →ₗ[ZMod 2]
      (SingCohomology X (m + (N - 1)) ⧸ indeterminacy S α z N hN m) where
  toFun u := Submodule.Quotient.mk (op₀.val m u.1)
  map_add' u v := by
    change Submodule.Quotient.mk (op₀.val m (u.1 + v.1)) =
      Submodule.Quotient.mk (op₀.val m u.1 + op₀.val m v.1)
    exact (Submodule.Quotient.eq _).mpr (op₀.additive_mod m u.1 v.1 u.2 v.2)
  map_smul' c u := by
    fin_cases c
    · change Submodule.Quotient.mk (p := indeterminacy S α z N hN m)
        (op₀.val m ((0 : ZMod 2) • u.1)) =
        (0 : ZMod 2) • Submodule.Quotient.mk (p := indeterminacy S α z N hN m) (op₀.val m u.1)
      rw [zero_smul, zero_smul]
      refine (Submodule.Quotient.mk_eq_zero (indeterminacy S α z N hN (X := X) m)).mpr ?_
      have h00 := op₀.additive_mod m 0 0 (domSubmodule S J X m).zero_mem
        (domSubmodule S J X m).zero_mem
      have hneg : -(op₀.val m 0) ∈ indeterminacy S α z N hN (X := X) m := by
        simpa [sub_eq_add_neg, add_assoc] using h00
      simpa using (indeterminacy S α z N hN (X := X) m).neg_mem hneg
    · change Submodule.Quotient.mk (p := indeterminacy S α z N hN m)
        (op₀.val m ((1 : ZMod 2) • u.1)) =
        (1 : ZMod 2) • Submodule.Quotient.mk (p := indeterminacy S α z N hN m) (op₀.val m u.1)
      rw [one_smul, one_smul]

/-- Strict `ZMod 2`-linear lift of any coset-additive secondary operation. -/
theorem cosetSecondaryOpLift : CosetSecondaryOpLift := by
  classical
  intro S α σ _hS hα hσ z N hN J op₀
  have hsec : ∀ (X : Type) [TopologicalSpace X] (m : ℕ),
      ∃ s : (SingCohomology X (m + (N - 1)) ⧸ indeterminacy S α z N hN m) →ₗ[ZMod 2]
        SingCohomology X (m + (N - 1)),
        (Submodule.mkQ (indeterminacy S α z N hN m)).comp s = LinearMap.id :=
    fun X _ m => LinearMap.exists_rightInverse_of_surjective
      (Submodule.mkQ (indeterminacy S α z N hN m))
      (by rw [LinearMap.range_eq_top]; exact Submodule.mkQ_surjective _)
  let sec : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
      (SingCohomology X (m + (N - 1)) ⧸ indeterminacy S α z N hN m) →ₗ[ZMod 2]
        SingCohomology X (m + (N - 1)) :=
    fun {X} _ m => Classical.choose (hsec X m)
  have hsec_spec : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
      (Submodule.mkQ (indeterminacy S α z N hN m)).comp (sec m) = LinearMap.id :=
    fun {X} _ m => Classical.choose_spec (hsec X m)
  let valLift : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
      SingCohomology X m → SingCohomology X (m + (N - 1)) :=
    fun {X} _ m u =>
      if hu : InDomain S J m u then sec m (cosetLinearMap op₀ X m ⟨u, hu⟩) else 0
  have hdiff : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m),
      InDomain S J m u →
      valLift m u - op₀.val m u ∈ indeterminacy S α z N hN m := by
    intro X _ m u hu
    simp only [valLift, dif_pos hu]
    exact (Submodule.Quotient.eq _).mp
      (LinearMap.congr_fun (hsec_spec m) (cosetLinearMap op₀ X m ⟨u, hu⟩))
  refine ⟨{
    val := valLift
    additive := by
      intro X _ m u v hu hv
      have huv : InDomain S J m (u + v) := (domSubmodule S J X m).add_mem hu hv
      simp only [valLift, dif_pos hu, dif_pos hv, dif_pos huv]
      change sec m (cosetLinearMap op₀ X m (⟨u, hu⟩ + ⟨v, hv⟩)) = _
      rw [map_add, map_add]
    natural := by
      intro X Y _ _ f m u hu
      have h1 := hdiff m (cohomologyMap f m u) (inDomain_cohomologyMap hα f hu)
      have h2 := op₀.natural f m u hu
      have h3 := cohomologyMap_mem_indeterminacy hα f (hdiff m u hu)
      have heq :
          valLift m (cohomologyMap f m u) - cohomologyMap f (m + (N - 1)) (valLift m u) =
          (valLift m (cohomologyMap f m u) - op₀.val m (cohomologyMap f m u)) +
            (op₀.val m (cohomologyMap f m u) - cohomologyMap f (m + (N - 1)) (op₀.val m u)) -
            cohomologyMap f (m + (N - 1)) (valLift m u - op₀.val m u) := by
        rw [map_sub]; abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3
    stable := by
      intro X _ m hm u hu
      have h1 := susp_mem_indeterminacy hα hσ.props hm (hdiff m u hu)
      have h2 := op₀.stable m hm u hu
      have h3 := hdiff (m + 1) (σ.susp m hm u) (inDomain_susp hσ.props hm hu)
      have heq :
          cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (valLift m u)) -
            valLift (m + 1) (σ.susp m hm u) =
          cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (valLift m u - op₀.val m u)) +
          (cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (op₀.val m u)) -
            op₀.val (m + 1) (σ.susp m hm u)) -
          (valLift (m + 1) (σ.susp m hm u) - op₀.val (m + 1) (σ.susp m hm u)) := by
        rw [map_sub, map_sub]; abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3
    peterson_stein := by
      intro X _ A m u hu hzero
      have h1 := cohomologyMap_mem_indeterminacy hα (subtypeIncl A) (hdiff m u hu)
      have h2 := op₀.peterson_stein A m u hu hzero
      have heq :
          cohomologyMap (subtypeIncl A) (m + (N - 1)) (valLift m u) =
          cohomologyMap (subtypeIncl A) (m + (N - 1)) (valLift m u - op₀.val m u) +
            cohomologyMap (subtypeIncl A) (m + (N - 1)) (op₀.val m u) := by
        rw [map_sub]; abel
      rw [heq]
      exact Submodule.add_mem _ h1 h2
  }, hdiff⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.LinearLift.Basic
