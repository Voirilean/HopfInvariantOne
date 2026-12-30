import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-!
# Auxiliary Lemmas for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_BUILD`

Cohomology cast/suspension/indeterminacy helpers and CW-approximation counit bijectivity.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.Cohomology.SphereCoho

noncomputable section

lemma cohomologyCast_comp {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

lemma susp_cohomologyCast {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (x : SingCohomology X a) :
    σ.susp b (h ▸ ha) (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

lemma act_cohomologyCast {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
    {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    α.act d a n (cohomologyCast h x) =
      cohomologyCast (congrArg (· + d) h) (α.act d a m x) := by
  subst h; rfl

lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (d n : ℕ)
    (x : SingCohomology X n) : α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  have h' : α.act d 0 n x + 0 = α.act d 0 n x + α.act d 0 n x := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

lemma susp_act_sqMonomial {S : SteenrodSquareOperations} {α : SteenrodAction S}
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

lemma susp_act {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d)) (n : ℕ) (hn : 1 ≤ n)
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

lemma susp_mem_indet {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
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
    have hr1 : 1 ≤ m + 2 ^ r - 1 := by have := Nat.two_pow_pos r; omega
    have hdeg : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1 := by
      have := Nat.two_pow_pos r; omega
    let w' : SingCohomology (Suspension X) ((m + 1) + 2 ^ r - 1) :=
      cohomologyCast hdeg (σ.susp (m + 2 ^ r - 1) hr1 w)
    have hmain :
        cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) (coefActLow S α z N hN m r hr w)) =
        coefActLow S α z N hN (m + 1) r hr w' := by
      unfold coefActLow
      rw [susp_cohomologyCast σ (by have := Nat.two_pow_pos r; omega) (by omega),
        cohomologyCast_comp, act_cohomologyCast α (N - 2 ^ r) ⟨z r, (hN r).2⟩ hdeg,
        cohomologyCast_comp]
      have hs := susp_act hα hσ (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) hr1 w
      have hs' := congrArg (cohomologyCast (by have := Nat.two_pow_pos r; omega :
        ((m + 2 ^ r - 1) + 1) + (N - 2 ^ r) = (m + 1) + (N - 1))) hs
      rw [cohomologyCast_comp] at hs'
      exact hs'
    rw [hmain]
    exact Submodule.subset_span ⟨r, hr, w', rfl⟩
  · simp
  · intro x₁ x₂ _ _ h₁ h₂; rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Y) (q : ℕ) (hq : 1 ≤ q) (x : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X c) q x = 0 := by
  have hfac : ContinuousMap.const X c =
      (ContinuousMap.const Unit c).comp (ContinuousMap.const X ()) := by ext _; rfl
  rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology Unit q) :=
    HopfInvariantOne.Impl.Cohomology.TwoCell.subsingleton_cohomology_of_contractible bundle Unit q hq
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const Unit c) q x) 0, map_zero]

lemma cohomologyMap_eq_zero_of_nullhomotopic {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {q : ℕ} (hq : 1 ≤ q) (x : SingCohomology Y q)
    (hnull : ∃ c : Y, ContinuousMap.Homotopic f (ContinuousMap.const X c)) :
    cohomologyMap f q x = 0 := by
  obtain ⟨c, ⟨H⟩⟩ := hnull
  rw [bundle.homotopy_invariance H q]
  exact cohomologyMap_const_eq_zero c q hq x

lemma kMap_comp_proj_nullhomotopic {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) :
    ContinuousMap.Homotopic (k.comp (homotopyFiberProj k b₀)) (ContinuousMap.const _ b₀) := by
  refine ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p => p.2.1.2 p.1
      continuous_toFun := ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk continuous_fst)
      map_zero_left := fun p => p.2.1
      map_one_left := fun p => p.2.2 }⟩

def singSimpMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    SimpMap (singSimpSet X) (singSimpSet Y) where
  toFun _ σ := f.comp σ
  naturality _ _ := ContinuousMap.ext fun _ => rfl

lemma counit_comp_singMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (geomRealCounit Y).comp (geomRealMap (singSimpMap f)) = f.comp (geomRealCounit X) := by
  ext p
  refine Quot.inductionOn p fun ⟨⟨n, σ⟩, t⟩ => ?_
  simp only [ContinuousMap.comp_apply, geomRealCounit, geomRealMap, singSimpMap,
    ContinuousMap.coe_mk]

lemma counit_cohomology_bijective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective (cohomologyMap (geomRealCounit X) q) := by
  have hunit := SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso (singSimpSet X) q
  constructor
  · intro x y hxy
    have := congrArg (geomRealUnitCohom (singSimpSet X) q) hxy
    simpa [geomRealUnitCohom_counit] using this
  · intro y
    refine ⟨geomRealUnitCohom (singSimpSet X) q y, ?_⟩
    apply hunit.1
    rw [geomRealUnitCohom_counit]

def counitEquiv (X : Type) [TopologicalSpace X] (q : ℕ) :
    SingCohomology X q ≃ₗ[ZMod 2] SingCohomology (GeomReal (singSimpSet X)) q :=
  LinearEquiv.ofBijective (cohomologyMap (geomRealCounit X) q) (counit_cohomology_bijective X q)

lemma cohomologyMap_coefActLow {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (m r : ℕ) (hr : 2 ^ r ≤ N) (w : SingCohomology Y (m + 2 ^ r - 1)) :
    cohomologyMap f (m + (N - 1)) (coefActLow S α z N hN m r hr w) =
      coefActLow S α z N hN m r hr (cohomologyMap f (m + 2 ^ r - 1) w) := by
  simp only [coefActLow, cohomologyMap_cast, hα.act_natural]

lemma cohomologyMap_mem_indet {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {m : ℕ} {y : SingCohomology Y (m + (N - 1))}
    (hy : y ∈ indeterminacy S α z N hN m) :
    cohomologyMap f (m + (N - 1)) y ∈ indeterminacy S α z N hN m := by
  refine Submodule.span_induction (p := fun y _ =>
      cohomologyMap f (m + (N - 1)) y ∈ indeterminacy S α z N hN m) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, hr, w, rfl⟩
    rw [cohomologyMap_coefActLow hα f m r hr w]
    exact Submodule.subset_span ⟨r, hr, cohomologyMap f (m + 2 ^ r - 1) w, rfl⟩
  · simp
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma mem_indet_of_bijective {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (m : ℕ)
    (hinj : Function.Injective (cohomologyMap f (m + (N - 1))))
    (hsurj : ∀ (r : ℕ), 2 ^ r ≤ N → Function.Surjective (cohomologyMap f (m + 2 ^ r - 1)))
    {y : SingCohomology Y (m + (N - 1))}
    (hy : cohomologyMap f (m + (N - 1)) y ∈ indeterminacy S α z N hN m) :
    y ∈ indeterminacy S α z N hN m := by
  have hex : ∃ y' ∈ indeterminacy S α z N hN m,
      cohomologyMap f (m + (N - 1)) y' = cohomologyMap f (m + (N - 1)) y := by
    refine Submodule.span_induction (p := fun u _ =>
        ∃ y' ∈ indeterminacy S α z N hN m, cohomologyMap f (m + (N - 1)) y' = u) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r, hr, w, rfl⟩
      obtain ⟨v, rfl⟩ := hsurj r hr w
      refine ⟨coefActLow S α z N hN m r hr v, Submodule.subset_span ⟨r, hr, v, rfl⟩, ?_⟩
      exact cohomologyMap_coefActLow hα f m r hr v
    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · rintro u₁ u₂ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, h₁, h₂]⟩
    · rintro c u _ ⟨y', hy', h'⟩
      exact ⟨c • y', Submodule.smul_mem _ c hy', by rw [map_smul, h']⟩
  obtain ⟨y', hy', heq⟩ := hex
  rwa [← hinj heq]

lemma mem_indet_of_counit {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} {y : SingCohomology X (m + (N - 1))}
    (hy : cohomologyMap (geomRealCounit X) (m + (N - 1)) y ∈ indeterminacy S α z N hN m) :
    y ∈ indeterminacy S α z N hN m :=
  mem_indet_of_bijective hα (geomRealCounit X) m
    (counit_cohomology_bijective X _).1
    (fun _ _ => (counit_cohomology_bijective X _).2) hy

lemma suspMap_counit_bijective {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (X : Type) [TopologicalSpace X] (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (cohomologyMap (suspMap (geomRealCounit X)) (q + 1)) := by
  have hfac : (cohomologyMap (suspMap (geomRealCounit X)) (q + 1) : _) =
      (σ.susp q hq) ∘ (cohomologyMap (geomRealCounit X) q) ∘ (σ.susp q hq).symm := by
    funext x
    simp only [Function.comp_apply]
    have hnat := hσ.natural (geomRealCounit X) q hq ((σ.susp q hq).symm x)
    rw [LinearEquiv.apply_symm_apply] at hnat
    exact hnat.symm
  rw [hfac]
  exact (σ.susp q hq).bijective.comp
    ((counit_cohomology_bijective X q).comp (σ.susp q hq).symm.bijective)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
