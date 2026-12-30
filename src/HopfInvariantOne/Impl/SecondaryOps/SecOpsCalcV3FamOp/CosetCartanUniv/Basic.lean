import HopfInvariantOne.Specs.SecOpsCosetCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.ActCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.FiberLift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.KunnethKill.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_CARTAN_UNIV` to `CartanProdFiberLift` and `CartanProdKunnethKill`

Assembles Adams (1960), Theorem 3.9.4 (`UniversalProductCartanModIndet`) from two symmetric
applications of `CartanProdFiberLift` (on `E₁ × E₂` and on `E₂ × E₁` pulled back along the
coordinate swap) together with `CartanProdKunnethKill`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.ActCup

noncomputable section

private lemma cast_mem_indet {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {y : SingCohomology X (m₁ + (N - 1))}
    (hy : y ∈ indeterminacy S α z N hN m₁) :
    cohomologyCast (congrArg (· + (N - 1)) hm) y ∈ indeterminacy S α z N hN m₂ := by
  subst hm; simpa [cohomologyCast] using hy

private lemma op_val_cast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {z : ℕ →₀ SteenrodAlgebra} {N : ℕ}
    {hN : FreeHomogDeg z N} {J : ℕ} (op : CosetSecondaryOp S α σ z N hN J)
    {X : Type} [TopologicalSpace X] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x : SingCohomology X m₁) :
    op.val m₂ (cohomologyCast hm x) =
      cohomologyCast (congrArg (· + (N - 1)) hm) (op.val m₁ x) := by
  subst hm; rfl

private lemma inDomain_proj_comp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k} {m : ℕ} {hm : 1 ≤ m}
    (td : TwoStageUniversalData S α σ ι d m hm)
    {X : Type} [TopologicalSpace X]
    (f : C(X, HomotopyFiber td.kMap (td.kMap (emBasepoint m)))) :
    InDomain S d.J m (cohomologyMap ((homotopyFiberProj _ _).comp f) m (ι.ι m)) := by
  intro r hr
  rw [hS.natural, ← td.hkMap ⟨r, Nat.lt_succ_of_le hr⟩]
  have hcomp :
      ((emProdProj m d.J ⟨r, Nat.lt_succ_of_le hr⟩).comp td.kMap).comp
        ((homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp f) =
      (emProdProj m d.J ⟨r, Nat.lt_succ_of_le hr⟩).comp
        ((td.kMap.comp (homotopyFiberProj td.kMap (td.kMap (emBasepoint m)))).comp f) := by
    ext _; rfl
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomp,
    cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_comp, LinearMap.comp_apply]
  have hnull := kMap_comp_proj_nullhomotopic td.kMap (td.kMap (emBasepoint m))
  have hpos : 1 ≤ m + 2 ^ r := by have := Nat.two_pow_pos r; omega
  have h0 := cohomologyMap_eq_zero_of_nullhomotopic hpos
    (cohomologyMap (emProdProj m d.J ⟨r, Nat.lt_succ_of_le hr⟩) (m + 2 ^ r) (ι.ι (m + 2 ^ r)))
    ⟨td.kMap (emBasepoint m), hnull⟩
  rw [h0, map_zero]

private lemma inDomain_cupProduct {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {J m₁ m₂ : ℕ} {X : Type} [TopologicalSpace X]
    {x₁ : SingCohomology X m₁} {x₂ : SingCohomology X m₂}
    (hx₁ : InDomain S J m₁ x₁) (hx₂ : InDomain S J m₂ x₂) :
    InDomain S J (m₁ + m₂) (cupProduct m₁ m₂ x₁ x₂) := by
  intro r hr
  rw [hS.sq_cartan (2 ^ r) m₁ m₂ x₁ x₂]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ 2 ^ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow_le : 2 ^ r ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hr
  by_cases hi0 : i = 0
  · subst hi0
    have hpos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
    have h2 := sq_eq_zero_of_inDomain hS hx₂ (2 ^ r) hpos hpow_le
    simp [h2]
  · have h1 := sq_eq_zero_of_inDomain hS hx₁ i (by omega) (by omega)
    simp [h1]

private lemma map_cast_sw_eq {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    {p q : ℕ} (hpq : p = q)
    (f : C(X, Y)) (sw : C(Y, Z)) (g : C(W, Z)) (swF : C(X, W))
    (hcomm : sw.comp f = g.comp swF)
    (x y : SingCohomology Z p)
    (hxy : cohomologyMap g p x = cohomologyMap g p y) :
    cohomologyMap f q (cohomologyCast hpq (cohomologyMap sw p x)) =
    cohomologyMap f q (cohomologyCast hpq (cohomologyMap sw p y)) := by
  have h1 : cohomologyMap f p (cohomologyMap sw p x) =
      cohomologyMap swF p (cohomologyMap g p x) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomm,
      cohomologyMap_comp, LinearMap.comp_apply]
  have h2 : cohomologyMap f p (cohomologyMap sw p y) =
      cohomologyMap swF p (cohomologyMap g p y) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomm,
      cohomologyMap_comp, LinearMap.comp_apply]
  rw [cohomologyMap_cast, cohomologyMap_cast, h1, h2, hxy]

private lemma assemble_cartan
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (op : CosetSecondaryOp S α σ z N hN J)
    {E₁ E₂ F₁ F₂ : Type} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    (i₁ : C(F₁, E₁)) (i₂ : C(F₂, E₂))
    {m₁ m₂ : ℕ}
    (u₁ : SingCohomology (E₁ × E₂) m₁) (u₂ : SingCohomology (E₁ × E₂) m₂)
    (φ₁ : SingCohomology (E₁ × E₂) (m₁ + (N - 1)))
    (φ₂ : SingCohomology (E₁ × E₂) (m₂ + (N - 1)))
    (u₂' : SingCohomology (E₂ × E₁) m₂) (u₁' : SingCohomology (E₂ × E₁) m₁)
    (φ₂' : SingCohomology (E₂ × E₁) (m₂ + (N - 1)))
    (φ₁' : SingCohomology (E₂ × E₁) (m₁ + (N - 1)))
    (hcup'_dom : InDomain S J (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁'))
    (hsw_u₁ : cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst :
        C(E₁ × E₂, E₂ × E₁)) m₁ u₁' = u₁)
    (hsw_u₂ : cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst :
        C(E₁ × E₂, E₂ × E₁)) m₂ u₂' = u₂)
    (hsw_φ₁ : cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst :
        C(E₁ × E₂, E₂ × E₁)) (m₁ + (N - 1)) φ₁' = φ₁)
    (hsw_φ₂ : cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst :
        C(E₁ × E₂, E₂ × E₁)) (m₂ + (N - 1)) φ₂' = φ₂)
    (c₁ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (N - 1)))
    (hc₁_ind : op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₁ ∈
        indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂))
    (hc₁_fib : cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) ((m₁ + m₂) + (N - 1)) c₁ =
        cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) ((m₁ + m₂) + (N - 1))
          (cohomologyCast (by omega : (m₁ + (N - 1)) + m₂ = (m₁ + m₂) + (N - 1))
              (cupProduct (m₁ + (N - 1)) m₂ φ₁ u₂) +
            cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
              (cupProduct m₁ (m₂ + (N - 1)) u₁ φ₂)))
    (c₂' : SingCohomology (E₂ × E₁) ((m₂ + m₁) + (N - 1)))
    (hc₂'_ind : op.val (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁') - c₂' ∈
        indeterminacy S α z N hN (X := E₂ × E₁) (m₂ + m₁))
    (hc₂'_fib : cohomologyMap (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) ((m₂ + m₁) + (N - 1)) c₂' =
        cohomologyMap (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) ((m₂ + m₁) + (N - 1))
          (cohomologyCast (by omega : (m₂ + (N - 1)) + m₁ = (m₂ + m₁) + (N - 1))
              (cupProduct (m₂ + (N - 1)) m₁ φ₂' u₁') +
            cohomologyCast (by omega : m₂ + (m₁ + (N - 1)) = (m₂ + m₁) + (N - 1))
              (cupProduct m₂ (m₁ + (N - 1)) u₂' φ₁')))
    (hkill : ∀ D₁ D₂ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (N - 1)),
        cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) ((m₁ + m₂) + (N - 1)) D₁ = 0 →
        cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂) ((m₁ + m₂) + (N - 1)) D₂ = 0 →
        D₁ - D₂ ∈ indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂) →
        D₁ ∈ indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂)) :
    op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) -
      (cohomologyCast (by omega : (m₁ + (N - 1)) + m₂ = (m₁ + m₂) + (N - 1))
          (cupProduct (m₁ + (N - 1)) m₂ φ₁ u₂) +
        cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
          (cupProduct m₁ (m₂ + (N - 1)) u₁ φ₂)) ∈
      indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂) := by
  let sw : C(E₁ × E₂, E₂ × E₁) := ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst
  let swF : C(E₁ × F₂, F₂ × E₁) := ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst
  have hadd : m₂ + m₁ = m₁ + m₂ := Nat.add_comm m₂ m₁
  have hdeg : (m₂ + m₁) + (N - 1) = (m₁ + m₂) + (N - 1) := congrArg (· + (N - 1)) hadd
  let c₂ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (N - 1)) :=
    cohomologyCast hdeg (cohomologyMap sw ((m₂ + m₁) + (N - 1)) c₂')
  let rhs : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (N - 1)) :=
    cohomologyCast (by omega : (m₁ + (N - 1)) + m₂ = (m₁ + m₂) + (N - 1))
        (cupProduct (m₁ + (N - 1)) m₂ φ₁ u₂) +
      cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
        (cupProduct m₁ (m₂ + (N - 1)) u₁ φ₂)
  let rhs' : SingCohomology (E₂ × E₁) ((m₂ + m₁) + (N - 1)) :=
    cohomologyCast (by omega : (m₂ + (N - 1)) + m₁ = (m₂ + m₁) + (N - 1))
        (cupProduct (m₂ + (N - 1)) m₁ φ₂' u₁') +
      cohomologyCast (by omega : m₂ + (m₁ + (N - 1)) = (m₂ + m₁) + (N - 1))
        (cupProduct m₂ (m₁ + (N - 1)) u₂' φ₁')
  have hsw_cup : cohomologyCast hadd (cohomologyMap sw (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁')) =
      cupProduct m₁ m₂ u₁ u₂ := by
    rw [cupProduct_natural, hsw_u₂, hsw_u₁, cupProduct_comm, cohomologyCast_comp]
    rfl
  have hnat_sw := cast_mem_indet hadd (op.natural sw (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁') hcup'_dom)
  rw [map_sub, ← op_val_cast op hadd, hsw_cup] at hnat_sw
  have hpull_ind :
      cohomologyCast hdeg (cohomologyMap sw ((m₂ + m₁) + (N - 1))
        (op.val (m₂ + m₁) (cupProduct m₂ m₁ u₂' u₁'))) - c₂ ∈
      indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂) := by
    have h := cast_mem_indet hadd (cohomologyMap_mem_indet hα sw hc₂'_ind)
    rw [map_sub, map_sub] at h
    exact h
  have hc₂_ind :
      op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₂ ∈
      indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂) := by
    have hsum := Submodule.add_mem _ hnat_sw hpull_ind
    simpa [sub_add_sub_cancel] using hsum
  have hsw_rhs : cohomologyCast hdeg (cohomologyMap sw ((m₂ + m₁) + (N - 1)) rhs') = rhs := by
    have ht1 : cohomologyCast hdeg (cohomologyMap sw ((m₂ + m₁) + (N - 1))
        (cohomologyCast (by omega : (m₂ + (N - 1)) + m₁ = (m₂ + m₁) + (N - 1))
          (cupProduct (m₂ + (N - 1)) m₁ φ₂' u₁'))) =
        cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
          (cupProduct m₁ (m₂ + (N - 1)) u₁ φ₂) := by
      rw [cohomologyMap_cast, cohomologyCast_comp, cupProduct_natural]
      change cohomologyCast _ (cupProduct (m₂ + (N - 1)) m₁
        (cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst) _ φ₂')
        (cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst) _ u₁')) = _
      rw [hsw_φ₂, hsw_u₁, cupProduct_comm, cohomologyCast_comp]
    have ht2 : cohomologyCast hdeg (cohomologyMap sw ((m₂ + m₁) + (N - 1))
        (cohomologyCast (by omega : m₂ + (m₁ + (N - 1)) = (m₂ + m₁) + (N - 1))
          (cupProduct m₂ (m₁ + (N - 1)) u₂' φ₁'))) =
        cohomologyCast (by omega : (m₁ + (N - 1)) + m₂ = (m₁ + m₂) + (N - 1))
          (cupProduct (m₁ + (N - 1)) m₂ φ₁ u₂) := by
      rw [cohomologyMap_cast, cohomologyCast_comp, cupProduct_natural]
      change cohomologyCast _ (cupProduct m₂ (m₁ + (N - 1))
        (cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst) _ u₂')
        (cohomologyMap (ContinuousMap.prodMk ContinuousMap.snd ContinuousMap.fst) _ φ₁')) = _
      rw [hsw_u₂, hsw_φ₁, cupProduct_comm, cohomologyCast_comp]
    simp only [rhs', rhs, map_add]
    rw [ht1, ht2]
    exact add_comm _ _
  have hcomm : sw.comp (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂) =
      (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)).comp swF := by
    ext x <;> rfl
  have hc₂_fib :
      cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂) ((m₁ + m₂) + (N - 1)) c₂ =
      cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂) ((m₁ + m₂) + (N - 1)) rhs := by
    rw [← hsw_rhs]
    exact map_cast_sw_eq hdeg (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂) sw
      (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) swF hcomm c₂' rhs' hc₂'_fib
  have hD₁_fib :
      cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) ((m₁ + m₂) + (N - 1))
        (c₁ - rhs) = 0 := by
    rw [map_sub, hc₁_fib, sub_self]
  have hD₂_fib :
      cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂) ((m₁ + m₂) + (N - 1))
        (c₂ - rhs) = 0 := by
    rw [map_sub, hc₂_fib, sub_self]
  have hD_diff : (c₁ - rhs) - (c₂ - rhs) ∈
      indeterminacy S α z N hN (X := E₁ × E₂) (m₁ + m₂) := by
    have hsub := Submodule.sub_mem _ hc₂_ind hc₁_ind
    have heq : (op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₂) -
        (op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₁) = (c₁ - rhs) - (c₂ - rhs) := by
      abel
    rwa [heq] at hsub
  have hD₁_ind := hkill (c₁ - rhs) (c₂ - rhs) hD₁_fib hD₂_fib hD_diff
  have hfinal := Submodule.add_mem _ hc₁_ind hD₁_ind
  simpa [sub_add_sub_cancel] using hfinal

theorem universalProductCartanModIndet : UniversalProductCartanModIndet := by
  intro S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  have hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
  have hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
  refine ⟨inDomain_cupProduct hS
    (inDomain_proj_comp hS (u.univ m₁ hm₁_pos) ContinuousMap.fst)
    (inDomain_proj_comp hS (u.univ m₂ hm₂_pos) ContinuousMap.snd), ?_⟩
  obtain ⟨c₁, hc₁_ind, hc₁_fib⟩ :=
    FiberLift.Basic.cartanProdFiberLift S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  obtain ⟨c₂', hc₂'_ind, hc₂'_fib⟩ :=
    FiberLift.Basic.cartanProdFiberLift S α σ hS hα hσ ι k hk d u m₂ m₁ hm₂ hm₁
  refine assemble_cartan hα u.op
    (homotopyFiberIncl (u.univ m₁ hm₁_pos).kMap (emBasepoint m₁))
    (homotopyFiberIncl (u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))
    _ _ _ _ _ _ _ _
    (inDomain_cupProduct hS
      (inDomain_proj_comp hS (u.univ m₂ hm₂_pos) ContinuousMap.fst)
      (inDomain_proj_comp hS (u.univ m₁ hm₁_pos) ContinuousMap.snd))
    ?_ ?_ ?_ ?_ c₁ hc₁_ind hc₁_fib c₂' hc₂'_ind hc₂'_fib
    (KunnethKill.Basic.cartanProdKunnethKill S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂)
  · rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; congr 1
  · rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; congr 1
  · rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; congr 1
  · rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; congr 1

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Basic
