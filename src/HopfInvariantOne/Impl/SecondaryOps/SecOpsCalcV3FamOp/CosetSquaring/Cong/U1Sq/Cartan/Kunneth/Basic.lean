import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Ker.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Sphere.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Factor.Basic

/-!
# Reduction of `CartanProdKunnethKill` to `Ker`, `Sphere`, and `Factor`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Helpers

noncomputable section

private lemma decomp_left_ker
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
    (u : UniversalCosetOp S α σ ι k hk d)
    (m₁ m₂ : ℕ) (hm₁ : 2 ^ k + 1 < m₁) (_hm₂ : 2 ^ k + 1 < m₂)
    (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂)
    (hker₁ :
      let k₁ := (u.univ m₁ hm₁_pos).kMap
      let E₁ := HomotopyFiber k₁ (k₁ (emBasepoint m₁))
      let p₁ := homotopyFiberProj k₁ (k₁ (emBasepoint m₁))
      let i₁ := homotopyFiberIncl k₁ (emBasepoint m₁)
      (∀ x : SingCohomology E₁ 0, x ∈ Submodule.span (ZMod 2) {cohomologyOne E₁}) ∧
      (∀ q : ℕ, 1 ≤ q → q < m₁ → Subsingleton (SingCohomology E₁ q)) ∧
      (∀ x : SingCohomology E₁ m₁, cohomologyMap i₁ m₁ x = 0 →
        x ∈ Submodule.span (ZMod 2) {cohomologyMap p₁ m₁ (ι.ι m₁)}) ∧
      (∀ q : ℕ, m₁ < q → q ≤ m₁ + 2 ^ k →
        ∀ x : SingCohomology E₁ q, cohomologyMap i₁ q x = 0 → x = 0))
    (hker₂ :
      let k₂ := (u.univ m₂ hm₂_pos).kMap
      let E₂ := HomotopyFiber k₂ (k₂ (emBasepoint m₂))
      (∀ x : SingCohomology E₂ 0, x ∈ Submodule.span (ZMod 2) {cohomologyOne E₂}) ∧
      (∀ q : ℕ, 1 ≤ q → q < m₂ → Subsingleton (SingCohomology E₂ q)))
    {D : SingCohomology
      (HomotopyFiber (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁)) ×
       HomotopyFiber (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂)))
      ((m₁ + m₂) + (d.N - 1))}
    (hmem : D ∈ Submodule.span (ZMod 2)
      { w | ∃ (p q : ℕ) (hpq : p + q = (m₁ + m₂) + (d.N - 1))
          (a : SingCohomology
            (HomotopyFiber (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁))) p)
          (b : SingCohomology
            (HomotopyFiber (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))) q),
          cohomologyMap (homotopyFiberIncl (u.univ m₁ hm₁_pos).kMap (emBasepoint m₁)) p a = 0 ∧
          w = cohomologyCast hpq (crossProd p q a b) }) :
    let k₁ := (u.univ m₁ hm₁_pos).kMap
    let k₂ := (u.univ m₂ hm₂_pos).kMap
    let E₁ := HomotopyFiber k₁ (k₁ (emBasepoint m₁))
    let E₂ := HomotopyFiber k₂ (k₂ (emBasepoint m₂))
    let u₁₀ : SingCohomology E₁ m₁ :=
      cohomologyMap (homotopyFiberProj k₁ (k₁ (emBasepoint m₁))) m₁ (ι.ι m₁)
    ∃ (b₁ : SingCohomology E₂ (m₂ + (d.N - 1)))
      (a₁ : SingCohomology E₁ ((m₁ + m₂) + (d.N - 1))),
      D = cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
            (crossProd m₁ (m₂ + (d.N - 1)) u₁₀ b₁) +
          cohomologyCast (Nat.add_zero _)
            (crossProd ((m₁ + m₂) + (d.N - 1)) 0 a₁ (cohomologyOne E₂)) := by
  intro k₁ k₂ E₁ E₂ u₁₀
  have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
  let pt₁ : Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin (d.J + 1), emSpace (m₁ + 2 ^ j.1)) (k₁ (emBasepoint m₁)) :=
    ⟨ContinuousMap.const unitInterval (k₁ (emBasepoint m₁)), rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z _ =>
      ∃ (b₁ : SingCohomology E₂ (m₂ + (d.N - 1)))
        (a₁ : SingCohomology E₁ ((m₁ + m₂) + (d.N - 1))),
        z = cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
              (crossProd m₁ (m₂ + (d.N - 1)) u₁₀ b₁) +
            cohomologyCast (Nat.add_zero _)
              (crossProd ((m₁ + m₂) + (d.N - 1)) 0 a₁ (cohomologyOne E₂)))
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨p, q, hpq, a, b, hia, rfl⟩
    by_cases hp0 : p = 0
    · subst hp0
      have ha0 : a = 0 := ker_zero_of_span_one pt₁ _ a (hker₁.1 a) hia
      refine ⟨0, 0, ?_⟩
      simp [ha0, crossProd_zero_left, crossProd_zero_right]
    · by_cases hplt : p < m₁
      · haveI : Subsingleton (SingCohomology E₁ p) := hker₁.2.1 p (by omega) hplt
        have ha0 : a = 0 := Subsingleton.elim a 0
        refine ⟨0, 0, ?_⟩
        simp [ha0, crossProd_zero_left, crossProd_zero_right]
      · by_cases hpeq : p = m₁
        · subst hpeq
          have hqeq : q = m₂ + (d.N - 1) := by omega
          subst hqeq
          have hasp := hker₁.2.2.1 a hia
          rw [Submodule.mem_span_singleton] at hasp
          rcases hasp with ⟨c, rfl⟩
          refine ⟨c • b, 0, ?_⟩
          simp [crossProd_smul_left, crossProd_smul_right, crossProd_zero_left]; rfl
        · by_cases hple : p ≤ m₁ + 2 ^ k
          · have ha0 : a = 0 := hker₁.2.2.2 p (by omega) hple a hia
            refine ⟨0, 0, ?_⟩
            simp [ha0, crossProd_zero_left, crossProd_zero_right]
          · by_cases hq0 : q = 0
            · subst hq0
              have hpeq' : p = (m₁ + m₂) + (d.N - 1) := by omega
              subst hpeq'
              have hbsp := hker₂.1 b
              rw [Submodule.mem_span_singleton] at hbsp
              rcases hbsp with ⟨c, rfl⟩
              refine ⟨0, c • a, ?_⟩
              simp [crossProd_smul_left, crossProd_smul_right, crossProd_zero_right]; rfl
            · have hqlt : q < m₂ := by omega
              haveI : Subsingleton (SingCohomology E₂ q) := hker₂.2 q (by omega) hqlt
              have hb0 : b = 0 := Subsingleton.elim b 0
              refine ⟨0, 0, ?_⟩
              simp [hb0, crossProd_zero_left, crossProd_zero_right]
  · refine ⟨0, 0, ?_⟩
    simp [crossProd_zero_left, crossProd_zero_right]
  · rintro x y _ _ ⟨b₁, a₁, rfl⟩ ⟨b₂, a₂, rfl⟩
    refine ⟨b₁ + b₂, a₁ + a₂, ?_⟩
    simp only [crossProd_add_left, crossProd_add_right, map_add]
    abel
  · rintro c x _ ⟨b₁, a₁, rfl⟩
    refine ⟨c • b₁, c • a₁, ?_⟩
    simp only [crossProd_smul_left, crossProd_smul_right, map_smul, smul_add]

private lemma a1_cross_one_mem_indet
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N)
    {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (m₁ m₂ : ℕ) (hm₂_pos : 1 ≤ m₂) (e₂₀ : X₂)
    (u₁₀ : SingCohomology X₁ m₁) (u₂₀ : SingCohomology X₂ m₂)
    (b₁ : SingCohomology X₂ (m₂ + (N - 1))) (a₁ : SingCohomology X₁ ((m₁ + m₂) + (N - 1)))
    (a₂ : SingCohomology X₁ (m₁ + (N - 1))) (b₂ : SingCohomology X₂ ((m₁ + m₂) + (N - 1)))
    (D₁ D₂ : SingCohomology (X₁ × X₂) ((m₁ + m₂) + (N - 1)))
    (hD₁_eq : D₁ = cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
          (crossProd m₁ (m₂ + (N - 1)) u₁₀ b₁) +
        cohomologyCast (Nat.add_zero _)
          (crossProd ((m₁ + m₂) + (N - 1)) 0 a₁ (cohomologyOne X₂)))
    (hD₂_eq : D₂ = cohomologyCast (by omega : (m₁ + (N - 1)) + m₂ = (m₁ + m₂) + (N - 1))
          (crossProd (m₁ + (N - 1)) m₂ a₂ u₂₀) +
        cohomologyCast (Nat.zero_add _)
          (crossProd 0 ((m₁ + m₂) + (N - 1)) (cohomologyOne X₁) b₂))
    (hdiff : D₁ - D₂ ∈ indeterminacy S α z N hN (m₁ + m₂)) :
    cohomologyCast (Nat.add_zero _)
      (crossProd ((m₁ + m₂) + (N - 1)) 0 a₁ (cohomologyOne X₂)) ∈
      indeterminacy S α z N hN (X := X₁ × X₂) (m₁ + m₂) := by
  let slice₁ : C(X₁, X₁ × X₂) := ⟨fun x => (x, e₂₀), continuous_id.prod_mk continuous_const⟩
  have hslice_indet := indet_natural hα hN slice₁ (m₁ + m₂) hdiff
  have hslice_cross : ∀ (p q : ℕ) (x : SingCohomology X₁ p) (y : SingCohomology X₂ q),
      cohomologyMap slice₁ (p + q) (crossProd p q x y) =
        cupProduct p q x (cohomologyMap (ContinuousMap.const X₁ e₂₀) q y) := by
    intro p q x y
    simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
    have h1 : (ContinuousMap.fst : C(X₁ × X₂, X₁)).comp slice₁ = ContinuousMap.id X₁ := by
      ext e; rfl
    have h2 : (ContinuousMap.snd : C(X₁ × X₂, X₂)).comp slice₁ = ContinuousMap.const X₁ e₂₀ := by
      ext e; rfl
    rw [h1, h2, cohomologyMap_id]
  have ha₁_eq : cohomologyMap slice₁ ((m₁ + m₂) + (N - 1)) (D₁ - D₂) = a₁ := by
    rw [sub_eq_add_coho, hD₁_eq, hD₂_eq, map_add, map_add, map_add,
      cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
      hslice_cross, hslice_cross, hslice_cross, hslice_cross,
      cohomologyMap_const_eq_zero e₂₀ (m₂ + (N - 1)) (by omega),
      cohomologyMap_const_eq_zero e₂₀ m₂ (by omega),
      cohomologyMap_const_eq_zero e₂₀ ((m₁ + m₂) + (N - 1)) (by omega),
      cohomologyMap_one]
    simp only [map_zero, zero_add, add_zero, (cupProduct_one X₁ _ a₁).2]
    exact cohomologyCast_rfl _
  have ha₁_indet : a₁ ∈ indeterminacy S α z N hN (m₁ + m₂) := by
    rw [← ha₁_eq]; exact hslice_indet
  have heq : cohomologyCast (Nat.add_zero _)
      (crossProd ((m₁ + m₂) + (N - 1)) 0 a₁ (cohomologyOne X₂)) =
      cohomologyMap (ContinuousMap.fst : C(X₁ × X₂, X₁)) ((m₁ + m₂) + (N - 1)) a₁ := by
    simp only [crossProd, cohomologyMap_one, (cupProduct_one (X₁ × X₂) _ _).2]
    exact cohomologyCast_rfl _
  rw [heq]
  exact indet_natural hα hN ContinuousMap.fst (m₁ + m₂) ha₁_indet

private lemma b1_mem_indet
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} (hN : FreeHomogDeg z N) (hN_pos : 1 ≤ N - 1)
    {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (m₁ m₂ : ℕ) (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂)
    (u₁₀ : SingCohomology X₁ m₁) (u₂₀ : SingCohomology X₂ m₂)
    (b₁ : SingCohomology X₂ (m₂ + (N - 1))) (a₁ : SingCohomology X₁ ((m₁ + m₂) + (N - 1)))
    (a₂ : SingCohomology X₁ (m₁ + (N - 1))) (b₂ : SingCohomology X₂ ((m₁ + m₂) + (N - 1)))
    (D₁ D₂ : SingCohomology (X₁ × X₂) ((m₁ + m₂) + (N - 1)))
    (hD₁_eq : D₁ = cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
          (crossProd m₁ (m₂ + (N - 1)) u₁₀ b₁) +
        cohomologyCast (Nat.add_zero _)
          (crossProd ((m₁ + m₂) + (N - 1)) 0 a₁ (cohomologyOne X₂)))
    (hD₂_eq : D₂ = cohomologyCast (by omega : (m₁ + (N - 1)) + m₂ = (m₁ + m₂) + (N - 1))
          (crossProd (m₁ + (N - 1)) m₂ a₂ u₂₀) +
        cohomologyCast (Nat.zero_add _)
          (crossProd 0 ((m₁ + m₂) + (N - 1)) (cohomologyOne X₁) b₂))
    (hdiff : D₁ - D₂ ∈ indeterminacy S α z N hN (m₁ + m₂)) (s₁ : C(Sphere m₁, X₁))
    (hsph_fact :
      let g := cohomologyMap s₁ m₁ u₁₀
      (∀ (n : ℕ) (hmle : m₁ ≤ n) (w : SingCohomology (Sphere m₁ × X₂) n),
        ∃ (y₀ : SingCohomology X₂ n) (y₁ : SingCohomology X₂ (n - m₁)),
          w = cohomologyCast (Nat.zero_add n) (crossProd 0 n (cohomologyOne (Sphere m₁)) y₀) +
              cohomologyCast (by omega : m₁ + (n - m₁) = n) (crossProd m₁ (n - m₁) g y₁)) ∧
      (∀ (n : ℕ) (hmle : m₁ ≤ n) (y₀ : SingCohomology X₂ n) (y₁ : SingCohomology X₂ (n - m₁)),
        cohomologyCast (Nat.zero_add n) (crossProd 0 n (cohomologyOne (Sphere m₁)) y₀) +
          cohomologyCast (by omega : m₁ + (n - m₁) = n) (crossProd m₁ (n - m₁) g y₁) = 0 →
        y₁ = 0)) :
    b₁ ∈ indeterminacy S α z N hN m₂ := by
  let g : SingCohomology (Sphere m₁) m₁ := cohomologyMap s₁ m₁ u₁₀
  let f_sph : C(Sphere m₁ × X₂, X₁ × X₂) := ContinuousMap.prodMap s₁ (ContinuousMap.id X₂)
  have hsph_indet := indet_natural hα hN f_sph (m₁ + m₂) hdiff
  have hsph_eq :
      cohomologyMap f_sph ((m₁ + m₂) + (N - 1)) (D₁ - D₂) =
        cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
          (crossProd m₁ (m₂ + (N - 1)) g b₁) +
        cohomologyCast (Nat.zero_add _)
          (crossProd 0 ((m₁ + m₂) + (N - 1)) (cohomologyOne (Sphere m₁)) b₂) := by
    rw [sub_eq_add_coho, hD₁_eq, hD₂_eq, map_add, map_add, map_add,
      cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
      crossProd_natural, crossProd_natural, crossProd_natural, crossProd_natural,
      cohomologyMap_id, cohomologyMap_id, cohomologyMap_id, cohomologyMap_id, cohomologyMap_one]
    haveI : Subsingleton (SingCohomology (Sphere m₁) ((m₁ + m₂) + (N - 1))) :=
      (sphere_cohomology m₁ hm₁_pos ((m₁ + m₂) + (N - 1))).2 (by omega) (by omega)
    haveI : Subsingleton (SingCohomology (Sphere m₁) (m₁ + (N - 1))) :=
      (sphere_cohomology m₁ hm₁_pos (m₁ + (N - 1))).2 (by omega) (by omega)
    rw [Subsingleton.elim (cohomologyMap s₁ ((m₁ + m₂) + (N - 1)) a₁) 0,
      Subsingleton.elim (cohomologyMap s₁ (m₁ + (N - 1)) a₂) 0,
      crossProd_zero_left, crossProd_zero_left, map_zero, map_zero, add_zero, zero_add]
  obtain ⟨y₀, y₁, hy₁_indet, hdecomp_eq⟩ := indet_sphere_prod_decomp hS hα hN m₁ m₂ hm₁_pos g
    hsph_fact.1 hsph_indet
  rw [hsph_eq] at hdecomp_eq
  have hzero_comb :
      cohomologyCast (Nat.zero_add _)
        (crossProd 0 ((m₁ + m₂) + (N - 1)) (cohomologyOne (Sphere m₁)) (b₂ + y₀)) +
      cohomologyCast (by omega : m₁ + ((m₁ + m₂) + (N - 1) - m₁) = (m₁ + m₂) + (N - 1))
        (crossProd m₁ ((m₁ + m₂) + (N - 1) - m₁) g
          (cohomologyCast (by omega : m₂ + (N - 1) = (m₁ + m₂) + (N - 1) - m₁) (b₁ + y₁))) = 0 := by
    have hcast_g :
        cohomologyCast (by omega : m₁ + ((m₁ + m₂) + (N - 1) - m₁) = (m₁ + m₂) + (N - 1))
          (crossProd m₁ ((m₁ + m₂) + (N - 1) - m₁) g
            (cohomologyCast (by omega : m₂ + (N - 1) = (m₁ + m₂) + (N - 1) - m₁) (b₁ + y₁))) =
        cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
          (crossProd m₁ (m₂ + (N - 1)) g (b₁ + y₁)) := by
      simp only [crossProd, cohomologyMap_cast, cupProduct_cast_right, cohomologyCast_trans]
    rw [hcast_g]
    have hsum :
        (cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
            (crossProd m₁ (m₂ + (N - 1)) g b₁) +
          cohomologyCast (Nat.zero_add _)
            (crossProd 0 ((m₁ + m₂) + (N - 1)) (cohomologyOne (Sphere m₁)) b₂)) +
        (cohomologyCast (Nat.zero_add _)
            (crossProd 0 ((m₁ + m₂) + (N - 1)) (cohomologyOne (Sphere m₁)) y₀) +
          cohomologyCast (by omega : m₁ + (m₂ + (N - 1)) = (m₁ + m₂) + (N - 1))
            (crossProd m₁ (m₂ + (N - 1)) g y₁)) = 0 := by
      rw [hdecomp_eq, add_self_eq_zero_coho]
    rw [← hsum]
    simp only [crossProd_add_right, map_add]
    abel
  have hdiff_b₁ := hsph_fact.2 ((m₁ + m₂) + (N - 1)) (by omega) (b₂ + y₀)
    (cohomologyCast (by omega : m₂ + (N - 1) = (m₁ + m₂) + (N - 1) - m₁) (b₁ + y₁)) hzero_comb
  have hb₁_eq_y₁ : b₁ = y₁ := by
    have h0 : b₁ + y₁ = 0 := (cohomologyCast _).injective (by rw [hdiff_b₁, map_zero])
    exact eq_of_add_eq_zero_coho h0
  exact hb₁_eq_y₁ ▸ hy₁_indet

theorem cartanProdKunnethKill : CartanProdKunnethKill := by
  intro S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  intro hm₁_pos hm₂_pos E₁ E₂ i₁ i₂ D₁ D₂ hD₁ hD₂ hdiff
  have hker₁ := Ker.Basic.universalFiberKerZero S α σ hS hα hσ ι k hk d u m₁ hm₁
  have hker₂ := Ker.Basic.universalFiberKerZero S α σ hS hα hσ ι k hk d u m₂ hm₂
  have hfact := Factor.Basic.prodFiberKerFactor
  have hD₁_mem := hfact.1 S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂ ((m₁ + m₂) + (d.N - 1)) D₁ hD₁
  obtain ⟨b₁, a₁, hD₁_eq⟩ := decomp_left_ker ι k hk d u m₁ m₂ hm₁ hm₂ hm₁_pos hm₂_pos
    hker₁ ⟨hker₂.1, hker₂.2.1⟩ hD₁_mem
  have hD₂_swap_ker :
      cohomologyMap (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) ((m₂ + m₁) + (d.N - 1))
        (cohomologyCast (by omega : (m₁ + m₂) + (d.N - 1) = (m₂ + m₁) + (d.N - 1))
          (cohomologyMap (swapProd E₂ E₁) ((m₁ + m₂) + (d.N - 1)) D₂)) = 0 := by
    rw [cohomologyMap_cast, ← cohomologyMap_comp]
    have hcomm : (swapProd E₂ E₁).comp (ContinuousMap.prodMap i₂ (ContinuousMap.id E₁)) =
        (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂).comp
          (swapProd (Specs.SecOpsCosetModelSplit.LoopSpace _ ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))) E₁) := by
      ext p <;> rfl
    rw [hcomm, cohomologyMap_comp, hD₂, map_zero, map_zero]
  have hD₂_swap_mem := hfact.1 S α σ hS hα hσ ι k hk d u m₂ m₁ hm₂ hm₁
    ((m₂ + m₁) + (d.N - 1)) _ hD₂_swap_ker
  obtain ⟨a₂, b₂', hD₂_swap_eq⟩ := decomp_left_ker ι k hk d u m₂ m₁ hm₂ hm₁ hm₂_pos hm₁_pos
    hker₂ ⟨hker₁.1, hker₁.2.1⟩ hD₂_swap_mem
  let u₁₀ : SingCohomology E₁ m₁ :=
    cohomologyMap (homotopyFiberProj _ _) m₁ (ι.ι m₁)
  let u₂₀ : SingCohomology E₂ m₂ :=
    cohomologyMap (homotopyFiberProj _ _) m₂ (ι.ι m₂)
  let b₂ : SingCohomology E₂ ((m₁ + m₂) + (d.N - 1)) :=
    cohomologyCast (by omega : (m₂ + m₁) + (d.N - 1) = (m₁ + m₂) + (d.N - 1)) b₂'
  have hD₂_eq :
      D₂ = cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
            (crossProd (m₁ + (d.N - 1)) m₂ a₂ u₂₀) +
          cohomologyCast (Nat.zero_add _)
            (crossProd 0 ((m₁ + m₂) + (d.N - 1)) (cohomologyOne E₁) b₂) := by
    have hsw : (swapProd E₂ E₁).comp (swapProd E₁ E₂) = ContinuousMap.id (E₁ × E₂) := by
      ext p <;> rfl
    have h1 := congrArg (cohomologyMap (swapProd E₁ E₂) ((m₂ + m₁) + (d.N - 1))) hD₂_swap_eq
    rw [cohomologyMap_cast, ← cohomologyMap_comp, hsw, cohomologyMap_id] at h1
    have h2 := congrArg (cohomologyCast (by omega : (m₂ + m₁) + (d.N - 1) = (m₁ + m₂) + (d.N - 1))) h1
    rw [cohomologyCast_trans, cohomologyCast_rfl] at h2
    rw [h2, map_add, map_add, cohomologyMap_cast, cohomologyMap_cast,
      crossProd_swapProd, crossProd_swapProd, cohomologyCast_trans, cohomologyCast_trans,
      cohomologyCast_trans, cohomologyCast_trans]
    congr 1
    unfold b₂
    simp only [crossProd, cohomologyMap_cast, cupProduct_cast_right, cohomologyCast_trans]
    rfl
  let e₂₀ : E₂ := ⟨(emBasepoint m₂, ContinuousMap.const unitInterval ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))),
    rfl, rfl⟩
  have ha₁_cross_indet := a1_cross_one_mem_indet hα d.hN m₁ m₂ hm₂_pos e₂₀
    u₁₀ u₂₀ b₁ a₁ a₂ b₂ D₁ D₂ hD₁_eq hD₂_eq hdiff
  obtain ⟨s₁, hs₁⟩ := Sphere.Basic.universalFiberSphereSection S α σ hS hα hσ ι k hk d u m₁ hm₁
  have hg_ne : cohomologyMap s₁ m₁ u₁₀ ≠ 0 := by
    simpa [u₁₀, cohomologyMap_comp] using hs₁
  have hN_pos : 1 ≤ d.N - 1 := by rw [d.hNk]; have := Nat.two_pow_pos k; omega
  have hb₁_indet := b1_mem_indet hS hα d.hN hN_pos m₁ m₂ hm₁_pos hm₂_pos
    u₁₀ u₂₀ b₁ a₁ a₂ b₂ D₁ D₂ hD₁_eq hD₂_eq hdiff s₁ (hfact.2 (Y := E₂) m₁ hm₁_pos _ hg_ne)
  have hu₁₀_sq : ∀ j : ℕ, 0 < j → j ≤ d.N - 1 → S.sq j m₁ u₁₀ = 0 := by
    intro j hj hle
    have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
    exact univ_sq_eq_zero hS hα ι k hk d u m₁ hm₁_pos j hj (hN ▸ hle)
  have hu₁₀_cross_indet :=
    crossProd_mem_indet_of_sq_zero hS hα d.hN m₁ m₂ u₁₀ hu₁₀_sq hb₁_indet
  rw [hD₁_eq]
  exact Submodule.add_mem _ hu₁₀_cross_indet ha₁_cross_indet

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic
