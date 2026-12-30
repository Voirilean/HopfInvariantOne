import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Comb.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM`

Proves `Step23EM16DimBound` (`dim_{ℤ₂} H^{32}(K(ℤ₂, 16); ℤ₂) ≤ dim_{ℤ₂} A_{16}`) by composing:
1. `geomRealUnitCohom (emSimpSet 16) 32 : SingCohomology (emSpace 16) 32 →ₗ SimpCohomology (emSimpSet 16) 32`
   (bijective by `geomRealCohomIso`).
2. `EMSimpCartanDimBound16` from
   `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM_CARTAN`, giving a linear injection
   `SimpCohomology (emSimpSet 16) 32 →ₗ (CartanMonomial 16 32 → ZMod 2)`.
3. `CartanMonomial16Deg32Equiv` from
   `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM_COMB`, giving a bijection
   `CartanMonomial 16 32 ≃ AdmissibleSeq 16`.
4. Linear independence of the Serre–Cartan admissible monomials `Sq^I` (`I : AdmissibleSeq 16`)
   in `steenrodDegreePiece 16` from `M1` (`steenrod_admissible_linearIndependent 16`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit

private lemma isAdmissible_pos : ∀ {L : List ℕ}, IsAdmissible L → ∀ x ∈ L, 1 ≤ x
  | [], _, _, hx => nomatch hx
  | [a], h, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact h
  | a :: b :: rest, h, x, hx => by
    have hrest := isAdmissible_pos h.2
    rcases List.mem_cons.mp hx with rfl | hx'
    · have ha : x ≥ 2 * b := h.1
      have hb : 1 ≤ b := hrest b (by simp)
      omega
    · exact hrest x hx'

private lemma length_le_sum_of_pos : ∀ {L : List ℕ}, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum
  | [], _ => le_rfl
  | a :: rest, h => by
    have ha : 1 ≤ a := h a (by simp)
    have hrest : rest.length ≤ rest.sum :=
      length_le_sum_of_pos (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma finite_admissibleSeq (n : ℕ) : Finite (AdmissibleSeq n) := by
  let enc : AdmissibleSeq n → (Fin (n + 1) → Option (Fin (n + 1))) := fun I i =>
    if h : i.1 < I.1.length then
      some ⟨I.1.get ⟨i.1, h⟩, by
        have hmem : I.1.get ⟨i.1, h⟩ ∈ I.1 := List.get_mem I.1 ⟨i.1, h⟩
        have hle : I.1.get ⟨i.1, h⟩ ≤ I.1.sum := List.le_sum_of_mem hmem
        have hsum := I.2.2
        omega⟩
    else
      none
  refine Finite.of_injective enc ?_
  intro I J hIJ
  have hlenI : I.1.length ≤ n := by
    have := length_le_sum_of_pos (isAdmissible_pos I.2.1)
    have := I.2.2
    omega
  have hlenJ : J.1.length ≤ n := by
    have := length_le_sum_of_pos (isAdmissible_pos J.2.1)
    have := J.2.2
    omega
  have hlen : I.1.length = J.1.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEq := congrFun hIJ ⟨I.1.length, by omega⟩
      simp [enc, hlt] at hEq
    · have hEq := congrFun hIJ ⟨J.1.length, by omega⟩
      simp [enc, hgt] at hEq
  apply Subtype.ext
  refine List.ext_get hlen fun i hi₁ hi₂ => ?_
  have hEq := congrFun hIJ ⟨i, by omega⟩
  simp only [enc, hi₁, hi₂, dite_true, Option.some.injEq, Fin.mk.injEq] at hEq
  exact hEq

theorem step23EM16DimBound : Step23EM16DimBound := by
  have h_iso : Function.Bijective (geomRealUnitCohom (emSimpSet 16) 32) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (emSimpSet 16) 32
  obtain ⟨f_cartan, hf_cartan⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Basic.emSimpCartanDimBound16
  obtain ⟨e_comb⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Comb.Basic.cartanMonomial16Deg32Equiv
  haveI : Finite (AdmissibleSeq 16) := finite_admissibleSeq 16
  letI : Fintype (AdmissibleSeq 16) := Fintype.ofFinite (AdmissibleSeq 16)
  let e_lin : (CartanMonomial 16 32 → ZMod 2) →ₗ[ZMod 2] (AdmissibleSeq 16 → ZMod 2) :=
    { toFun := fun g a => g (e_comb.symm a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he_lin : Function.Injective e_lin := by
    intro g₁ g₂ h
    funext m
    have hm := congrFun h (e_comb m)
    simpa [e_lin] using hm
  let v : AdmissibleSeq 16 → ↥(steenrodDegreePiece 16) := fun I =>
    ⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩
  have hv : LinearIndependent (ZMod 2) v :=
    HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_linearIndependent 16
  let emb : (AdmissibleSeq 16 → ZMod 2) →ₗ[ZMod 2] ↥(steenrodDegreePiece 16) :=
    { toFun := fun g => ∑ I : AdmissibleSeq 16, g I • v I
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hemb : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hall := (linearIndependent_iff'.mp hv) Finset.univ g hg
    funext I
    exact hall I (Finset.mem_univ I)
  refine ⟨emb.comp (e_lin.comp (f_cartan.comp (geomRealUnitCohom (emSimpSet 16) 32))), ?_⟩
  exact hemb.comp (he_lin.comp (hf_cartan.comp h_iso.1))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Basic
