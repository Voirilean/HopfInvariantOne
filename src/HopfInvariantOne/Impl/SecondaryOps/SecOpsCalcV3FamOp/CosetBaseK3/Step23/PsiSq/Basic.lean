import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.E8Low.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Kunneth.Basic

/-! # Reduction assembly for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ` -/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet

private lemma w_decomp {S : SteenrodSquareOperations} {E₈ : Type} [TopologicalSpace E₈]
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (g₈ : C(GeomReal (singSimpSet CP.space), E₈))
    (hE8 : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → Subsingleton (SingCohomology E₈ k))
    (hDeg10 : ∀ w : SingCohomology E₈ 10, cohomologyMap g₈ 10 w = 0)
    (hKun20 : crossProdSpan E₈ E₈ 20 = ⊤)
    (x : SingCohomology (E₈ × E₈) 20) :
    let CP' := GeomReal (singSimpSet CP.space)
    let q := geomRealCounit CP.space
    let y₁₀ := cohomologyMap q 20 (cupPowEven CP.y 10)
    let u₁₂ := cohomologyMap q 12 (cupPowEven CP.y 6)
    let v₈ := cohomologyMap q 8 (cupPowEven CP.y 4)
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      cohomologyMap (ContinuousMap.prodMap g₈ g₈) 20 x =
        c₁ • crossProd 20 0 y₁₀ (cohomologyOne CP') +
        c₂ • cohomologyCast (by omega : 0 + 20 = 20) (crossProd 0 20 (cohomologyOne CP') y₁₀) +
        c₃ • crossProd 12 8 u₁₂ v₈ +
        c₄ • cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂) := by
  intro CP' q y₁₀ u₁₂ v₈
  let e₁ : SingCohomology (CP' × CP') 20 := crossProd 20 0 y₁₀ (cohomologyOne CP')
  let e₂ : SingCohomology (CP' × CP') 20 :=
    cohomologyCast (by omega : 0 + 20 = 20) (crossProd 0 20 (cohomologyOne CP') y₁₀)
  let e₃ : SingCohomology (CP' × CP') 20 := crossProd 12 8 u₁₂ v₈
  let e₄ : SingCohomology (CP' × CP') 20 :=
    cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)
  have hx_mem : x ∈ crossProdSpan E₈ E₈ 20 := by rw [hKun20]; trivial
  have hmem : cohomologyMap (ContinuousMap.prodMap g₈ g₈) 20 x ∈
      Submodule.span (ZMod 2) ({e₁, e₂, e₃, e₄} : Set (SingCohomology (CP' × CP') 20)) := by
    refine Submodule.span_induction
      (p := fun z _ => cohomologyMap (ContinuousMap.prodMap g₈ g₈) 20 z ∈
        Submodule.span (ZMod 2) ({e₁, e₂, e₃, e₄} : Set (SingCohomology (CP' × CP') 20)))
      ?_ (by dsimp only; rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by dsimp only at ha hb ⊢; rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by dsimp only at ha ⊢; rw [map_smul]; exact Submodule.smul_mem _ c ha) hx_mem
    rintro _ ⟨p, k, hpk, a, b, rfl⟩
    rw [cohomologyMap_cast, crossProd_natural]
    by_cases hpv : 1 ≤ p ∧ p ≤ 7
    · haveI := hE8 p hpv.1 hpv.2
      rw [Subsingleton.elim a 0, map_zero]
      simp only [crossProd, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · by_cases hkv : 1 ≤ k ∧ k ≤ 7
      · haveI := hE8 k hkv.1 hkv.2
        rw [Subsingleton.elim b 0, map_zero]
        simp only [crossProd, map_zero]
        exact Submodule.zero_mem _
      · have hcases : (p = 20 ∧ k = 0) ∨ (p = 0 ∧ k = 20) ∨ (p = 12 ∧ k = 8) ∨
            (p = 8 ∧ k = 12) ∨ (p = 9 ∧ k = 11) ∨ (p = 11 ∧ k = 9) ∨ (p = 10 ∧ k = 10) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases cp'_even_dichotomy hCP 10 (cohomologyMap g₈ 20 a) with h0 | h1
          · rw [h0]; simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
          · rcases cp'_even_dichotomy hCP 0 (cohomologyMap g₈ 0 b) with h0' | h1'
            · rw [h0']; simp only [crossProd, map_zero]; exact Submodule.zero_mem _
            · have h1'' : cohomologyMap g₈ 0 b = cohomologyOne CP' := by
                rw [h1']; exact cohomologyMap_one (geomRealCounit CP.space)
              rw [h1, h1'', cohomologyCast_rfl]
              exact Submodule.subset_span (Or.inl rfl)
        · rcases cp'_even_dichotomy hCP 0 (cohomologyMap g₈ 0 a) with h0 | h1
          · rw [h0]; simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
          · rcases cp'_even_dichotomy hCP 10 (cohomologyMap g₈ 20 b) with h0' | h1'
            · rw [h0']; simp only [crossProd, map_zero]; exact Submodule.zero_mem _
            · have h1'' : cohomologyMap g₈ 0 a = cohomologyOne CP' := by
                rw [h1]; exact cohomologyMap_one (geomRealCounit CP.space)
              rw [h1'', h1']
              exact Submodule.subset_span (Or.inr (Or.inl rfl))
        · rcases cp'_even_dichotomy hCP 6 (cohomologyMap g₈ 12 a) with h0 | h1
          · rw [h0]; simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
          · rcases cp'_even_dichotomy hCP 4 (cohomologyMap g₈ 8 b) with h0' | h1'
            · rw [h0']; simp only [crossProd, map_zero]; exact Submodule.zero_mem _
            · rw [h1, h1', cohomologyCast_rfl]
              exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
        · rcases cp'_even_dichotomy hCP 4 (cohomologyMap g₈ 8 a) with h0 | h1
          · rw [h0]; simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
          · rcases cp'_even_dichotomy hCP 6 (cohomologyMap g₈ 12 b) with h0' | h1'
            · rw [h0']; simp only [crossProd, map_zero]; exact Submodule.zero_mem _
            · rw [h1, h1']
              exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
        · haveI := cp'_odd_subsingleton hCP 4
          rw [Subsingleton.elim (cohomologyMap g₈ 9 a) 0]
          simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
        · haveI := cp'_odd_subsingleton hCP 5
          rw [Subsingleton.elim (cohomologyMap g₈ 11 a) 0]
          simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
        · rw [hDeg10 a]
          simp only [crossProd, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  rcases Submodule.mem_span_insert.mp hmem with ⟨c₁, r₁, hr₁, hW1⟩
  rcases Submodule.mem_span_insert.mp hr₁ with ⟨c₂, r₂, hr₂, hW2⟩
  rcases Submodule.mem_span_insert.mp hr₂ with ⟨c₃, r₃, hr₃, hW3⟩
  rcases Submodule.mem_span_singleton.mp hr₃ with ⟨c₄, hW4⟩
  refine ⟨c₁, c₂, c₃, c₄, ?_⟩
  rw [hW1, hW2, hW3, ← hW4]; abel

private lemma slice_eval {CP' : Type} [TopologicalSpace CP'] (x₀ : CP')
    (y₁₀ : SingCohomology CP' 20) (u₁₂ : SingCohomology CP' 12) (v₈ : SingCohomology CP' 8)
    (c₁ c₂ c₃ c₄ : ZMod 2) (W : SingCohomology (CP' × CP') 20)
    (hW_lin : W =
      c₁ • crossProd 20 0 y₁₀ (cohomologyOne CP') +
      c₂ • cohomologyCast (by omega : 0 + 20 = 20) (crossProd 0 20 (cohomologyOne CP') y₁₀) +
      c₃ • crossProd 12 8 u₁₂ v₈ +
      c₄ • cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)) :
    cohomologyMap (⟨fun x => (x, x₀), continuous_id.prod_mk continuous_const⟩ : C(CP', CP' × CP')) 20 W = c₁ • y₁₀ ∧
    cohomologyMap (⟨fun x => (x₀, x), continuous_const.prod_mk continuous_id⟩ : C(CP', CP' × CP')) 20 W = c₂ • y₁₀ := by
  let i₁ : C(CP', CP' × CP') := ⟨fun x => (x, x₀), continuous_id.prod_mk continuous_const⟩
  let i₂ : C(CP', CP' × CP') := ⟨fun x => (x₀, x), continuous_const.prod_mk continuous_id⟩
  have hcp_pull : ∀ (j : C(CP', CP' × CP')) (p k : ℕ)
      (a : SingCohomology CP' p) (b : SingCohomology CP' k),
      cohomologyMap j (p + k) (crossProd p k a b) =
        cupProduct p k (cohomologyMap (ContinuousMap.fst.comp j) p a)
          (cohomologyMap (ContinuousMap.snd.comp j) k b) := by
    intro j p k a b
    simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
  have hf1 : ContinuousMap.fst.comp i₁ = ContinuousMap.id CP' := by ext x; rfl
  have hs1 : ContinuousMap.snd.comp i₁ = ContinuousMap.const CP' x₀ := by ext x; rfl
  have hf2 : ContinuousMap.fst.comp i₂ = ContinuousMap.const CP' x₀ := by ext x; rfl
  have hs2 : ContinuousMap.snd.comp i₂ = ContinuousMap.id CP' := by ext x; rfl
  constructor
  · have h1 : cohomologyMap i₁ (20 + 0) (crossProd 20 0 y₁₀ (cohomologyOne CP')) = y₁₀ := by
      rw [hcp_pull, hf1, hs1, cohomologyMap_id, cohomologyMap_one, (cupProduct_one CP' 20 y₁₀).2]
    have h2 : cohomologyMap i₁ 20 (cohomologyCast (by omega : 0 + 20 = 20) (crossProd 0 20 (cohomologyOne CP') y₁₀)) = 0 := by
      rw [cohomologyMap_cast, hcp_pull, hs1, cohomologyMap_const_eq_zero _ 20 (by omega), map_zero, map_zero]
    have h3 : cohomologyMap i₁ (12 + 8) (crossProd 12 8 u₁₂ v₈) = 0 := by
      rw [hcp_pull, hs1, cohomologyMap_const_eq_zero _ 8 (by omega), map_zero]
    have h4 : cohomologyMap i₁ 20 (cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)) = 0 := by
      rw [cohomologyMap_cast, hcp_pull, hs1, cohomologyMap_const_eq_zero _ 12 (by omega), map_zero, map_zero]
    rw [hW_lin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    change c₁ • cohomologyMap i₁ (20 + 0) _ + c₂ • cohomologyMap i₁ 20 _ +
      c₃ • cohomologyMap i₁ (12 + 8) _ + c₄ • cohomologyMap i₁ 20 _ = c₁ • y₁₀
    rw [h1, h2, h3, h4]; simp
  · have h1 : cohomologyMap i₂ (20 + 0) (crossProd 20 0 y₁₀ (cohomologyOne CP')) = 0 := by
      rw [hcp_pull, hf2, cohomologyMap_const_eq_zero _ 20 (by omega), map_zero, LinearMap.zero_apply]
    have h2 : cohomologyMap i₂ 20 (cohomologyCast (by omega : 0 + 20 = 20) (crossProd 0 20 (cohomologyOne CP') y₁₀)) = y₁₀ := by
      rw [cohomologyMap_cast, hcp_pull, hf2, hs2, cohomologyMap_one, cohomologyMap_id,
        (cupProduct_one CP' 20 y₁₀).1, cohomologyCast_trans, cohomologyCast_rfl]
    have h3 : cohomologyMap i₂ (12 + 8) (crossProd 12 8 u₁₂ v₈) = 0 := by
      rw [hcp_pull, hf2, cohomologyMap_const_eq_zero _ 12 (by omega), map_zero, LinearMap.zero_apply]
    have h4 : cohomologyMap i₂ 20 (cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)) = 0 := by
      rw [cohomologyMap_cast, hcp_pull, hf2, cohomologyMap_const_eq_zero _ 8 (by omega),
        map_zero, LinearMap.zero_apply, map_zero]
    rw [hW_lin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    change c₁ • cohomologyMap i₂ (20 + 0) _ + c₂ • cohomologyMap i₂ 20 _ +
      c₃ • cohomologyMap i₂ (12 + 8) _ + c₄ • cohomologyMap i₂ 20 _ = c₂ • y₁₀
    rw [h1, h2, h3, h4]; simp

private lemma sym_diag_vanish {CP' : Type} [TopologicalSpace CP']
    (u₁₂ : SingCohomology CP' 12) (v₈ : SingCohomology CP' 8)
    (c₃ c₄ : ZMod 2) (W : SingCohomology (CP' × CP') 20)
    (hW_mid : W = c₃ • crossProd 12 8 u₁₂ v₈ +
      c₄ • cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂))
    (hW_sym : cohomologyMap (swapMap CP') 20 W = W)
    (hne : crossProd 12 8 u₁₂ v₈ ≠
      cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)) :
    cohomologyMap (diagMap CP') 20 W = 0 := by
  have htwo : ∀ {n : ℕ} (x : SingCohomology CP' n), x + x = 0 := fun x => by
    have h : (2 : ZMod 2) • x = 0 := by change (0 : ZMod 2) • x = 0; exact zero_smul _ _
    rwa [two_smul] at h
  have he₃_swap : cohomologyMap (swapMap CP') 20 (crossProd 12 8 u₁₂ v₈) =
      cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂) :=
    crossProd_swap 12 8 u₁₂ v₈
  have he₄_swap : cohomologyMap (swapMap CP') 20
      (cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)) =
      crossProd 12 8 u₁₂ v₈ := by
    rw [cohomologyMap_cast, crossProd_swap 8 12 v₈ u₁₂, cohomologyCast_trans, cohomologyCast_rfl]
  have hc34 : c₃ = c₄ := by
    have hs := hW_sym
    rw [hW_mid, map_add, map_smul, map_smul, he₃_swap, he₄_swap] at hs
    fin_cases c₃ <;> fin_cases c₄ <;> simp at hs ⊢
    · exact (hne hs).elim
    · exact (hne hs.symm).elim
  rw [hW_mid, hc34, map_add, map_smul, map_smul]
  have hd₃ : cohomologyMap (diagMap CP') 20 (crossProd 12 8 u₁₂ v₈) = cupProduct 12 8 u₁₂ v₈ :=
    crossProd_diag 12 8 u₁₂ v₈
  have hd₄ : cohomologyMap (diagMap CP') 20
      (cohomologyCast (by omega : 8 + 12 = 20) (crossProd 8 12 v₈ u₁₂)) =
      cupProduct 12 8 u₁₂ v₈ := by
    rw [cohomologyMap_cast, crossProd_diag 8 12 v₈ u₁₂, ← cupProduct_comm]
  rw [hd₃, hd₄, htwo]

theorem step23PsiSquareVanish_of_split
    (hLift : Step23PsiLift) (hE8Low : Step23PsiE8LowVanish)
    (hDeg10 : Step23PsiE8Deg10Pullback) (hKunneth : Step23PsiKunneth) :
    Step23PsiSquareVanish := by
  intro S α σ hS hα hσ ι d₂ u₂ CP hCP
  have hN5 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have h20 : 16 + (d₂.N - 1) = 20 := by omega
  let CP' := GeomReal (singSimpSet CP.space)
  let q := geomRealCounit CP.space
  let U := u₂.univ 8 (by omega)
  let E₈ := HomotopyFiber U.kMap (U.kMap (emBasepoint 8))
  let p₈ := homotopyFiberProj U.kMap (U.kMap (emBasepoint 8))
  let ι₈ := cohomologyMap p₈ 8 (ι.ι 8)
  let z₁₆ : SingCohomology (E₈ × E₈) 16 := crossProd 8 8 ι₈ ι₈
  let w : SingCohomology (E₈ × E₈) (16 + (d₂.N - 1)) := u₂.op.val 16 z₁₆
  obtain ⟨g₈, hg₈⟩ := hLift S α σ hS hα hσ ι d₂ u₂ CP hCP
  have hE8 : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → Subsingleton (SingCohomology E₈ k) :=
    hE8Low S α σ hS hα hσ ι d₂ u₂
  have hD10 : ∀ x : SingCohomology E₈ 10, cohomologyMap g₈ 10 x = 0 :=
    hDeg10 S α σ hS hα hσ ι d₂ u₂ CP hCP g₈ hg₈
  have hKun : ∀ n : ℕ, n ≤ 20 → crossProdSpan E₈ E₈ n = ⊤ :=
    hKunneth.1 S α σ hS hα hσ ι d₂ u₂
  have hz16_dom : InDomain S d₂.J 16 z₁₆ := inDomain_z16 hS ι d₂ u₂
  have hbot : indeterminacy S α d₂.z d₂.N d₂.hN (X := CP') 16 = ⊥ :=
    indet_cp'_16_eq_bot hS hα d₂ hCP
  let W : SingCohomology (CP' × CP') 20 :=
    cohomologyCast h20 (cohomologyMap (ContinuousMap.prodMap g₈ g₈) (16 + (d₂.N - 1)) w)
  have hW_sym : cohomologyMap (swapMap CP') 20 W = W := by
    have hswap_z : cohomologyMap (swapMap E₈) 16 z₁₆ = z₁₆ := by
      simpa [z₁₆, cohomologyCast_rfl] using crossProd_swap 8 8 ι₈ ι₈
    have hnat := u₂.op.natural (swapMap E₈) 16 z₁₆ hz16_dom
    rw [hswap_z] at hnat
    have hzero := prodMap_indet_e8_eq_zero hS hα d₂ hCP hE8 hKun g₈ hnat
    rw [map_sub, sub_eq_zero] at hzero
    have hcomm : (swapMap E₈).comp (ContinuousMap.prodMap g₈ g₈) =
        (ContinuousMap.prodMap g₈ g₈).comp (swapMap CP') := by ext p <;> rfl
    dsimp only [W]
    rw [cohomologyMap_cast, ← cohomologyMap_comp, ← hcomm, cohomologyMap_comp, ← hzero]
  obtain ⟨c₁, c₂, c₃, c₄, hW_lin⟩ := w_decomp hCP g₈ hE8 hD10 (hKun 20 (le_refl 20)) (cohomologyCast h20 w)
  have hW_lin' : W =
      c₁ • crossProd 20 0 (cohomologyMap q 20 (cupPowEven CP.y 10)) (cohomologyOne CP') +
      c₂ • cohomologyCast (by omega : 0 + 20 = 20)
        (crossProd 0 20 (cohomologyOne CP') (cohomologyMap q 20 (cupPowEven CP.y 10))) +
      c₃ • crossProd 12 8 (cohomologyMap q 12 (cupPowEven CP.y 6))
        (cohomologyMap q 8 (cupPowEven CP.y 4)) +
      c₄ • cohomologyCast (by omega : 8 + 12 = 20)
        (crossProd 8 12 (cohomologyMap q 8 (cupPowEven CP.y 4))
          (cohomologyMap q 12 (cupPowEven CP.y 6))) := by
    have hW_eq : W = cohomologyMap (ContinuousMap.prodMap g₈ g₈) 20 (cohomologyCast h20 w) := by
      dsimp only [W]; rw [cohomologyMap_cast]
    rw [hW_eq]; exact hW_lin
  have htwo : ∀ {n : ℕ} (x : SingCohomology CP' n), x + x = 0 := fun x => by
    have h : (2 : ZMod 2) • x = 0 := by change (0 : ZMod 2) • x = 0; exact zero_smul _ _
    rwa [two_smul] at h
  obtain ⟨x₀⟩ := cp'_nonempty hCP
  have hslice_vanish : ∀ (j : C(CP', CP' × CP')),
      cohomologyMap ((ContinuousMap.prodMap g₈ g₈).comp j) 16 z₁₆ = 0 →
      cohomologyMap j 20 W = 0 := by
    intro j hj
    have hnat := u₂.op.natural ((ContinuousMap.prodMap g₈ g₈).comp j) 16 z₁₆ hz16_dom
    rw [hj] at hnat
    have h0dom : InDomain S d₂.J 16 (0 : SingCohomology CP' 16) := fun _ _ => map_zero _
    have h0ind := u₂.op.additive_mod 16 (0 : SingCohomology CP' 16) 0 h0dom h0dom
    rw [add_zero, htwo, sub_zero] at h0ind
    rw [hbot, Submodule.mem_bot] at h0ind hnat
    rw [h0ind, zero_sub, neg_eq_zero] at hnat
    dsimp only [W]
    rw [cohomologyMap_cast, ← cohomologyMap_comp, hnat, map_zero]
  let i₁ : C(CP', CP' × CP') := ⟨fun x => (x, x₀), continuous_id.prod_mk continuous_const⟩
  let i₂ : C(CP', CP' × CP') := ⟨fun x => (x₀, x), continuous_const.prod_mk continuous_id⟩
  have hcp_pull : ∀ (j : C(CP', E₈ × E₈)) (p k : ℕ)
      (a : SingCohomology E₈ p) (b : SingCohomology E₈ k),
      cohomologyMap j (p + k) (crossProd p k a b) =
        cupProduct p k (cohomologyMap (ContinuousMap.fst.comp j) p a)
          (cohomologyMap (ContinuousMap.snd.comp j) k b) := by
    intro j p k a b; simp only [crossProd, cupProduct_natural, ← cohomologyMap_comp]
  have hi₁_W : cohomologyMap i₁ 20 W = 0 := by
    apply hslice_vanish i₁
    change cohomologyMap ((ContinuousMap.prodMap g₈ g₈).comp i₁) (8 + 8) (crossProd 8 8 ι₈ ι₈) = 0
    rw [hcp_pull]
    have hcomp : ContinuousMap.snd.comp ((ContinuousMap.prodMap g₈ g₈).comp i₁) =
        ContinuousMap.const CP' (g₈ x₀) := by ext x; rfl
    rw [hcomp, cohomologyMap_const_eq_zero _ 8 (by omega), map_zero]
  have hi₂_W : cohomologyMap i₂ 20 W = 0 := by
    apply hslice_vanish i₂
    change cohomologyMap ((ContinuousMap.prodMap g₈ g₈).comp i₂) (8 + 8) (crossProd 8 8 ι₈ ι₈) = 0
    rw [hcp_pull]
    have hcomp : ContinuousMap.fst.comp ((ContinuousMap.prodMap g₈ g₈).comp i₂) =
        ContinuousMap.const CP' (g₈ x₀) := by ext x; rfl
    rw [hcomp, cohomologyMap_const_eq_zero _ 8 (by omega), map_zero, LinearMap.zero_apply]
  obtain ⟨hi₁_eval, hi₂_eval⟩ := slice_eval x₀ _ _ _ c₁ c₂ c₃ c₄ W hW_lin'
  have hy₁₀_ne : cohomologyMap q 20 (cupPowEven CP.y 10) ≠ 0 := by
    intro h; exact hCP.pow_ne_zero 10 ((counit_bijective CP.space 20).1 (by rw [map_zero]; exact h))
  have hc₁ : c₁ = 0 := by
    rw [hi₁_eval] at hi₁_W
    fin_cases c₁
    · rfl
    · simp at hi₁_W; exact (hy₁₀_ne hi₁_W).elim
  have hc₂ : c₂ = 0 := by
    rw [hi₂_eval] at hi₂_W
    fin_cases c₂
    · rfl
    · simp at hi₂_W; exact (hy₁₀_ne hi₂_W).elim
  have hW_mid : W =
      c₃ • crossProd 12 8 (cohomologyMap q 12 (cupPowEven CP.y 6))
        (cohomologyMap q 8 (cupPowEven CP.y 4)) +
      c₄ • cohomologyCast (by omega : 8 + 12 = 20)
        (crossProd 8 12 (cohomologyMap q 8 (cupPowEven CP.y 4))
          (cohomologyMap q 12 (cupPowEven CP.y 6))) := by
    rw [hW_lin', hc₁, hc₂]; simp
  have hne : crossProd 12 8 (cohomologyMap q 12 (cupPowEven CP.y 6))
      (cohomologyMap q 8 (cupPowEven CP.y 4)) ≠
      cohomologyCast (by omega : 8 + 12 = 20)
        (crossProd 8 12 (cohomologyMap q 8 (cupPowEven CP.y 4))
          (cohomologyMap q 12 (cupPowEven CP.y 6))) := by
    have hu_ne : cohomologyMap q 12 (cupPowEven CP.y 6) ≠ 0 := by
      intro h; exact hCP.pow_ne_zero 6 ((counit_bijective CP.space 12).1 (by rw [map_zero]; exact h))
    have hv_ne : cohomologyMap q 8 (cupPowEven CP.y 4) ≠ 0 := by
      intro h; exact hCP.pow_ne_zero 4 ((counit_bijective CP.space 8).1 (by rw [map_zero]; exact h))
    exact hKunneth.2 _ _ hu_ne hv_ne
  have hdiag_W : cohomologyMap (diagMap CP') 20 W = 0 :=
    sym_diag_vanish _ _ c₃ c₄ W hW_mid hW_sym hne
  have hdiag_z : cohomologyMap ((ContinuousMap.prodMap g₈ g₈).comp (diagMap CP')) 16 z₁₆ =
      cohomologyMap q 16 (cupPowEven CP.y 8) := by
    change cohomologyMap ((ContinuousMap.prodMap g₈ g₈).comp (diagMap CP')) (8 + 8)
      (crossProd 8 8 ι₈ ι₈) = cohomologyMap q 16 (cupPowEven CP.y 8)
    rw [cohomologyMap_comp, crossProd_natural, crossProd_diag]
    have hg : cohomologyMap g₈ 8 ι₈ = cohomologyMap q 8 (cupPowEven CP.y 4) := by
      dsimp only [ι₈]
      rw [← cohomologyMap_comp]
      exact hg₈
    rw [hg, ← cupProduct_natural]
    change cohomologyMap q (2 * 4 + 2 * 4)
      (cupProduct (2 * 4) (2 * 4) (cupPowEven CP.y 4) (cupPowEven CP.y 4)) =
      cohomologyMap q 16 (cupPowEven CP.y 8)
    rw [cupPowEven_add CP.y 4 4, cohomologyCast_rfl]
  have hdom_y8 : InDomain S d₂.J 16 (cupPowEven CP.y 8) := by
    intro r hr
    have hJ2 : d₂.J = 2 := d₂.hJk
    have hpow4 : 2 ^ r ≤ 4 := by
      have : r ≤ 2 := by omega
      interval_cases r <;> norm_num
    exact sq_vanish_cp_y8 hCP (2 ^ r) Nat.one_le_two_pow hpow4
  have hnat_q := u₂.op.natural q 16 (cupPowEven CP.y 8) hdom_y8
  have hnat_dg := u₂.op.natural ((ContinuousMap.prodMap g₈ g₈).comp (diagMap CP')) 16 z₁₆ hz16_dom
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hnat_q hnat_dg
  rw [hdiag_z] at hnat_dg
  have hq_val : cohomologyMap q (16 + (d₂.N - 1)) (u₂.op.val 16 (cupPowEven CP.y 8)) = 0 := by
    have h1 : cohomologyMap q (16 + (d₂.N - 1)) (u₂.op.val 16 (cupPowEven CP.y 8)) =
        cohomologyMap ((ContinuousMap.prodMap g₈ g₈).comp (diagMap CP')) (16 + (d₂.N - 1)) w := by
      rw [← hnat_q, hnat_dg]
    rw [h1, cohomologyMap_comp]
    apply (cohomologyCast h20).injective
    rw [map_zero, ← cohomologyMap_cast]
    exact hdiag_W
  exact (counit_bijective CP.space (16 + (d₂.N - 1))).1 (by rw [map_zero]; exact hq_val)

/-- Assembly of `Step23PsiSquareVanish` from its four flat children (`LIFT`, `E8LOW`, `DEG10`, `KUNNETH`). -/
theorem step23PsiSquareVanish : Step23PsiSquareVanish :=
  step23PsiSquareVanish_of_split
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Lift.Basic.step23PsiLift
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.E8Low.Basic.step23PsiE8LowVanish
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.Basic.step23PsiE8Deg10Pullback
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Kunneth.Basic.step23PsiKunneth

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Basic
