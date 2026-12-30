import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Deg4

/-!
# Low-degree mod-2 cohomology span of `K(ℤ₂, m)`: `H^{m+1}` and `H^{m+2}`

Combines `emSpace1CartanPoly`, `emSpace2_deg4_dim_le_one`, and `emSpaceSuspInj` to prove:
- `emSpace_deg_plus1_span`: `H^{m+1}(emSpace m; ℤ₂) = {0, Sq^1 ι_m}` for all `m ≥ 1`.
- `emSpace_deg_plus2_span`: `H^{m+2}(emSpace m; ℤ₂) = {0, Sq^2 ι_m}` for all `m ≥ 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EMSpan

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Deg4

private noncomputable def emSpaceModelFamily (ι : EMFundClasses) : EMSpaceFamily := by
  have h_iso :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
  have h_coho :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm
  have h_htpy :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy
  have h_susp :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic.emSpaceSuspMap
  exact {
    K := emSpace
    top := fun n => instTopologicalSpaceGeomReal (emSimpSet n)
    ι := ι.ι
    ι_ne_zero := fun n hn h0 => (h_coho.1 n hn).1 (by rw [← ι.hι n, h0, map_zero])
    h_n_span := fun n hn x => by
      rcases (h_coho.1 n hn).2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
      · left; exact (h_iso (emSimpSet n) n).1 (by rw [h0, map_zero])
      · right; exact (h_iso (emSimpSet n) n).1 (by rw [h1, ι.hι n])
    rep := fun n hn {X} _ x => by
      obtain ⟨φ, hφ⟩ := h_coho.2 n hn x
      refine ⟨GeomReal (singSimpSet X), instTopologicalSpaceGeomReal (singSimpSet X),
        geomRealCounit X, geomRealMap φ, fun q => (counit_cohomology_bijective X q).1, ?_⟩
      apply (h_iso (singSimpSet X) n).1
      rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, ι.hι n, hφ]
    path_conn := h_htpy.1
    pi_vanish := h_htpy.2.1
    pi_n_iso := fun n hn => h_htpy.2.2 n hn (ι.ι n) (ι.hι n)
    susp_map := fun n hn => h_susp n hn (ι.ι (n + 1)) (ι.hι (n + 1))
  }

private lemma emSpace_susp_step_span
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k n : ℕ) (hn : 1 ≤ n) (hkn : k ≤ n)
    (ih : ∀ x : SingCohomology (emSpace n) (n + k), x = 0 ∨ x = S.sq k n (ι.ι n)) :
    ∀ x : SingCohomology (emSpace (n + 1)) ((n + 1) + k),
      x = 0 ∨ x = S.sq k (n + 1) (ι.ι (n + 1)) := by
  let M := emSpaceModelFamily ι
  obtain ⟨ε, hε⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic.emSpaceSuspMap
      n hn (ι.ι (n + 1)) (ι.hι (n + 1))
  have hinj : Function.Injective (cohomologyMap ε ((n + 1) + k)) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
      M n hn ε hε ((n + 1) + k) (by omega)
  have hε_fund : cohomologyMap ε (n + 1) (ι.ι (n + 1)) = σ.susp n hn (ι.ι n) := by
    let u := (σ.susp n hn).symm (cohomologyMap ε (n + 1) (ι.ι (n + 1)))
    rcases M.h_n_span n hn u with hu0 | hu1
    · exfalso; apply hε
      have := congrArg (σ.susp n hn) hu0
      rw [(σ.susp n hn).apply_symm_apply, map_zero] at this
      exact this
    · have := congrArg (σ.susp n hn) hu1
      rw [(σ.susp n hn).apply_symm_apply] at this
      exact this
  intro x
  let hdeg : (n + 1) + k = (n + k) + 1 := by omega
  have hcancel : ∀ {a b : ℕ} (h₁ : a = b) (h₂ : b = a)
      (z : SingCohomology (Suspension (emSpace n)) a),
      cohomologyCast h₂ (cohomologyCast h₁ z) = z := by
    intro a b h₁ h₂ z; subst h₁; rfl
  let u := (σ.susp (n + k) (by omega)).symm (cohomologyCast hdeg (cohomologyMap ε ((n + 1) + k) x))
  rcases ih u with hu0 | hu1
  · left
    apply hinj; rw [map_zero]
    have h1 := congrArg (σ.susp (n + k) (by omega)) hu0
    rw [(σ.susp (n + k) (by omega)).apply_symm_apply, map_zero] at h1
    have h2 := congrArg (cohomologyCast hdeg.symm) h1
    rw [hcancel, map_zero] at h2
    exact h2
  · right
    apply hinj
    have h1 := congrArg (σ.susp (n + k) (by omega)) hu1
    rw [(σ.susp (n + k) (by omega)).apply_symm_apply] at h1
    have h2 := congrArg (cohomologyCast hdeg.symm) h1
    rw [hcancel] at h2
    rw [h2, ← hS.natural k ε (n + 1) (ι.ι (n + 1)), hε_fund]
    exact hσ.props.susp_sq k n hn (ι.ι n)

/-- `H^{m+1}(emSpace m; ℤ₂) = {0, Sq^1 ι_m}` for all `m ≥ 1`. -/
theorem emSpace_deg_plus1_span
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) :
    ∀ (m : ℕ), 1 ≤ m → ∀ x : SingCohomology (emSpace m) (m + 1),
      x = 0 ∨ x = S.sq 1 m (ι.ι m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro x
    obtain ⟨g, hg⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic.emSpace1CartanPoly
    have hgen_eq : ∀ p : CartanGen 1, p = ⟨1, ⟨0, by decide⟩⟩ := by
      rintro ⟨d, ⟨i, hi⟩⟩
      have hd : d = 1 := by
        by_contra hne; simp [cartanGenCount, hne] at hi
      subst hd
      have hcnt : cartanGenCount 1 1 = 1 := by decide
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    have hfin : ∀ a b : SingCohomology (emSpace 1) 2, b ≠ 0 → a = 0 ∨ a = b := by
      intro a b hb
      obtain ⟨ca, rfl⟩ := (hg 2).2 a
      obtain ⟨cb, rfl⟩ := (hg 2).2 b
      haveI : Subsingleton (CartanMonomial 1 2) := by
        constructor; intro m1 m2
        apply Subtype.ext; ext p
        rw [hgen_eq p]
        have hsum : ∀ m : CartanMonomial 1 2, m.1 ⟨1, ⟨0, by decide⟩⟩ = 2 := by
          intro m
          have hsub' : m.1.support ⊆ {⟨1, ⟨0, by decide⟩⟩} := fun q _ =>
            Finset.mem_singleton.mpr (hgen_eq q)
          have h1 := Finsupp.sum_of_support_subset m.1 hsub' (fun y e => e * y.1) (fun _ _ => by simp)
          rw [Finset.sum_singleton] at h1
          have h2 := m.2; rw [h1] at h2; simpa using h2
        rw [hsum m1, hsum m2]
      have hcb_ne : cb ≠ 0 := fun h0 => hb (by rw [h0, map_zero])
      obtain ⟨m0, hm0⟩ := Finsupp.support_nonempty_iff.mpr hcb_ne
      have hcb_val : cb m0 = 1 := by
        have hne : cb m0 ≠ 0 := Finsupp.mem_support_iff.mp hm0
        generalize hv : cb m0 = v at hne; fin_cases v
        · exact absurd rfl hne
        · rfl
      generalize hva : ca m0 = va; fin_cases va
      · left; have hca0 : ca = 0 := by ext m; rw [Subsingleton.elim m m0]; exact hva
        rw [hca0, map_zero]
      · right; have hcab : ca = cb := by ext m; rw [Subsingleton.elim m m0, hva, hcb_val]; rfl
        rw [hcab]
    have hsq1_ne : S.sq 1 1 (ι.ι 1) ≠ 0 := by
      rw [hS.sq_degree_eq_cup 1 (ι.ι 1)]
      let p0 : CartanGen 1 := ⟨1, ⟨0, by decide⟩⟩
      let m1 : CartanMonomial 1 1 :=
        ⟨Finsupp.single p0 1, by rw [Finsupp.sum_single_index (by simp)]; simp [p0]⟩
      have hcast_list : ∀ {l₁ l₂ : List (Σ d : ℕ, SingCohomology (emSpace 1) d)}
          (hl : l₁ = l₂) {n : ℕ} (h₁ : (l₁.map Sigma.fst).sum = n)
          (hz : cupProdList l₂ = 0),
          cohomologyCast h₁ (cupProdList l₁) = 0 := by
        intro l₁ l₂ hl n h₁ hz; subst hl; rw [hz, map_zero]
      have hg1_ne : g 1 ⟨0, by decide⟩ ≠ 0 := by
        intro h0
        have hcup1 : cupPow (g 1 ⟨0, by decide⟩) 1 = 0 := by
          change cohomologyCast _ (cupProduct (0 * 1) 1 (cupPow (g 1 ⟨0, by decide⟩) 0) (g 1 ⟨0, by decide⟩)) = 0
          rw [h0, LinearMap.map_zero, map_zero]
        have hsupp1 : (Finsupp.single p0 1).support = {p0} :=
          Finsupp.support_single_ne_zero p0 (by decide)
        have hsort1 : Finset.sort cartanGenLE (Finsupp.single p0 1).support = [p0] := by
          rw [hsupp1, Finset.sort_singleton]
        have hev : evalCartanPoly g 1 (Finsupp.single m1 1) = 0 := by
          unfold evalCartanPoly evalCartanMonomial
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finsupp.sum_single_index (by simp)]
          simp only [one_smul, m1]
          refine hcast_list (l₂ := [⟨1, cupPow (g 1 ⟨0, by decide⟩) 1⟩]) ?_ _ ?_
          · have hv : (Finsupp.single p0 1) p0 = 1 := Finsupp.single_eq_same
            rw [hsort1]; simp only [List.map_cons, List.map_nil, m1]; rw [hv]; rfl
          · change cupProduct 1 0 (cupPow (g 1 ⟨0, by decide⟩) 1) (cohomologyOne (emSpace 1)) = 0
            rw [hcup1, map_zero, LinearMap.zero_apply]
        have hsing_ne : (Finsupp.single m1 (1 : ZMod 2)) ≠ 0 := by simp
        exact hsing_ne ((hg 1).1 (by rw [hev, map_zero]))
      have hι_eq : ι.ι 1 = g 1 ⟨0, by decide⟩ := by
        rcases (emSpaceModelFamily ι).h_n_span 1 (by omega) (g 1 ⟨0, by decide⟩) with h0 | h1
        · exact absurd h0 hg1_ne
        · exact h1.symm
      rw [hι_eq]
      let m2 : CartanMonomial 1 2 :=
        ⟨Finsupp.single p0 2, by rw [Finsupp.sum_single_index (by simp)]; simp [p0]⟩
      intro h0
      have hcup2 : cupPow (g 1 ⟨0, by decide⟩) 2 = 0 := by
        have h1 : cupPow (g 1 ⟨0, by decide⟩) 1 = g 1 ⟨0, by decide⟩ := by
          have := (HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one (emSpace 1) 1 (g 1 ⟨0, by decide⟩)).1
          simpa [cupPow] using this
        change cohomologyCast _ (cupProduct (1 * 1) 1 (cupPow (g 1 ⟨0, by decide⟩) 1) (g 1 ⟨0, by decide⟩)) = 0
        rw [h1, h0, map_zero]
      have hsupp2 : (Finsupp.single p0 2).support = {p0} :=
        Finsupp.support_single_ne_zero p0 (by decide)
      have hsort2 : Finset.sort cartanGenLE (Finsupp.single p0 2).support = [p0] := by
        rw [hsupp2, Finset.sort_singleton]
      have hev : evalCartanPoly g 2 (Finsupp.single m2 1) = 0 := by
        unfold evalCartanPoly evalCartanMonomial
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simp)]
        simp only [one_smul, m2]
        refine hcast_list (l₂ := [⟨2, cupPow (g 1 ⟨0, by decide⟩) 2⟩]) ?_ _ ?_
        · have hv : (Finsupp.single p0 2) p0 = 2 := Finsupp.single_eq_same
          rw [hsort2]; simp only [List.map_cons, List.map_nil, m2]; rw [hv]; rfl
        · change cupProduct 2 0 (cupPow (g 1 ⟨0, by decide⟩) 2) (cohomologyOne (emSpace 1)) = 0
          rw [hcup2, map_zero, LinearMap.zero_apply]
      have hsing_ne : (Finsupp.single m2 (1 : ZMod 2)) ≠ 0 := by simp
      exact hsing_ne ((hg 2).1 (by rw [hev, map_zero]))
    exact hfin x (S.sq 1 1 (ι.ι 1)) hsq1_ne
  | succ k hk ih =>
    exact emSpace_susp_step_span hS hσ ι 1 k hk (by omega) ih

/-- `H^{m+2}(emSpace m; ℤ₂) = {0, Sq^2 ι_m}` for all `m ≥ 2` (using `CP.y` to witness `Sq^2 ι_2 ≠ 0`). -/
theorem emSpace_deg_plus2_span
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    ∀ (m : ℕ), 2 ≤ m → ∀ x : SingCohomology (emSpace m) (m + 2),
      x = 0 ∨ x = S.sq 2 m (ι.ι m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro x
    have hsq2_ne : S.sq 2 2 (ι.ι 2) ≠ 0 := by
      obtain ⟨φ, hφ⟩ :=
        HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
          2 (by omega) CP.y
      have hf : cohomologyMap (geomRealMap φ) 2 (ι.ι 2) = cohomologyMap (geomRealCounit CP.space) 2 CP.y := by
        apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
          (singSimpSet CP.space) 2).1
        rw [geomRealUnitCohom_natural, ι.hι 2, hφ, geomRealUnitCohom_counit]
      intro h0
      have h1 : cohomologyMap (geomRealCounit CP.space) 4 (S.sq 2 2 CP.y) = 0 := by
        rw [← hS.natural 2 (geomRealCounit CP.space) 2 CP.y, ← hf,
            hS.natural 2 (geomRealMap φ) 2 (ι.ι 2), h0, map_zero]
      have h2 : S.sq 2 2 CP.y = 0 :=
        (counit_cohomology_bijective CP.space 4).1 (by rw [h1, map_zero])
      have h3 := hCP.sq_even 1 1
      have hchoose : ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 := by decide
      have hy1 : cupPowEven CP.y 1 = CP.y := by
        change cohomologyCast rfl (cupProduct 2 0 CP.y (cohomologyCast rfl (cohomologyOne CP.space))) = CP.y
        exact (HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one CP.space 2 CP.y).2
      rw [hy1, hchoose, one_smul] at h3
      rw [h2] at h3
      exact hCP.pow_ne_zero 2 (by
        have h4 := congrArg (cohomologyCast (by omega : 2 + 2 = 4)) h3.symm
        simpa using h4)
    exact emSpace2_deg4_dim_le_one x (S.sq 2 2 (ι.ι 2)) hsq2_ne
  | succ k hk ih =>
    exact emSpace_susp_step_span hS hσ ι 2 k (by omega) hk ih

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EMSpan
