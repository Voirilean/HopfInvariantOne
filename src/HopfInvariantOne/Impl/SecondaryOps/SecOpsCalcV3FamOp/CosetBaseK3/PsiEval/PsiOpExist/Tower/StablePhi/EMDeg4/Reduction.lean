import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.SuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.Basic

/-!
# Reduction of `StableEMDeg4SpanPsi` to `EMSpaceDeg4BaseDimBound`

Given `EMSpaceDeg4BaseDimBound` (`dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`), proves
`StableEMDeg4SpanPsi`: for every `m ≥ 6`, every class `w ∈ H^{m+4}(K(ℤ₂, m); ℤ₂)`
lies in `indeterminacyPsi S m = im(Sq^4) + im(Sq^2) + im(Sq^1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.SuspInj.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.Basic

/-! ### `cohomologyCast` helpers -/

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma sq_cast (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) = cohomologyCast (congrArg (· + k) h) (S.sq k a x) := by
  subst h; rfl

/-! ### 4-element spanning lemma over `ZMod 2` -/

private lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  simpa [two_smul] using h

private lemma mem_span_two_of_inj_fin2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] (Fin 2 → ZMod 2)) (hf : Function.Injective f)
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (w : V) :
    w = 0 ∨ w = a ∨ w = b ∨ w = a + b := by
  have h0a : f 0 ≠ f a := fun h => ha (hf h).symm
  have h0b : f 0 ≠ f b := fun h => hb (hf h).symm
  have hab' : f a ≠ f b := fun h => hab (hf h)
  have hab0 : a + b ≠ 0 := by
    intro h
    apply hab
    calc a = a + (b + b) := by rw [zmod2_add_self, add_zero]
      _ = (a + b) + b := by abel
      _ = b := by rw [h, zero_add]
  have h0ab : f 0 ≠ f (a + b) := fun h => hab0 (hf h).symm
  have haab : f a ≠ f (a + b) := fun h => hb (by
    have h' := hf h
    have := congrArg (fun z => z + a) h'
    dsimp only at this
    rw [zmod2_add_self] at this
    have h2 : a + b + a = b := by
      calc a + b + a = (a + a) + b := by abel
        _ = b := by rw [zmod2_add_self, zero_add]
    rw [h2] at this
    exact this.symm)
  have hbab : f b ≠ f (a + b) := fun h => ha (by
    have h' := hf h
    have := congrArg (fun z => z + b) h'
    dsimp only at this
    rw [zmod2_add_self] at this
    have h2 : a + b + b = a := by
      calc a + b + b = a + (b + b) := by abel
        _ = a := by rw [zmod2_add_self, add_zero]
    rw [h2] at this
    exact this.symm)
  let s : Finset (Fin 2 → ZMod 2) := {f 0, f a, f b, f (a + b)}
  have hcard : s.card = 4 := by
    have h1 : f b ∉ ({f (a + b)} : Finset (Fin 2 → ZMod 2)) := by
      simp only [Finset.mem_singleton]; exact hbab
    have h2 : f a ∉ ({f b, f (a + b)} : Finset (Fin 2 → ZMod 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab', haab⟩
    have h3 : f 0 ∉ ({f a, f b, f (a + b)} : Finset (Fin 2 → ZMod 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h0a, h0b, h0ab⟩
    dsimp only [s]
    rw [Finset.card_insert_of_not_mem h3, Finset.card_insert_of_not_mem h2,
      Finset.card_insert_of_not_mem h1, Finset.card_singleton]
  have huniv : s = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard]
    decide
  have hmem : f w ∈ s := by rw [huniv]; exact Finset.mem_univ _
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact Or.inl (hf h)
  · exact Or.inr (Or.inl (hf h))
  · exact Or.inr (Or.inr (Or.inl (hf h)))
  · exact Or.inr (Or.inr (Or.inr (hf h)))

/-! ### Degree-4 witnesses and suspension induction -/

private lemma cupPowEven_two_sq_eq_four (y : SingCohomology CPInf 2) :
    cupProduct 4 4 (cupPowEven y 2) (cupPowEven y 2) = cupPowEven y 4 := by
  have hy1 : cupPowEven y 1 = y := by
    change cohomologyCast (by omega : 2 + 2 * 0 = 2 * 1)
      (cupProduct 2 0 y (cohomologyCast rfl (cohomologyOne CPInf))) = y
    rw [cohomologyCast_rfl, cohomologyCast_rfl]
    exact (HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.unit CPInf 2 y).2
  have hy2 : cupPowEven y 2 = cohomologyCast (by omega : 2 + 2 = 4) (cupProduct 2 2 y y) := by
    change cohomologyCast (by omega : 2 + 2 * 1 = 2 * 2) (cupProduct 2 2 y (cupPowEven y 1)) = _
    rw [hy1]
  have h1 : cupProduct 4 4 (cupPowEven y 2) (cupPowEven y 2) =
      cohomologyCast (by omega : (2 + 2) + 4 = 4 + 4)
        (cupProduct (2 + 2) 4 (cupProduct 2 2 y y) (cupPowEven y 2)) := by
    rw [hy2]; rfl
  rw [h1, cupProduct_assoc CPInf 2 2 4 y y (cupPowEven y 2), cohomologyCast_trans]
  have h3 : cupProduct 2 4 y (cupPowEven y 2) =
      cohomologyCast (by omega : 2 * 3 = 2 + 4) (cupPowEven y 3) := by
    change cupProduct 2 4 y (cupPowEven y 2) =
      cohomologyCast (by omega : 2 * 3 = 2 + 4)
        (cohomologyCast (by omega : 2 + 2 * 2 = 2 * 3) (cupProduct 2 4 y (cupPowEven y 2)))
    rw [cohomologyCast_trans, cohomologyCast_rfl]
  have h4 : cupProduct 2 (2 + 4) y (cupProduct 2 4 y (cupPowEven y 2)) =
      cohomologyCast (by omega : 2 + 6 = 2 + (2 + 4))
        (cupProduct 2 6 y (cupPowEven y 3)) := by
    rw [h3]; rfl
  rw [h4, cohomologyCast_trans]
  rfl

private lemma exists_sq4_ne_zero_sq1_zero (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (hS : SteenrodSquaresAxioms S) (hσ : SuspensionProps S σ) :
    ∀ (m : ℕ), 4 ≤ m →
      ∃ (X : Type) (_ : TopologicalSpace X) (x : SingCohomology X m),
        S.sq 1 m x = 0 ∧ S.sq 4 m x ≠ 0 := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    let x4 : SingCohomology CPInf 4 := cupPowEven cpInfGenerator 2
    have hsq1_4 : S.sq 1 4 x4 = 0 := by
      haveI : Subsingleton (SingCohomology CPInf (2 * 2 + 1)) := cpInf_odd_subsingleton 2
      exact Subsingleton.elim _ _
    have hsq4_4 : S.sq 4 4 x4 ≠ 0 := by
      rw [hS.sq_degree_eq_cup 4 x4, cupPowEven_two_sq_eq_four]
      exact cpInf_pow_ne_zero 4
    exact ⟨CPInf, inferInstance, x4, hsq1_4, hsq4_4⟩
  | succ k ih =>
    obtain ⟨X, hX, x, hsq1, hsq4⟩ := ih (by omega)
    letI : TopologicalSpace X := hX
    refine ⟨Suspension X, inferInstance, σ.susp (4 + k) (by omega) x, ?_, ?_⟩
    · change S.sq 1 ((4 + k) + 1) (σ.susp (4 + k) (by omega) x) = 0
      rw [← hσ.susp_sq 1 (4 + k) (by omega) x, hsq1, map_zero, map_zero]
    · intro h0
      change S.sq 4 ((4 + k) + 1) (σ.susp (4 + k) (by omega) x) = 0 at h0
      rw [← hσ.susp_sq 4 (4 + k) (by omega) x] at h0
      have h1 : σ.susp ((4 + k) + 4) (by omega) (S.sq 4 (4 + k) x) = 0 :=
        (cohomologyCast _).injective (by rw [h0, map_zero])
      exact hsq4 ((σ.susp ((4 + k) + 4) (by omega)).injective (by rw [h1, map_zero]))

private lemma exists_sq3_sq1_ne_zero (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (hS : SteenrodSquaresAxioms S) (hσ : SuspensionProps S σ) :
    ∀ (m : ℕ), 4 ≤ m →
      ∃ (X : Type) (_ : TopologicalSpace X) (x : SingCohomology X m),
        S.sq 3 (m + 1) (S.sq 1 m x) ≠ 0 := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact sq3Sq1NonzeroDeg4 S hS
  | succ k ih =>
    obtain ⟨X, hX, x, hsq31⟩ := ih (by omega)
    letI : TopologicalSpace X := hX
    refine ⟨Suspension X, inferInstance, σ.susp (4 + k) (by omega) x, ?_⟩
    intro h0
    change S.sq 3 (((4 + k) + 1) + 1) (S.sq 1 ((4 + k) + 1) (σ.susp (4 + k) (by omega) x)) = 0 at h0
    rw [← hσ.susp_sq 1 (4 + k) (by omega) x,
      sq_cast S 3 (by omega : ((4 + k) + 1) + 1 = ((4 + k) + 1) + 1),
      ← hσ.susp_sq 3 ((4 + k) + 1) (by omega) (S.sq 1 (4 + k) x),
      cohomologyCast_trans] at h0
    have h1 : σ.susp (((4 + k) + 1) + 3) (by omega)
        (S.sq 3 ((4 + k) + 1) (S.sq 1 (4 + k) x)) = 0 :=
      (cohomologyCast _).injective (by rw [h0, map_zero])
    exact hsq31 ((σ.susp (((4 + k) + 1) + 3) (by omega)).injective (by rw [h1, map_zero]))

private lemma rep_on_counit (ι : EMFundClasses) {X : Type} [TopologicalSpace X]
    (m : ℕ) (hm : 1 ≤ m) (x : SingCohomology X m) :
    ∃ f : C(GeomReal (singSimpSet X), emSpace m),
      cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m x := by
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 m hm x
  refine ⟨geomRealMap φ, ?_⟩
  apply (geomRealCohomIso (singSimpSet X) m).1
  rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]

private lemma counit_cohomologyMap_injective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Injective (cohomologyMap (geomRealCounit X) q) := by
  intro a b hab
  have ha := geomRealUnitCohom_counit X q a
  have hb := geomRealUnitCohom_counit X q b
  rw [← ha, ← hb, hab]

/-! ### Indeterminacy containment and iterated suspension injection -/

private lemma sq4_mem_indeterminacyPsi (S : SteenrodSquareOperations)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    S.sq 4 m u ∈ indeterminacyPsi S m := by
  apply Submodule.mem_iSup_of_mem (0 : Fin 3)
  exact ⟨u, rfl⟩

private lemma sq3_sq1_mem_indeterminacyPsi (S : SteenrodSquareOperations)
    (hS : SteenrodSquaresAxioms S) {X : Type} [TopologicalSpace X]
    (m : ℕ) (u : SingCohomology X m) :
    cohomologyCast (by omega : (m + 1) + 3 = m + 4) (S.sq 3 (m + 1) (S.sq 1 m u)) ∈
      indeterminacyPsi S m := by
  have hadem := hS.sq_adem (a := 1) (b := 2) (by omega) (by omega) (m + 1) (S.sq 1 m u)
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hadem
  have hc0 : ((Nat.choose (2 - 0 - 1) (1 - 2 * 0) : ℕ) : ZMod 2) = 1 := by decide
  have h12 : S.sq 1 ((m + 1) + 2) (S.sq 2 (m + 1) (S.sq 1 m u)) =
      cohomologyCast (by omega : (m + 1) + 3 = ((m + 1) + 2) + 1)
        (S.sq 3 (m + 1) (S.sq 1 m u)) := by
    rw [hadem]
    simp only [Nat.le_refl, ↓reduceDIte, hc0, one_smul]
    rw [hS.sq_zero]
    rfl
  have hpd : psiDeg 2 = 4 := rfl
  have hpc : psiCoefDeg 2 = 1 := rfl
  have hdeg1 : (m + 1) + 2 = m + psiDeg 2 - 1 := by omega
  have hdeg2 : (m + psiDeg 2 - 1) + 1 = m + 4 := by omega
  apply Submodule.mem_iSup_of_mem (2 : Fin 3)
  refine ⟨cohomologyCast hdeg1 (S.sq 2 (m + 1) (S.sq 1 m u)), ?_⟩
  change cohomologyCast hdeg2
    (S.sq 1 (m + psiDeg 2 - 1) (cohomologyCast hdeg1 (S.sq 2 (m + 1) (S.sq 1 m u)))) = _
  rw [sq_cast S 1 hdeg1, h12, cohomologyCast_trans, cohomologyCast_trans]

private lemma emSpace_deg4_inj_fin2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hdim4 : EMSpaceDeg4BaseDimBound) :
    ∀ (m : ℕ), 4 ≤ m →
      ∃ g : SingCohomology (emSpace m) (m + 4) →ₗ[ZMod 2] (Fin 2 → ZMod 2),
        Function.Injective g := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact hdim4
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih (by omega)
    obtain ⟨ε, hε⟩ := emSpaceSuspDeg4Inj (4 + k) (by omega)
    let step : SingCohomology (emSpace (4 + (k + 1))) ((4 + (k + 1)) + 4) →ₗ[ZMod 2]
        SingCohomology (emSpace (4 + k)) ((4 + k) + 4) :=
      (σ.susp ((4 + k) + 4) (by omega)).symm.toLinearMap.comp
        ((cohomologyCast (by omega : (4 + k) + 5 = ((4 + k) + 4) + 1)).toLinearMap.comp
          ((cohomologyMap ε ((4 + k) + 5)).comp
            (cohomologyCast (by omega : (4 + (k + 1)) + 4 = (4 + k) + 5)).toLinearMap))
    refine ⟨g.comp step, hg.comp ?_⟩
    intro x y hxy
    have h1 := (σ.susp ((4 + k) + 4) (by omega)).symm.injective hxy
    have h2 := (cohomologyCast (by omega : (4 + k) + 5 = ((4 + k) + 4) + 1)).injective h1
    have h3 := hε h2
    exact (cohomologyCast (by omega : (4 + (k + 1)) + 4 = (4 + k) + 5)).injective h3

/-! ### Main reduction theorem -/

/-- `EMSpaceDeg4BaseDimBound` implies `StableEMDeg4SpanPsi`. -/
theorem stableEMDeg4SpanPsi_of_baseDim (hdim4 : EMSpaceDeg4BaseDimBound) :
    StableEMDeg4SpanPsi := by
  intro S σ hS hσ ι m hm w
  have hm4 : 4 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨g, hg⟩ := emSpace_deg4_inj_fin2 S σ hdim4 m hm4
  let a : SingCohomology (emSpace m) (m + 4) := S.sq 4 m (ι.ι m)
  let b : SingCohomology (emSpace m) (m + 4) :=
    cohomologyCast (by omega : (m + 1) + 3 = m + 4) (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m)))
  have ha_ne_zero : a ≠ 0 := by
    intro h0
    obtain ⟨X, hX, x, _, hsq4⟩ := exists_sq4_ne_zero_sq1_zero S σ hS hσ.props m hm4
    letI : TopologicalSpace X := hX
    obtain ⟨f, hf⟩ := rep_on_counit ι m hm1 x
    have hpull : cohomologyMap f (m + 4) a = 0 := by rw [h0, map_zero]
    dsimp only [a] at hpull
    rw [← hS.natural 4 f m (ι.ι m), hf, hS.natural 4 (geomRealCounit X) m x] at hpull
    exact hsq4 (counit_cohomologyMap_injective X (m + 4) (by rw [hpull, map_zero]))
  have hb_ne_zero : b ≠ 0 := by
    intro h0
    obtain ⟨X, hX, x, hsq31⟩ := exists_sq3_sq1_ne_zero S σ hS hσ.props m hm4
    letI : TopologicalSpace X := hX
    obtain ⟨f, hf⟩ := rep_on_counit ι m hm1 x
    have hpull : cohomologyMap f (m + 4) b = 0 := by rw [h0, map_zero]
    dsimp only [b] at hpull
    rw [cohomologyMap_cast, ← hS.natural 3 f (m + 1), ← hS.natural 1 f m, hf,
      hS.natural 1 (geomRealCounit X) m, hS.natural 3 (geomRealCounit X) (m + 1),
      ← cohomologyMap_cast] at hpull
    have hcast0 : cohomologyCast (by omega : (m + 1) + 3 = m + 4)
        (S.sq 3 (m + 1) (S.sq 1 m x)) = 0 :=
      counit_cohomologyMap_injective X (m + 4) (by rw [hpull, map_zero])
    exact hsq31 ((cohomologyCast (by omega : (m + 1) + 3 = m + 4)).injective
      (by rw [hcast0, map_zero]))
  have hab : a ≠ b := by
    intro heq
    obtain ⟨X, hX, x, hsq1, hsq4⟩ := exists_sq4_ne_zero_sq1_zero S σ hS hσ.props m hm4
    letI : TopologicalSpace X := hX
    obtain ⟨f, hf⟩ := rep_on_counit ι m hm1 x
    have hpull := congrArg (cohomologyMap f (m + 4)) heq
    dsimp only [a, b] at hpull
    rw [← hS.natural 4 f m (ι.ι m), cohomologyMap_cast, ← hS.natural 3 f (m + 1),
      ← hS.natural 1 f m, hf, hS.natural 4 (geomRealCounit X) m,
      hS.natural 1 (geomRealCounit X) m, hsq1, map_zero, map_zero, map_zero] at hpull
    exact hsq4 (counit_cohomologyMap_injective X (m + 4) (by rw [hpull, map_zero]))
  have ha_mem : a ∈ indeterminacyPsi S m := sq4_mem_indeterminacyPsi S m (ι.ι m)
  have hb_mem : b ∈ indeterminacyPsi S m := sq3_sq1_mem_indeterminacyPsi S hS m (ι.ι m)
  rcases mem_span_two_of_inj_fin2 g hg ha_ne_zero hb_ne_zero hab w with rfl | rfl | rfl | rfl
  · exact Submodule.zero_mem _
  · exact ha_mem
  · exact hb_mem
  · exact Submodule.add_mem _ ha_mem hb_mem

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4
