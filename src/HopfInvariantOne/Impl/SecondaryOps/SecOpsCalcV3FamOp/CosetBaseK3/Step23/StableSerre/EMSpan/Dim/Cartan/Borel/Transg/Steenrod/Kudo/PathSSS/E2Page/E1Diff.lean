import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Ident

/-!
# `d_1`-Differential Compatibility and `EMPathE1IdentWitness`

Proves `e1Equiv_d1` for `emPathDGA n` (`1 ≤ n`) using the exact relative-coboundary decomposition
over each non-degenerate `(p + 1)`-simplex `σ`, where the `1 ≤ n` constant-map vanishing lemma
`emSimp_map_const_eq_zero` kills the fiber-difference twist on the nose.
Assembles `emPathE1IdentWitness n hn : EMPathE1IdentWitness n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Diff

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Homology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdIso
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1FiberDecomp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Ident

private abbrev epiMonoFactor :=
  @HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor.epi_mono_factor

/-! ### Part 1: Simplicial helpers (`normCoboundaryV_deg`, `stdFaceCochain`, `exists_delta_of_inj`) -/

private lemma mod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by simp
    _ = ((1 : ZMod 2) + 1) • v := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • v := by rw [h1]
    _ = 0 := zero_smul _ _

private lemma exists_adj_eq_of_not_inj {m k : ℕ}
    (γ : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk k)
    (hnotinj : ¬ Function.Injective γ.toOrderHom) :
    ∃ j : Fin (m + 1), γ.toOrderHom j.castSucc = γ.toOrderHom j.succ := by
  by_contra hno; push_neg at hno
  have hstrict : StrictMono γ.toOrderHom :=
    Fin.strictMono_iff_lt_succ.mpr fun j =>
      lt_of_le_of_ne (γ.toOrderHom.monotone (Fin.castSucc_le_succ j)) (hno j)
  exact hnotinj hstrict.injective

private lemma delta_comp_eq_of_adj {m k : ℕ}
    (γ : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk k) (j : Fin (m + 1))
    (hj : γ.toOrderHom j.castSucc = γ.toOrderHom j.succ) :
    SimplexCategory.δ j.castSucc ≫ γ = SimplexCategory.δ j.succ ≫ γ := by
  apply SimplexCategory.Hom.ext; ext a
  change (γ.toOrderHom (j.castSucc.succAbove a)).1 = (γ.toOrderHom (j.succ.succAbove a)).1
  by_cases ha : a.1 < j.1
  · have h1 : a.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr ha
    have h2 : a.castSucc < j.succ := lt_trans h1 (Fin.castSucc_lt_succ j)
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
  · by_cases ha2 : a.1 = j.1
    · have heq : a = j := Fin.ext ha2; subst heq
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ a)]
      exact congrArg Fin.val hj.symm
    · have hgt : j.1 < a.1 := by omega
      have h1 : j.castSucc ≤ a.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
      have h2 : j.succ ≤ a.castSucc := by show j.1 + 1 ≤ a.1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]

private lemma delta_comp_not_inj_of_adj {m k : ℕ}
    (γ : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk k) (j : Fin (m + 1))
    (hj : γ.toOrderHom j.castSucc = γ.toOrderHom j.succ)
    (i : Fin (m + 2)) (hi1 : i ≠ j.castSucc) (hi2 : i ≠ j.succ) :
    ¬ Function.Injective (SimplexCategory.δ i ≫ γ).toOrderHom := by
  intro hinj
  have hmem1 : ∃ a : Fin (m + 1), i.succAbove a = j.castSucc := by
    have : j.castSucc ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi1.symm
    exact this
  have hmem2 : ∃ a : Fin (m + 1), i.succAbove a = j.succ := by
    have : j.succ ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi2.symm
    exact this
  rcases hmem1 with ⟨a₁, ha₁⟩; rcases hmem2 with ⟨a₂, ha₂⟩
  have haeq : a₁ = a₂ := hinj (by
    change γ.toOrderHom (i.succAbove a₁) = γ.toOrderHom (i.succAbove a₂)
    rw [ha₁, ha₂, hj])
  subst haeq
  exact Fin.ne_of_lt (Fin.castSucc_lt_succ j) (ha₁.symm.trans ha₂)

private lemma normCoboundaryV_deg {S : SimpSet} {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {p : ℕ} (c : NormSimpCochainV S V p) (σ : S.obj (p + 1)) (hdeg : IsDegenerate S σ) :
    normCoboundaryV S V p c σ = 0 := by
  rcases hdeg with ⟨r, β, τ', hr, hσ⟩
  have hnotinj : ¬ Function.Injective β.toOrderHom := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ := exists_adj_eq_of_not_inj β hnotinj
  change ∑ i : Fin (p + 2), c.1 (S.map (SimplexCategory.δ i) σ) = 0
  have hpair : S.map (SimplexCategory.δ j.castSucc) σ = S.map (SimplexCategory.δ j.succ) σ := by
    rw [← hσ, ← S.map_comp, ← S.map_comp, delta_comp_eq_of_adj β j hj]
  have hother : ∀ i : Fin (p + 2), i ≠ j.castSucc → i ≠ j.succ →
      c.1 (S.map (SimplexCategory.δ i) σ) = 0 := by
    intro i hi1 hi2
    apply c.2
    have hni := delta_comp_not_inj_of_adj β j hj i hi1 hi2
    obtain ⟨r', β', ι', hr', hβ'_surj, hι'_inj, hfac⟩ := epiMonoFactor (SimplexCategory.δ i ≫ β)
    have hr'lt : r' < p := by
      by_contra hge
      have hreq : r' = p := by omega
      subst hreq
      exact hni (by rw [← hfac]; exact hι'_inj.comp (Finite.injective_iff_surjective.mpr hβ'_surj))
    exact ⟨r', β', S.map ι' τ', hr'lt, by rw [← hσ, ← S.map_comp, ← S.map_comp, hfac]⟩
  have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
  have hmem_succ : j.succ ∈ (Finset.univ : Finset (Fin (p + 2))).erase j.castSucc :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem_succ]
  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (p + 2))).erase j.castSucc).erase j.succ,
      c.1 (S.map (SimplexCategory.δ i) σ) = 0 :=
    Finset.sum_eq_zero fun i hi =>
      hother i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hrest, add_zero, hpair]; exact mod2_add_self _

/-- Indicator `p`-cochain on `Δ^{p+1}` supported on the `r`-th face `δ r`. -/
noncomputable def stdFaceCochain (p : ℕ) (r : Fin (p + 2)) : SimpCochain (stdSimp (p + 1)) p :=
  fun γ => if γ = SimplexCategory.δ r then 1 else 0

private lemma delta_inj_fin {p : ℕ} {i r : Fin (p + 2)}
    (h : SimplexCategory.δ i = SimplexCategory.δ r) : i = r := by
  by_contra hne
  have hmem : i ∈ Set.range r.succAbove := by rw [Fin.range_succAbove]; exact hne
  rcases hmem with ⟨a, ha⟩
  have : i.succAbove a = i := by
    have := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) => f.toOrderHom a) h
    exact this.trans ha
  exact Fin.succAbove_ne i a this

lemma simpCoboundary_stdFaceCochain (p : ℕ) (r : Fin (p + 2)) :
    simpCoboundary (stdSimp (p + 1)) p (stdFaceCochain p r) = stdTopCochain (p + 1) := by
  ext γ
  change ∑ i : Fin (p + 2), stdFaceCochain p r (SimplexCategory.δ i ≫ γ) = stdTopCochain (p + 1) γ
  by_cases hid : γ = 𝟙 (SimplexCategory.mk (p + 1))
  · subst hid
    simp only [Category.comp_id, stdTopCochain, if_pos rfl, stdFaceCochain]
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir; exact if_neg fun h => hir (delta_inj_fin h)
    · intro h; exact absurd (Finset.mem_univ r) h
  · simp only [stdTopCochain, if_neg hid]
    have hnotinj : ¬ Function.Injective γ.toOrderHom := by
      intro hinj
      apply hid
      have hstrict : StrictMono γ.toOrderHom := γ.toOrderHom.monotone.strictMono_of_injective hinj
      apply SimplexCategory.Hom.ext; ext a
      change (γ.toOrderHom a).1 = a.1
      have hge : ∀ x : Fin (p + 2), x.1 ≤ (γ.toOrderHom x).1 := by
        intro x
        induction x using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have hlt : (γ.toOrderHom j.castSucc).1 < (γ.toOrderHom j.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j)
          simp only [Fin.coe_castSucc, Fin.val_succ] at ih ⊢; omega
      have hle : ∀ x : Fin (p + 2), (γ.toOrderHom x).1 ≤ x.1 := by
        intro x
        induction x using Fin.reverseInduction with
        | last =>
          have hlt := (γ.toOrderHom (Fin.last (p + 1))).isLt
          simp only [SimplexCategory.len_mk] at hlt
          change (γ.toOrderHom (Fin.last (p + 1))).1 ≤ p + 1; omega
        | cast j ih =>
          have hlt : (γ.toOrderHom j.castSucc).1 < (γ.toOrderHom j.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j)
          simp only [Fin.coe_castSucc, Fin.val_succ] at ih ⊢; omega
      exact le_antisymm (hle a) (hge a)
    obtain ⟨j, hj⟩ := exists_adj_eq_of_not_inj γ hnotinj
    have hpair := delta_comp_eq_of_adj γ j hj
    have hother : ∀ i : Fin (p + 2), i ≠ j.castSucc → i ≠ j.succ →
        stdFaceCochain p r (SimplexCategory.δ i ≫ γ) = 0 := by
      intro i hi1 hi2
      simp only [stdFaceCochain, ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      apply delta_comp_not_inj_of_adj γ j hj i hi1 hi2
      rw [heq]; exact Fin.succAbove_right_injective
    have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
    have hmem_succ : j.succ ∈ (Finset.univ : Finset (Fin (p + 2))).erase j.castSucc :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem_succ]
    have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (p + 2))).erase j.castSucc).erase j.succ,
        stdFaceCochain p r (SimplexCategory.δ i ≫ γ) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        hother i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero, hpair]; exact CharTwo.add_self_eq_zero _

private lemma exists_delta_of_inj {p : ℕ}
    (ι : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1))
    (hinj : Function.Injective ι.toOrderHom) :
    ∃ r : Fin (p + 2), ι = SimplexCategory.δ r := by
  have hns : ¬ Function.Surjective ι.toOrderHom := by
    intro hsurj
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
    omega
  unfold Function.Surjective at hns
  push_neg at hns
  rcases hns with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hstrict : StrictMono ι.toOrderHom := ι.toOrderHom.monotone.strictMono_of_injective hinj
  have hge : ∀ a : Fin (p + 1), a.1 ≤ (ι.toOrderHom a).1 := by
    intro a
    induction a using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (ι.toOrderHom j.castSucc).1 < (ι.toOrderHom j.succ).1 :=
        hstrict (Fin.castSucc_lt_succ j)
      simp only [Fin.coe_castSucc, Fin.val_succ] at ih ⊢; omega
  have hle : ∀ a : Fin (p + 1), (ι.toOrderHom a).1 ≤ a.1 + 1 := by
    intro a
    induction a using Fin.reverseInduction with
    | last =>
      have hlt := (ι.toOrderHom (Fin.last p)).isLt
      simp only [SimplexCategory.len_mk] at hlt
      change (ι.toOrderHom (Fin.last p)).1 ≤ p + 1; omega
    | cast j ih =>
      have hlt : (ι.toOrderHom j.castSucc).1 < (ι.toOrderHom j.succ).1 :=
        hstrict (Fin.castSucc_lt_succ j)
      simp only [Fin.coe_castSucc, Fin.val_succ] at ih ⊢; omega
  have hlt_r : ∀ a : Fin (p + 1), a.1 < r.1 → (ι.toOrderHom a).1 = a.1 := by
    intro a ha
    by_contra hne
    have hstep : a.1 + 1 ≤ (ι.toOrderHom a).1 := by have := hge a; omega
    have hge_all : ∀ b : Fin (p + 1), a.1 ≤ b.1 → b.1 + 1 ≤ (ι.toOrderHom b).1 := by
      intro b
      induction b using Fin.induction with
      | zero => intro hab; simp only [Fin.val_zero] at hab; have : a = 0 := Fin.ext (by change a.1 = 0; omega); subst this; exact hstep
      | succ j ih =>
        intro hab
        simp only [Fin.val_succ] at hab
        by_cases hja : a.1 = j.1 + 1
        · have : a = j.succ := Fin.ext hja; subst this; exact hstep
        · have h1 := ih (by simp only [Fin.coe_castSucc]; omega)
          have hlt : (ι.toOrderHom j.castSucc).1 < (ι.toOrderHom j.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j)
          simp only [Fin.coe_castSucc, Fin.val_succ] at h1 ⊢; omega
    have hge_two : ∀ b : Fin (p + 1), r.1 ≤ b.1 + 1 → b.1 + 2 ≤ (ι.toOrderHom b).1 := by
      intro b
      induction b using Fin.induction with
      | zero =>
        intro hrb
        simp only [Fin.val_zero] at hrb ⊢
        have h1 : 1 ≤ (ι.toOrderHom 0).1 := hge_all 0 (by simp only [Fin.val_zero]; omega)
        have hne_r : (ι.toOrderHom 0).1 ≠ r.1 := fun h => hr 0 (Fin.ext h)
        omega
      | succ j ih =>
        intro hrb
        simp only [Fin.val_succ] at hrb ⊢
        by_cases heq : r.1 = j.1 + 2
        · have h1 : j.1 + 2 ≤ (ι.toOrderHom j.succ).1 := by
            have := hge_all j.succ (by simp only [Fin.val_succ]; omega)
            simp only [Fin.val_succ] at this; exact this
          have hne_r : (ι.toOrderHom j.succ).1 ≠ r.1 := fun h => hr j.succ (Fin.ext h)
          omega
        · have h1 := ih (by simp only [Fin.coe_castSucc]; omega)
          have hlt : (ι.toOrderHom j.castSucc).1 < (ι.toOrderHom j.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j)
          simp only [Fin.coe_castSucc] at h1; omega
    have hfin := hge_two (Fin.last p) (by have := r.isLt; simp only [SimplexCategory.len_mk, Fin.val_last] at this ⊢; omega)
    have hlt_last := (ι.toOrderHom (Fin.last p)).isLt
    simp only [SimplexCategory.len_mk, Fin.val_last] at hfin hlt_last
    omega
  have hge_r : ∀ a : Fin (p + 1), r.1 ≤ a.1 → (ι.toOrderHom a).1 = a.1 + 1 := by
    intro a ha
    by_contra hne
    have hstep : (ι.toOrderHom a).1 ≤ a.1 := by have := hle a; omega
    have hle_all : ∀ b : Fin (p + 1), b.1 ≤ a.1 → (ι.toOrderHom b).1 ≤ b.1 := by
      intro b
      induction b using Fin.reverseInduction with
      | last =>
        intro hba
        simp only [Fin.val_last] at hba
        have ha_lt := a.isLt
        simp only [SimplexCategory.len_mk] at ha_lt
        have : a = Fin.last p := Fin.ext (by change a.1 = p; omega)
        subst this; exact hstep
      | cast j ih =>
        intro hba
        by_cases hja : j.1 = a.1
        · have : a = j.castSucc := Fin.ext hja.symm; subst this; exact hstep
        · have h1 := ih (by simp only [Fin.coe_castSucc, Fin.val_succ] at hba ⊢; omega)
          have hlt : (ι.toOrderHom j.castSucc).1 < (ι.toOrderHom j.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j)
          simp only [Fin.coe_castSucc, Fin.val_succ] at h1 ⊢; omega
    have hle_sub : ∀ b : Fin (p + 1), b.1 ≤ r.1 → (ι.toOrderHom b).1 + 1 ≤ b.1 := by
      intro b
      induction b using Fin.reverseInduction with
      | last =>
        intro hbr
        have h1 := hle_all (Fin.last p) (by have := a.isLt; simp only [SimplexCategory.len_mk, Fin.val_last] at this hbr ⊢; omega)
        have hne_r : (ι.toOrderHom (Fin.last p)).1 ≠ r.1 := fun h => hr (Fin.last p) (Fin.ext h)
        have hr_lt := r.isLt
        simp only [SimplexCategory.len_mk, Fin.val_last] at h1 hbr hr_lt ⊢
        omega
      | cast j ih =>
        intro hbr
        simp only [Fin.coe_castSucc] at hbr ⊢
        by_cases heq : j.1 = r.1
        · have h1 := hle_all j.castSucc (by simp only [Fin.coe_castSucc]; omega)
          have hne_r : (ι.toOrderHom j.castSucc).1 ≠ r.1 := fun h => hr j.castSucc (Fin.ext h)
          simp only [Fin.coe_castSucc] at h1; omega
        · have h1 := ih (by simp only [Fin.val_succ]; omega)
          have hlt : (ι.toOrderHom j.castSucc).1 < (ι.toOrderHom j.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j)
          simp only [Fin.val_succ] at h1; omega
    have h0 := hle_sub 0 (by simp only [Fin.val_zero]; omega)
    simp only [Fin.val_zero] at h0
    omega
  apply SimplexCategory.Hom.ext; ext a
  change (ι.toOrderHom a).1 = (r.succAbove a).1
  by_cases ha : a.1 < r.1
  · rw [hlt_r a ha, Fin.succAbove_of_castSucc_lt r a (Fin.lt_def.mpr ha)]; rfl
  · rw [hge_r a (by omega), Fin.succAbove_of_le_castSucc r a (Fin.le_def.mpr (by simp only [Fin.coe_castSucc]; omega))]; rfl

/-! ### Part 2: Pointwise boundary decomposition and `e1Equiv_d1` -/

private lemma assembleE1Cocycle_cellTriv_eq_sum_bdry {n : ℕ} (hn : 1 ≤ n) (p q : ℕ)
    (ψ : (emSimpSet (n + 1)).obj p → LinearMap.ker (simpCoboundary (emSimpSet n) q))
    (σ : (emSimpSet (n + 1)).obj (p + 1)) (hnd_σ : ¬ IsDegenerate (emSimpSet (n + 1)) σ)
    (γ : SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk (p + 1)) (y : (emSimpSet n).obj (p + q)) :
    (assembleE1Cocycle n p q ψ).1 ((cellTrivMap n (p + 1) σ).toFun (p + q) (γ, y)) =
      ∑ r : Fin (p + 2),
        if Function.Surjective γ.toOrderHom then 0
        else if IsDegenerate (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ) then 0
        else if frontSimplexHom p q ≫ γ = SimplexCategory.δ r
        then (ψ ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ)).1 ((emSimpSet n).map (backSimplexHom p q) y)
        else 0 := by
  by_cases hsurj : Function.Surjective γ.toOrderHom
  · simp only [if_pos hsurj, Finset.sum_const_zero]
    dsimp only [assembleE1Cocycle, cellAssemble]
    have hdec := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor.nondeg_decomp
      (emSimpSet (n + 1)) ((emPathProj n).toFun (p + q) ((cellTrivMap n (p + 1) σ).toFun (p + q) (γ, y)))
    have hspec := hdec.choose_spec.choose_spec.choose_spec
    have heq : (emSimpSet (n + 1)).map hdec.choose_spec.choose hdec.choose_spec.choose_spec.choose =
        (emSimpSet (n + 1)).map γ σ := by
      rw [hspec.2.2, emPathProj_cellTrivMap]
    obtain ⟨hr, _, _⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor.eilenberg_zilber_unique
        _ _ hspec.1 hsurj _ _ hspec.2.1 hnd_σ heq
    rw [dif_neg (by omega)]
  · simp only [if_neg hsurj]
    obtain ⟨k, β, ι, hk, hβ_surj, hι_inj, hfac⟩ := epiMonoFactor γ
    have hk_le : k ≤ p := by
      by_contra hgt
      have hkeq : k = p + 1 := by omega
      subst hkeq
      exact hsurj (by rw [← hfac]; exact (Finite.injective_iff_surjective.mp hι_inj).comp hβ_surj)
    by_cases hklt : k < p
    · have hL : (assembleE1Cocycle n p q ψ).1 ((cellTrivMap n (p + 1) σ).toFun (p + q) (γ, y)) = 0 := by
        obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        apply (assembleE1Cocycle n (p' + 1) q ψ).2.1
        rw [emPathProj_cellTrivMap, ← hfac, (emSimpSet (n + 1)).map_comp]
        exact ⟨k, β, (emSimpSet (n + 1)).map ι σ, by omega, rfl⟩
      rw [hL]; symm
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with _ hfront
      · rfl
      · exfalso
        have hinj : Function.Injective (frontSimplexHom p q ≫ γ).toOrderHom := by
          rw [hfront]; exact Fin.succAbove_right_injective
        have hinj' : Function.Injective (frontSimplexHom p q ≫ β).toOrderHom := by
          intro a b hab
          apply hinj
          change γ.toOrderHom ((frontSimplexHom p q).toOrderHom a) =
            γ.toOrderHom ((frontSimplexHom p q).toOrderHom b)
          rw [← hfac]
          exact congrArg ι.toOrderHom hab
        have hcard := Fintype.card_le_of_injective _ hinj'
        simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard; omega
      · rfl
    · have hkeq : k = p := by omega
      subst k
      obtain ⟨r₀, hr₀⟩ := exists_delta_of_inj ι hι_inj
      subst hr₀
      rw [Finset.sum_eq_single r₀]
      · let τ₀ := (emSimpSet (n + 1)).map (SimplexCategory.δ r₀) σ
        by_cases hdeg₀ : IsDegenerate (emSimpSet (n + 1)) τ₀
        · rw [if_pos hdeg₀]
          rcases hdeg₀ with ⟨r', β', τ', hr', hτ₀⟩
          obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
          apply (assembleE1Cocycle n (p' + 1) q ψ).2.1
          rw [emPathProj_cellTrivMap, ← hfac, (emSimpSet (n + 1)).map_comp]
          change InSkel (emSimpSet (n + 1)) p' ((emSimpSet (n + 1)).map β τ₀)
          rw [← hτ₀, ← (emSimpSet (n + 1)).map_comp]
          exact ⟨r', β ≫ β', τ', by omega, rfl⟩
        · rw [if_neg hdeg₀]
          have hproj₀ : (emPathProj n).toFun p ((emPathSimpSet n).map (SimplexCategory.δ r₀) (emConeSec n (p + 1) σ)) =
              (emPathProj n).toFun p (emConeSec n p τ₀) := by
            rw [(emPathProj n).naturality, emPathProj_coneSec, emPathProj_coneSec]
          let t₀ : (emSimpSet n).obj p :=
            emPathFiberDiff ((emPathSimpSet n).map (SimplexCategory.δ r₀) (emConeSec n (p + 1) σ))
              (emConeSec n p τ₀) hproj₀
          have htriv : (cellTrivMap n (p + 1) σ).toFun (p + q) (γ, y) =
              (cellTrivMap n p τ₀).toFun (p + q) (β, emCocycleAdd ((emSimpSet n).map β t₀) y) := by
            dsimp only [cellTrivMap]
            rw [← hfac, (emPathSimpSet n).map_comp,
              ← emPathAdd_fiberDiff ((emPathSimpSet n).map (SimplexCategory.δ r₀) (emConeSec n (p + 1) σ))
                (emConeSec n p τ₀) hproj₀,
              emPath_map_add, emPathAdd_assoc, emPathFiberIncl_add, (emPathFiberIncl n).naturality]
          rw [htriv]
          let g := fun τ => if IsDegenerate (emSimpSet (n + 1)) τ then 0
            else relProdCup (emSimpSet n) p q (ψ τ).1
          have hcp := congrArg (fun c : RelProdCochain (emSimpSet n) p (p + q) =>
              c.1 (β, emCocycleAdd ((emSimpSet n).map β t₀) y))
            (cellPullback_cellAssemble n p (p + q) g (fun _ hd => if_pos hd) τ₀)
          change (cellPullback n p τ₀ (p + q) (cellAssemble n p (p + q) g)).1
              (β, emCocycleAdd ((emSimpSet n).map β t₀) y) = _
          dsimp only at hcp
          rw [hcp]
          dsimp only [g]
          rw [if_neg hdeg₀, relProdCup_apply]
          have hiff : frontSimplexHom p q ≫ β = 𝟙 (SimplexCategory.mk p) ↔
              frontSimplexHom p q ≫ γ = SimplexCategory.δ r₀ := by
            rw [← hfac, ← Category.assoc]
            constructor
            · intro h; rw [h, Category.id_comp]
            · intro h
              apply SimplexCategory.Hom.ext; ext a
              have ha := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) => f.toOrderHom a) h
              exact congrArg Fin.val (Fin.succAbove_right_injective ha)
          by_cases hfb : frontSimplexHom p q ≫ β = 𝟙 (SimplexCategory.mk p)
          · rw [if_pos hfb, if_pos (hiff.mp hfb)]
            have hconst := back_comp_const_of_front_eq_id β hfb
            have hzero := emSimp_map_const_eq_zero hn (backSimplexHom p q ≫ β) hconst t₀
            have hmap_add : (emSimpSet n).map (backSimplexHom p q) (emCocycleAdd ((emSimpSet n).map β t₀) y) =
                emCocycleAdd ((emSimpSet n).map (backSimplexHom p q ≫ β) t₀) ((emSimpSet n).map (backSimplexHom p q) y) := by
              apply Subtype.ext; funext α; rfl
            rw [hmap_add]
            apply congrArg (ψ τ₀).1
            apply Subtype.ext; funext α
            change ((emSimpSet n).map (backSimplexHom p q ≫ β) t₀).1 α +
              ((emSimpSet n).map (backSimplexHom p q) y).1 α = _
            rw [hzero]; exact zero_add _
          · rw [if_neg hfb, if_neg (fun h => hfb (hiff.mpr h))]
      · intro r _ hne
        split_ifs with _ hfront
        · rfl
        · exfalso
          have hmem : r₀ ∈ Set.range r.succAbove := by rw [Fin.range_succAbove]; exact hne.symm
          rcases hmem with ⟨a, ha⟩
          have hfa := congrArg (fun f : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + 1) => f.toOrderHom a) hfront
          rw [← hfac] at hfa
          exact Fin.succAbove_ne r₀ ((frontSimplexHom p q ≫ β).toOrderHom a) (hfa.trans ha)
        · rfl
      · intro h; exact absurd (Finset.mem_univ r₀) h

theorem e1Equiv_d1 {n : ℕ} (hn : 1 ≤ n) (p q : ℕ) (x : filtPage (emPathDGA n) 1 p q) :
    (e1Equiv n (p + 1) q (filtD1 (emPathDGA n) p q x)).1 =
      normCoboundaryV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p (e1Equiv n p q x) := by
  obtain ⟨ψ, hψ, hx⟩ := exists_cellAssemble_rep n p q x
  rw [hx]
  funext σ
  by_cases hdeg_σ : IsDegenerate (emSimpSet (n + 1)) σ
  · rw [(e1Equiv n (p + 1) q _).2 σ hdeg_σ, normCoboundaryV_deg _ σ hdeg_σ]
  · apply (relProdCupEquiv n (p + 1) q).injective
    have hL : relProdCupEquiv n (p + 1) q ((e1Equiv n (p + 1) q (filtD1 (emPathDGA n) p q
        (mkFiltPage (emPathDGA n) 1 p q (assembleE1Cocycle n p q ψ)))).1 σ) =
        relProdToCohomClass (emSimpSet n) (p + 1) ((p + 1) + q)
          (cellPullbackKer n (p + 1) q σ
            ⟨cochainCastDGA (emPathDGA n) (Nat.succ_add p q).symm
               ((emPathDGA n).d (p + q) (assembleE1Cocycle n p q ψ).1),
             cochainCastDGA_mem_filt (emPathDGA n) _ (assembleE1Cocycle n p q ψ).2.2,
             by rw [d_cochainCastDGA, (emPathDGA n).d_sq, map_zero]; exact ((emPathDGA n).filt _ _).zero_mem⟩) :=
      (relProdCupEquiv n (p + 1) q).apply_symm_apply _
    rw [hL]
    change relProdToCohomClass (emSimpSet n) (p + 1) ((p + 1) + q) _ =
      relProdCupCohom (emSimpSet n) (p + 1) q
        (∑ r : Fin (p + 2), (e1Equiv n p q (mkFiltPage (emPathDGA n) 1 p q (assembleE1Cocycle n p q ψ))).1
          ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ))
    rw [map_sum]
    let fullCup : Fin (p + 2) → SimpCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) :=
      fun r =>
        if IsDegenerate (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ) then 0
        else simpCupCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) p q
          (simpCochainPullback (prodProj1 (stdSimp (p + 1)) (emSimpSet n)) p (stdFaceCochain p r))
          (simpCochainPullback (prodProj2 (stdSimp (p + 1)) (emSimpSet n)) q
            (ψ ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ)).1)
    let bdryPart : Fin (p + 2) → SimpCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) :=
      fun r => fun px => if Function.Surjective px.1.toOrderHom then 0 else fullCup r px
    let Δ : RelProdCochain (emSimpSet n) (p + 1) (p + q) :=
      ⟨∑ r : Fin (p + 2), (fullCup r + bdryPart r), fun α f hns => by
        simp only [Finset.sum_apply, Pi.add_apply, bdryPart, if_neg hns]
        exact Finset.sum_eq_zero fun r _ => CharTwo.add_self_eq_zero _⟩
    let rhsKer : LinearMap.ker (relProdCoboundary (emSimpSet n) (p + 1) ((p + 1) + q)) :=
      ∑ r : Fin (p + 2),
        if IsDegenerate (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ) then 0
        else relProdCupKer (emSimpSet n) (p + 1) q (ψ ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ))
    have hRHS : (∑ r : Fin (p + 2), relProdCupCohom (emSimpSet n) (p + 1) q
        ((e1Equiv n p q (mkFiltPage (emPathDGA n) 1 p q (assembleE1Cocycle n p q ψ))).1
          ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ))) =
        relProdToCohomClass (emSimpSet n) (p + 1) ((p + 1) + q) rhsKer := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hd : IsDegenerate (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ)
      · rw [if_pos hd, (e1Equiv n p q _).2 _ hd, map_zero, map_zero]
      · rw [if_neg hd, ← relProdCupCohom_toClass, ← hx, ← hψ]
    rw [hRHS, ← sub_eq_zero, ← map_sub]
    have hkill : ∀ (k : ℕ) (hk : p + q + 1 = k)
        (c : LinearMap.ker (relProdCoboundary (emSimpSet n) (p + 1) k)),
        (relProdCoboundary (emSimpSet n) (p + 1) (p + q) Δ).1 = (hk.symm ▸ c.1.1) →
        relProdToCohomClass (emSimpSet n) (p + 1) k c = 0 := by
      rintro _ rfl c hc
      change Submodule.Quotient.mk c = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨Δ, Subtype.ext (Subtype.ext hc)⟩
    refine hkill ((p + 1) + q) (Nat.succ_add p q).symm _ ?_
    ext ⟨α, f⟩
    by_cases hsurj : Function.Surjective α.toOrderHom
    · have hΔ : (relProdCoboundary (emSimpSet n) (p + 1) (p + q) Δ).1 (α, f) =
          simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) Δ.1 (α, f) := rfl
      have hfull : ∀ r : Fin (p + 2),
          simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) (fullCup r) (α, f) =
            if IsDegenerate (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ) then 0
            else (Nat.succ_add p q ▸ (relProdCup (emSimpSet n) (p + 1) q
              (ψ ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ)).1).1) (α, f) := by
        intro r
        dsimp only [fullCup]
        split_ifs with hd
        · simp [map_zero]
        · rw [simpCoboundary_simpCupCochain, simpCoboundary_pullback, simpCoboundary_stdFaceCochain,
            simpCoboundary_pullback, LinearMap.mem_ker.mp (ψ _).2, map_zero, map_zero, add_zero]
          have hgen : ∀ (m : ℕ) (hm : m = p + q + 1)
              (w : SimpCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) m),
              (hm ▸ w) (α, f) = (hm ▸ w) (α, f) := fun _ _ _ => rfl
          rfl
      have hbdry : simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q)
          (∑ r : Fin (p + 2), bdryPart r) (α, f) =
          simpCoboundary (emPathSimpSet n) (p + q) (assembleE1Cocycle n p q ψ).1
            ((cellTrivMap n (p + 1) σ).toFun (p + q + 1) (α, f)) := by
        change ∑ i : Fin (p + q + 2), (∑ r : Fin (p + 2), bdryPart r)
            (SimplexCategory.δ i ≫ α, (emSimpSet n).map (SimplexCategory.δ i) f) =
          ∑ i : Fin (p + q + 2), (assembleE1Cocycle n p q ψ).1
            ((emPathSimpSet n).map (SimplexCategory.δ i) ((cellTrivMap n (p + 1) σ).toFun (p + q + 1) (α, f)))
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (cellTrivMap n (p + 1) σ).naturality, Finset.sum_apply]
        change (∑ r : Fin (p + 2), bdryPart r (SimplexCategory.δ i ≫ α, (emSimpSet n).map (SimplexCategory.δ i) f)) =
          (assembleE1Cocycle n p q ψ).1 ((cellTrivMap n (p + 1) σ).toFun (p + q)
            (SimplexCategory.δ i ≫ α, (emSimpSet n).map (SimplexCategory.δ i) f))
        rw [assembleE1Cocycle_cellTriv_eq_sum_bdry hn p q ψ σ hdeg_σ
            (SimplexCategory.δ i ≫ α) ((emSimpSet n).map (SimplexCategory.δ i) f)]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [bdryPart, fullCup]
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · change (if frontSimplexHom p q ≫ (SimplexCategory.δ i ≫ α) = SimplexCategory.δ r then (1 : ZMod 2) else 0) * _ = _
          rw [if_pos h3, one_mul]; rfl
        · change (if frontSimplexHom p q ≫ (SimplexCategory.δ i ≫ α) = SimplexCategory.δ r then (1 : ZMod 2) else 0) * _ = _
          rw [if_neg h3, zero_mul]
      have hLHS_pull : (Nat.succ_add p q ▸ (cellPullbackKer n (p + 1) q σ
          ⟨cochainCastDGA (emPathDGA n) (Nat.succ_add p q).symm
             ((emPathDGA n).d (p + q) (assembleE1Cocycle n p q ψ).1),
           cochainCastDGA_mem_filt (emPathDGA n) _ (assembleE1Cocycle n p q ψ).2.2,
           by rw [d_cochainCastDGA, (emPathDGA n).d_sq, map_zero]; exact ((emPathDGA n).filt _ _).zero_mem⟩).1.1) (α, f) =
          simpCoboundary (emPathSimpSet n) (p + q) (assembleE1Cocycle n p q ψ).1
            ((cellTrivMap n (p + 1) σ).toFun (p + q + 1) (α, f)) := by
        have hgen : ∀ (k : ℕ) (hk : k = p + q + 1)
            (w : SimpCochain (emPathSimpSet n) (p + q + 1)),
            (hk ▸ simpCochainPullback (cellTrivMap n (p + 1) σ) k (hk.symm ▸ w)) (α, f) =
              w ((cellTrivMap n (p + 1) σ).toFun (p + q + 1) (α, f)) := by
          rintro _ rfl _; rfl
        exact hgen ((p + 1) + q) (Nat.succ_add p q) _
      have hsum_cast : ∀ (k : ℕ) (hk : k = p + q + 1)
          (c₁ c₂ : SimpCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) k),
          (hk ▸ (c₁ - c₂)) (α, f) = (hk ▸ c₁) (α, f) - (hk ▸ c₂) (α, f) := by
        rintro _ rfl _ _; rfl
      have hfin_cast : ∀ (k : ℕ) (hk : k = p + q + 1)
          (g : Fin (p + 2) → SimpCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) k),
          (hk ▸ (∑ r : Fin (p + 2), g r)) (α, f) = ∑ r : Fin (p + 2), (hk ▸ g r) (α, f) := by
        rintro _ rfl _; simp [Finset.sum_apply]
      have hsub_val : (cellPullbackKer n (p + 1) q σ
          ⟨cochainCastDGA (emPathDGA n) (Nat.succ_add p q).symm
             ((emPathDGA n).d (p + q) (assembleE1Cocycle n p q ψ).1),
           cochainCastDGA_mem_filt (emPathDGA n) _ (assembleE1Cocycle n p q ψ).2.2,
           by rw [d_cochainCastDGA, (emPathDGA n).d_sq, map_zero]; exact ((emPathDGA n).filt _ _).zero_mem⟩ - rhsKer).1.1 =
          (cellPullbackKer n (p + 1) q σ
          ⟨cochainCastDGA (emPathDGA n) (Nat.succ_add p q).symm
             ((emPathDGA n).d (p + q) (assembleE1Cocycle n p q ψ).1),
           cochainCastDGA_mem_filt (emPathDGA n) _ (assembleE1Cocycle n p q ψ).2.2,
           by rw [d_cochainCastDGA, (emPathDGA n).d_sq, map_zero]; exact ((emPathDGA n).filt _ _).zero_mem⟩).1.1 - rhsKer.1.1 := rfl
      rw [hΔ, hsub_val, hsum_cast ((p + 1) + q) (Nat.succ_add p q), hLHS_pull]
      have hΔ_expand : simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) Δ.1 (α, f) =
          (∑ r : Fin (p + 2), simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) (fullCup r) (α, f)) +
          simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) (∑ r : Fin (p + 2), bdryPart r) (α, f) := by
        change simpCoboundary _ (p + q) (∑ r : Fin (p + 2), (fullCup r + bdryPart r)) (α, f) = _
        rw [Finset.sum_add_distrib, map_add, Pi.add_apply, map_sum, Finset.sum_apply]
      rw [hΔ_expand, hbdry]
      have hR_sum : (Nat.succ_add p q ▸ rhsKer.1.1) (α, f) =
          ∑ r : Fin (p + 2), simpCoboundary (simpProd (stdSimp (p + 1)) (emSimpSet n)) (p + q) (fullCup r) (α, f) := by
        have h1 : rhsKer.1.1 = ∑ r : Fin (p + 2),
            if IsDegenerate (emSimpSet (n + 1)) ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ) then 0
            else (relProdCup (emSimpSet n) (p + 1) q (ψ ((emSimpSet (n + 1)).map (SimplexCategory.δ r) σ)).1).1 := by
          dsimp only [rhsKer]
          rw [AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> rfl
        rw [h1, hfin_cast ((p + 1) + q) (Nat.succ_add p q)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hfull r]
        split_ifs with hd
        · have : ∀ {a b : ℕ} (hab : a = b),
              (hab ▸ (0 : SimpCochain (simpProd (stdSimp (p + 1)) (emSimpSet n)) a)) = 0 := by
            rintro _ _ rfl; rfl
          rw [this]; rfl
        · rfl
      rw [hR_sum, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    · have hzero_rel : ∀ (c : RelProdCochain (emSimpSet n) (p + 1) ((p + 1) + q)),
          (Nat.succ_add p q ▸ c.1) (α, f) = 0 := by
        intro c
        have hgen : ∀ (k : ℕ) (hk : k = p + q + 1) (c' : RelProdCochain (emSimpSet n) (p + 1) k),
            (hk ▸ c'.1) (α, f) = 0 := by
          rintro _ rfl c'; exact c'.2 α f hsurj
        exact hgen ((p + 1) + q) (Nat.succ_add p q) c
      rw [(relProdCoboundary (emSimpSet n) (p + 1) (p + q) Δ).2 α f hsurj, hzero_rel _]

/-- Complete `E_1`-page identification witness for `emPathDGA n` (`1 ≤ n`). -/
noncomputable def emPathE1IdentWitness (n : ℕ) (hn : 1 ≤ n) : EMPathE1IdentWitness n where
  e1Equiv := e1Equiv n
  e1Equiv_d1 := e1Equiv_d1 hn
  e1Equiv_zero := e1Equiv_zero hn
  e1Equiv_mul_base := e1Equiv_mul_base hn

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.E1Diff
