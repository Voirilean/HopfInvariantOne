import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism

/-!
# Relative Cochains and Cup Product on `(Δ^p, ∂Δ^p) × F`

Defines the standard simplicial `p`-simplex `stdSimp p`, the relative cochain complex
`RelProdCochain F p k` of `(Δ^p × F, ∂Δ^p × F)`, its cohomology `RelProdCohom F p k`,
and the fundamental cup product map `relProdCupCohom : H^q(F) → H^{p+q}(Δ^p × F, ∂Δ^p × F)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA

/-- Standard simplicial `p`-simplex `Δ^p`. -/
def stdSimp (p : ℕ) : SimpSet where
  obj k := SimplexCategory.mk k ⟶ SimplexCategory.mk p
  map α β := α ≫ β
  map_id _ := Category.id_comp _
  map_comp _ _ _ := Category.assoc _ _ _

/-- First projection `simpProd S T → S`. -/
def prodProj1 (S T : SimpSet) : SimpMap (simpProd S T) S where
  toFun _ x := x.1
  naturality _ _ := rfl

/-- Second projection `simpProd S T → T`. -/
def prodProj2 (S T : SimpSet) : SimpMap (simpProd S T) T where
  toFun _ x := x.2
  naturality _ _ := rfl

/-- Relative mod-2 `k`-cochains on `(Δ^p × F, ∂Δ^p × F)`: cochains vanishing whenever
the `Δ^p`-coordinate `α : [k] → [p]` is not surjective. -/
def RelProdCochain (F : SimpSet) (p k : ℕ) :
    Submodule (ZMod 2) (SimpCochain (simpProd (stdSimp p) F) k) where
  carrier := { φ | ∀ (α : SimplexCategory.mk k ⟶ SimplexCategory.mk p) (x : F.obj k),
    ¬ Function.Surjective α.toOrderHom → φ (α, x) = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ α x hns := by
    simp only [Pi.add_apply, h₁ α x hns, h₂ α x hns, add_zero]
  smul_mem' r _ h α x hns := by
    simp only [Pi.smul_apply, smul_eq_mul, h α x hns, mul_zero]

/-- Coboundary on relative cochains `RelProdCochain F p k →ₗ RelProdCochain F p (k + 1)`. -/
def relProdCoboundary (F : SimpSet) (p k : ℕ) :
    RelProdCochain F p k →ₗ[ZMod 2] RelProdCochain F p (k + 1) where
  toFun φ :=
    ⟨simpCoboundary (simpProd (stdSimp p) F) k φ.1, fun α x hns => by
      change ∑ i : Fin (k + 2), φ.1 (SimplexCategory.δ i ≫ α, F.map (SimplexCategory.δ i) x) = 0
      refine Finset.sum_eq_zero fun i _ => φ.2 (SimplexCategory.δ i ≫ α) _ ?_
      intro hsurj
      exact hns (fun b => let ⟨a, ha⟩ := hsurj b; ⟨(SimplexCategory.δ i).toOrderHom a, ha⟩)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

lemma relProdCoboundary_comp_eq_zero (F : SimpSet) (p k : ℕ) (φ : RelProdCochain F p k) :
    relProdCoboundary F p (k + 1) (relProdCoboundary F p k φ) = 0 := by
  apply Subtype.ext
  exact congrArg (fun f => f φ.1) (simpCoboundary_comp_simpCoboundary (simpProd (stdSimp p) F) k)

/-- Relative coboundary landing in the kernel of the next relative coboundary. -/
def relProdCoboundaryToKer (F : SimpSet) (p k : ℕ) :
    RelProdCochain F p k →ₗ[ZMod 2] LinearMap.ker (relProdCoboundary F p (k + 1)) where
  toFun φ := ⟨relProdCoboundary F p k φ, relProdCoboundary_comp_eq_zero F p k φ⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Relative cohomology `H^k(Δ^p × F, ∂Δ^p × F; ℤ₂)`. -/
def RelProdCohom (F : SimpSet) (p : ℕ) : ℕ → Type
  | 0 => LinearMap.ker (relProdCoboundary F p 0)
  | k + 1 => LinearMap.ker (relProdCoboundary F p (k + 1)) ⧸
      LinearMap.range (relProdCoboundaryToKer F p k)

instance instAddCommGroupRelProdCohom (F : SimpSet) (p : ℕ) :
    ∀ k, AddCommGroup (RelProdCohom F p k)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (relProdCoboundary F p 0)))
  | k + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (relProdCoboundary F p (k + 1)) ⧸
        LinearMap.range (relProdCoboundaryToKer F p k)))

instance instModuleRelProdCohom (F : SimpSet) (p : ℕ) :
    ∀ k, Module (ZMod 2) (RelProdCohom F p k)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (relProdCoboundary F p 0)))
  | k + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (relProdCoboundary F p (k + 1)) ⧸
        LinearMap.range (relProdCoboundaryToKer F p k)))

/-- Quotient projection from relative cocycles to `RelProdCohom F p k`. -/
def relProdToCohomClass (F : SimpSet) (p : ℕ) :
    ∀ k, LinearMap.ker (relProdCoboundary F p k) →ₗ[ZMod 2] RelProdCohom F p k
  | 0 => LinearMap.id
  | k + 1 => Submodule.mkQ (LinearMap.range (relProdCoboundaryToKer F p k))

/-- Fundamental top `p`-cochain `u_p` on `Δ^p`: `1` on `𝟙 [p]`, `0` elsewhere. -/
noncomputable def stdTopCochain (p : ℕ) : SimpCochain (stdSimp p) p :=
  fun α => if α = 𝟙 (SimplexCategory.mk p) then 1 else 0

private lemma exists_adj_eq_of_succ {p : ℕ}
    (γ : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk p) :
    ∃ j : Fin (p + 1), γ.toOrderHom j.castSucc = γ.toOrderHom j.succ := by
  by_contra hno; push_neg at hno
  have hstrict : StrictMono γ.toOrderHom :=
    Fin.strictMono_iff_lt_succ.mpr fun j =>
      lt_of_le_of_ne (γ.toOrderHom.monotone (Fin.castSucc_le_succ j)) (hno j)
  have hcard := Fintype.card_le_of_injective _ hstrict.injective
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
  omega

lemma simpCoboundary_stdTopCochain (p : ℕ) :
    simpCoboundary (stdSimp p) p (stdTopCochain p) = 0 := by
  ext γ
  change ∑ i : Fin (p + 2), stdTopCochain p (SimplexCategory.δ i ≫ γ) = 0
  obtain ⟨j, hj⟩ := exists_adj_eq_of_succ γ
  have hpair : SimplexCategory.δ j.castSucc ≫ γ = SimplexCategory.δ j.succ ≫ γ := by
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
  have hother : ∀ i : Fin (p + 2), i ≠ j.castSucc → i ≠ j.succ →
      stdTopCochain p (SimplexCategory.δ i ≫ γ) = 0 := by
    intro i hi1 hi2
    simp only [stdTopCochain, ite_eq_right_iff, one_ne_zero, imp_false]
    intro heq
    have hmem1 : ∃ a : Fin (p + 1), i.succAbove a = j.castSucc := by
      have : j.castSucc ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi1.symm
      exact this
    have hmem2 : ∃ a : Fin (p + 1), i.succAbove a = j.succ := by
      have : j.succ ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi2.symm
      exact this
    rcases hmem1 with ⟨a₁, ha₁⟩; rcases hmem2 with ⟨a₂, ha₂⟩
    have hinj : Function.Injective (SimplexCategory.δ i ≫ γ).toOrderHom := by
      rw [heq]; exact Function.injective_id
    have haeq : a₁ = a₂ := hinj (by
      change γ.toOrderHom (i.succAbove a₁) = γ.toOrderHom (i.succAbove a₂)
      rw [ha₁, ha₂, hj])
    subst haeq; exact Fin.ne_of_lt (Fin.castSucc_lt_succ j) (ha₁.symm.trans ha₂)
  have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
  have hmem_succ : j.succ ∈ (Finset.univ : Finset (Fin (p + 2))).erase j.castSucc :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem_succ]
  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (p + 2))).erase j.castSucc).erase j.succ,
      stdTopCochain p (SimplexCategory.δ i ≫ γ) = 0 :=
    Finset.sum_eq_zero fun i hi =>
      hother i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hrest, add_zero, hpair]; exact CharTwo.add_self_eq_zero _

/-- Relative cup product `ψ ↦ u_p ⌣ ψ : C^q(F) →ₗ RelProdCochain F p (p + q)`. -/
noncomputable def relProdCup (F : SimpSet) (p q : ℕ) :
    SimpCochain F q →ₗ[ZMod 2] RelProdCochain F p (p + q) where
  toFun ψ :=
    ⟨simpCupCochain (simpProd (stdSimp p) F) p q
       (simpCochainPullback (prodProj1 (stdSimp p) F) p (stdTopCochain p))
       (simpCochainPullback (prodProj2 (stdSimp p) F) q ψ),
     fun α x hns => by
       change stdTopCochain p (frontSimplexHom p q ≫ α) * ψ (F.map (backSimplexHom p q) x) = 0
       have hne : frontSimplexHom p q ≫ α ≠ 𝟙 (SimplexCategory.mk p) := by
         intro heq
         apply hns
         intro b
         exact ⟨(frontSimplexHom p q).toOrderHom b, by
           change (frontSimplexHom p q ≫ α).toOrderHom b = b
           rw [heq]; rfl⟩
       simp [stdTopCochain, hne]⟩
  map_add' ψ₁ ψ₂ := Subtype.ext (by
    change simpCupCochain _ p q _ (simpCochainPullback _ q (ψ₁ + ψ₂)) =
      simpCupCochain _ p q _ (simpCochainPullback _ q ψ₁) +
      simpCupCochain _ p q _ (simpCochainPullback _ q ψ₂)
    rw [map_add, map_add])
  map_smul' r ψ := Subtype.ext (by
    change simpCupCochain _ p q _ (simpCochainPullback _ q (r • ψ)) =
      r • simpCupCochain _ p q _ (simpCochainPullback _ q ψ)
    rw [map_smul, map_smul])

lemma relProdCup_apply (F : SimpSet) (p q : ℕ) (ψ : SimpCochain F q)
    (α : SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p) (x : F.obj (p + q)) :
    (relProdCup F p q ψ).1 (α, x) =
      if frontSimplexHom p q ≫ α = 𝟙 (SimplexCategory.mk p)
      then ψ (F.map (backSimplexHom p q) x) else 0 := by
  change (if frontSimplexHom p q ≫ α = 𝟙 (SimplexCategory.mk p) then (1 : ZMod 2) else 0) *
    ψ (F.map (backSimplexHom p q) x) = _
  split_ifs <;> simp

lemma relProdCup_coboundary (F : SimpSet) (p q : ℕ) (ψ : SimpCochain F q) :
    relProdCoboundary F p (p + q) (relProdCup F p q ψ) =
      relProdCup F p (q + 1) (simpCoboundary F q ψ) := by
  apply Subtype.ext
  change simpCoboundary (simpProd (stdSimp p) F) (p + q) (relProdCup F p q ψ).1 = _
  rw [show (relProdCup F p q ψ).1 = simpCupCochain (simpProd (stdSimp p) F) p q
    (simpCochainPullback (prodProj1 (stdSimp p) F) p (stdTopCochain p))
    (simpCochainPullback (prodProj2 (stdSimp p) F) q ψ) from rfl]
  rw [simpCoboundary_simpCupCochain]
  rw [simpCoboundary_pullback, simpCoboundary_stdTopCochain, map_zero, map_zero,
    LinearMap.zero_apply, simpCoboundary_pullback]
  have hzero : ∀ {a b : ℕ} (h : a = b),
      (h ▸ (0 : SimpCochain (simpProd (stdSimp p) F) a)) = 0 := by
    rintro a _ rfl; rfl
  rw [hzero, zero_add]
  rfl

/-- Cocycle-level relative cup map `ker d_F^q →ₗ ker d_rel^{p+q}`. -/
noncomputable def relProdCupKer (F : SimpSet) (p q : ℕ) :
    LinearMap.ker (simpCoboundary F q) →ₗ[ZMod 2]
      LinearMap.ker (relProdCoboundary F p (p + q)) where
  toFun ψ := ⟨relProdCup F p q ψ.1, LinearMap.mem_ker.mpr (by
    rw [relProdCup_coboundary, LinearMap.mem_ker.mp ψ.2, map_zero])⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Induced map on cohomology `relProdCupCohom : H^q(F) →ₗ H^{p+q}(Δ^p × F, ∂Δ^p × F)`. -/
noncomputable def relProdCupCohom (F : SimpSet) (p : ℕ) :
    ∀ q : ℕ, SimpCohomology F q →ₗ[ZMod 2] RelProdCohom F p (p + q)
  | 0 => (relProdToCohomClass F p (p + 0)).comp (relProdCupKer F p 0)
  | q + 1 =>
    Submodule.liftQ (LinearMap.range (simpCoboundaryToKer F q))
      ((relProdToCohomClass F p (p + (q + 1))).comp (relProdCupKer F p (q + 1)))
      (by
        rintro _ ⟨η, rfl⟩
        change Submodule.Quotient.mk _ = (0 : RelProdCohom F p (p + (q + 1)))
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨relProdCup F p q η, Subtype.ext ?_⟩
        exact relProdCup_coboundary F p q η)

lemma relProdCupCohom_toClass (F : SimpSet) (p q : ℕ) (ψ : LinearMap.ker (simpCoboundary F q)) :
    relProdCupCohom F p q (simpToCohomologyClass F q ψ) =
      relProdToCohomClass F p (p + q) (relProdCupKer F p q ψ) := by
  cases q <;> rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.RelProdDef
