import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.SkeletalPushout

/-!
# Skeletal Filtration and Induction Step for `fatRealProj`

Defines `skelSimpSet A k`, proves:
1. `skel_zero_isHtpyEquiv`: `fatRealProj (skelSimpSet A 0)` is a homotopy equivalence.
2. `skel_simpPushout`: `skelSimpSet A (k + 1)` is a `SimpPushout` attaching `⨆_{NonDeg A (k+1)} Δ^{k+1}`
   along `⨆_{NonDeg A (k+1)} ∂Δ^{k+1}` to `skelSimpSet A k`.
3. `bdrySimpSet_deg_gt`: all simplices of `bdrySimpSet (k + 1)` in dim `> k` are degenerate.
4. `skel_top_isHtpyEquiv`: if all simplices of `A` in dim `> N` are degenerate, then
   `IsHtpyEquiv (fatRealProj (skelSimpSet A N)) → IsHtpyEquiv (fatRealProj A)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

/-- The `k`-skeleton of a simplicial set `A`: simplices factoring through dimension `≤ k`. -/
def skelSimpSet (A : SimpSet) (k : ℕ) : SimpSet where
  obj n := { x : A.obj n // ∃ m ≤ k, ∃ (ρ : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (y : A.obj m), A.map ρ y = x }
  map α x := ⟨A.map α x.1, let ⟨m, hm, ρ, y, hy⟩ := x.2; ⟨m, hm, α ≫ ρ, y, by rw [A.map_comp, hy]⟩⟩
  map_id x := Subtype.ext (A.map_id x.1)
  map_comp α β x := Subtype.ext (A.map_comp α β x.1)

/-- The unique morphism `[n] ⟶ [0]`. -/
def toZeroHom (n : ℕ) : SimplexCategory.mk n ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

lemma hom_to_zero_eq {n : ℕ} (ρ : SimplexCategory.mk n ⟶ SimplexCategory.mk 0) :
    ρ = toZeroHom n := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.eq_zero _

lemma hom_zero_zero_eq (ρ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0) :
    ρ = 𝟙 (SimplexCategory.mk 0) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- `fatRealProj` is invariant under simplicial isomorphism. -/
lemma fatRealProj_isHtpyEquiv_of_iso {A B : SimpSet} (φ : SimpMap A B) (ψ : SimpMap B A)
    (hL : ∀ n x, ψ.toFun n (φ.toFun n x) = x) (hR : ∀ n y, φ.toFun n (ψ.toFun n y) = y)
    (hA : IsHtpyEquiv (fatRealProj A)) : IsHtpyEquiv (fatRealProj B) := by
  let eF := fatRealHomeo ψ φ hR hL
  let eG := geomRealHomeo φ ψ hL hR
  have hcomp : fatRealProj B =
      (eG : C(GeomReal A, GeomReal B)).comp
        ((fatRealProj A).comp (eF : C(FatReal B, FatReal A))) := by
    ext z; obtain ⟨⟨⟨n, y⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp [eF, eG, fatRealHomeo, geomRealHomeo, fatRealMap, geomRealMap, fatRealProj]
    rw [hR n y]
  rw [hcomp]
  exact isHtpyEquiv_comp (isHtpyEquiv_comp (isHtpyEquiv_of_homeo eF) hA) (isHtpyEquiv_of_homeo eG)

/-- `skelSimpSet A 0` is isomorphic to `⨆_{v : A.obj 0} Δ^0`, hence `fatRealProj` is a htpy equiv. -/
theorem skel_zero_isHtpyEquiv (A : SimpSet) : IsHtpyEquiv (fatRealProj (skelSimpSet A 0)) := by
  let S0 := sigmaSimpSet (fun _ : A.obj 0 => stdSimpSet 0)
  let φ : SimpMap S0 (skelSimpSet A 0) := {
    toFun := fun n p => ⟨A.map p.2 p.1, ⟨0, le_rfl, p.2, p.1, rfl⟩⟩
    naturality := fun α p => Subtype.ext (A.map_comp α p.2 p.1) }
  let ψ : SimpMap (skelSimpSet A 0) S0 := {
    toFun := fun n x => ⟨A.map (constZeroHom n) x.1, toZeroHom n⟩
    naturality := fun {m n} α x => by
      rcases x with ⟨x, r, hr, ρ, y, rfl⟩
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr; subst hr0
      refine Sigma.ext ?_ (heq_of_eq (hom_to_zero_eq _).symm)
      dsimp only [S0, sigmaSimpSet, skelSimpSet]
      rw [← A.map_comp, ← A.map_comp, ← A.map_comp, hom_zero_zero_eq ((constZeroHom m ≫ α) ≫ ρ),
          hom_zero_zero_eq (constZeroHom n ≫ ρ)] }
  refine fatRealProj_isHtpyEquiv_of_iso φ ψ ?_ ?_
    (fatRealProj_sigma_isHtpyEquiv _ fun _ => fatRealProj_stdSimpSet_isHtpyEquiv 0)
  · intro n ⟨v, ρ⟩
    refine Sigma.ext ?_ (heq_of_eq (hom_to_zero_eq ρ).symm)
    dsimp only [φ, ψ]
    rw [← A.map_comp, hom_zero_zero_eq (constZeroHom n ≫ ρ), A.map_id]
  · intro n ⟨x, r, hr, ρ, y, hy⟩
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr; subst hr0
    apply Subtype.ext; dsimp only [φ, ψ]
    rw [← hy, ← A.map_comp, ← A.map_comp,
        hom_to_zero_eq ((toZeroHom n ≫ constZeroHom n) ≫ ρ), hom_to_zero_eq ρ]

/-- A non-degenerate `r`-simplex cannot factor through a dimension `< r`. -/
private lemma nondeg_dim_le_of_factor {A : SimpSet} {n r m : ℕ}
    {π : SimplexCategory.mk n ⟶ SimplexCategory.mk r} (hπ : Function.Surjective π.toOrderHom)
    {y : NonDeg A r} {ρ : SimplexCategory.mk n ⟶ SimplexCategory.mk m} {z : A.obj m}
    (heq : A.map π y.1 = A.map ρ z) : r ≤ m := by
  by_contra hlt
  have hmr : m < r := Nat.lt_of_not_le hlt
  obtain ⟨s, hs, _⟩ := exists_pointed_section π hπ 0
  have hy : A.map (s ≫ ρ) z = y.1 := by
    rw [A.map_comp, ← heq, ← A.map_comp, hs, A.map_id]
  exact y.2 ⟨m, s ≫ ρ, z, hmr, hy⟩

/-- The `(k + 1)`-skeleton attaches `⨆_{NonDeg A (k+1)} Δ^{k+1}` along `∂Δ^{k+1}` to the `k`-skeleton. -/
def skelAttachIncl (A : SimpSet) (k : ℕ) :
    SimpMap (sigmaSimpSet (fun _ : NonDeg A (k + 1) => bdrySimpSet (k + 1)))
            (sigmaSimpSet (fun _ : NonDeg A (k + 1) => stdSimpSet (k + 1))) :=
  sigmaSimpMap fun _ => bdryIncl (k + 1)

def skelAttachMap (A : SimpSet) (k : ℕ) :
    SimpMap (sigmaSimpSet (fun _ : NonDeg A (k + 1) => bdrySimpSet (k + 1)))
            (skelSimpSet A k) where
  toFun n p := ⟨A.map p.2.1 p.1.1, by
    obtain ⟨i, α', hfac⟩ := factor_through_delta_of_not_surj p.2.1 p.2.2
    exact ⟨k, le_rfl, α', A.map (SimplexCategory.δ i) p.1.1, by rw [← A.map_comp, hfac]⟩⟩
  naturality α p := Subtype.ext (A.map_comp α p.2.1 p.1.1)

def skelSubIncl (A : SimpSet) (k : ℕ) :
    SimpMap (skelSimpSet A k) (skelSimpSet A (k + 1)) where
  toFun _ x := ⟨x.1, let ⟨m, hm, ρ, y, hy⟩ := x.2; ⟨m, Nat.le_succ_of_le hm, ρ, y, hy⟩⟩
  naturality _ _ := rfl

def skelCellMap (A : SimpSet) (k : ℕ) :
    SimpMap (sigmaSimpSet (fun _ : NonDeg A (k + 1) => stdSimpSet (k + 1)))
            (skelSimpSet A (k + 1)) where
  toFun _ p := ⟨A.map p.2 p.1.1, ⟨k + 1, le_rfl, p.2, p.1.1, rfl⟩⟩
  naturality α p := Subtype.ext (A.map_comp α p.2 p.1.1)

lemma skel_simpPushout (A : SimpSet) (k : ℕ) :
    SimpPushout (skelAttachIncl A k) (skelAttachMap A k) (skelSubIncl A k) (skelCellMap A k) where
  comm _ _ := rfl
  jB_inj _ _ _ h := by
    have hval : (Subtype.val : (skelSimpSet A (k + 1)).obj _ → A.obj _) _ = _ := congrArg Subtype.val h
    exact Subtype.ext hval
  cover n p := by
    rcases p with ⟨x, m, hm, ρ, z, hz⟩
    obtain ⟨r, π, y, hπ, hy⟩ := ez_exists A n x
    have hrm : r ≤ m := nondeg_dim_le_of_factor hπ (hy.trans hz.symm)
    by_cases hrk : r ≤ k
    · exact Or.inl ⟨⟨x, ⟨r, hrk, π, y.1, hy⟩⟩, rfl⟩
    · have hr : r = k + 1 := by omega
      subst hr; exact Or.inr ⟨⟨y, π⟩, Subtype.ext hy⟩
  disj n a b hab := by
    rcases a with ⟨y, α⟩; rcases b with ⟨x, m, hm, ρ, z, hz⟩
    have hval : A.map α y.1 = x := congrArg Subtype.val hab
    have heq : A.map α y.1 = A.map ρ z := hval.trans hz.symm
    have hns : ¬ Function.Surjective α.toOrderHom := fun hsurj => by
      have := nondeg_dim_le_of_factor hsurj heq; omega
    exact ⟨⟨y, ⟨α, hns⟩⟩, rfl, Subtype.ext hval⟩
  jA_inj_out n a₁ a₂ hab := by
    rcases a₁ with ⟨y₁, α₁⟩; rcases a₂ with ⟨y₂, α₂⟩
    by_cases hsurj₁ : Function.Surjective α₁.toOrderHom
    · right
      have heq : A.map α₁ y₁.1 = A.map α₂ y₂.1 := congrArg Subtype.val hab
      have hsurj₂ : Function.Surjective α₂.toOrderHom := by
        by_contra hns₂
        obtain ⟨i, α', hfac⟩ := factor_through_delta_of_not_surj α₂ hns₂
        have heq' : A.map α₁ y₁.1 = A.map α' (A.map (SimplexCategory.δ i) y₂.1) := by
          rw [← A.map_comp, hfac]; exact heq
        have := nondeg_dim_le_of_factor hsurj₁ heq'; omega
      obtain ⟨_, hy, hα⟩ := ez_unique hsurj₁ hsurj₂ heq
      exact Sigma.ext hy (heq_of_eq hα)
    · exact Or.inl ⟨⟨y₁, ⟨α₁, hsurj₁⟩⟩, rfl⟩

/-- Every simplex of `bdrySimpSet (k + 1)` of dimension `> k` is degenerate. -/
lemma bdrySimpSet_deg_gt (k : ℕ) :
    ∀ d > k, ∀ x : (bdrySimpSet (k + 1)).obj d, IsDegenerate (bdrySimpSet (k + 1)) x := by
  intro d hd ⟨α, hns⟩
  obtain ⟨i, α', hfac⟩ := factor_through_delta_of_not_surj α hns
  have hδ_ns : ¬ Function.Surjective (SimplexCategory.δ i).toOrderHom := fun hsurj => by
    have hc := Fintype.card_le_of_surjective (SimplexCategory.δ i).toOrderHom hsurj
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at hc; omega
  exact ⟨k, α', ⟨SimplexCategory.δ i, hδ_ns⟩, hd, Subtype.ext hfac⟩

/-- If every simplex of `A` in dimension `> N` is degenerate, then `skelSimpSet A N ≅ A`. -/
lemma skel_top_isHtpyEquiv {A : SimpSet} {N : ℕ}
    (hN : ∀ d > N, ∀ x : A.obj d, IsDegenerate A x)
    (hsk : IsHtpyEquiv (fatRealProj (skelSimpSet A N))) : IsHtpyEquiv (fatRealProj A) := by
  let φ : SimpMap (skelSimpSet A N) A := { toFun := fun _ x => x.1, naturality := fun _ _ => rfl }
  let ψ : SimpMap A (skelSimpSet A N) := {
    toFun := fun n x => ⟨x, by
      obtain ⟨m, ρ, y, _, hy⟩ := ez_exists A n x
      have hm : m ≤ N := by by_contra hgt; exact y.2 (hN m (Nat.lt_of_not_le hgt) y.1)
      exact ⟨m, hm, ρ, y.1, hy⟩⟩
    naturality := fun _ _ => rfl }
  exact fatRealProj_isHtpyEquiv_of_iso φ ψ (fun _ _ => rfl) (fun _ _ => rfl) hsk

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection
