import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt

/-!
# Chain Simplices in the Fat Barycentric Subdivision `N(Δ_+ ↓ A)`

Constructs `fatChainSimplex A x S hS_ne hS_mono : FatBarySimplex A k` from any monotone
family of nonempty vertex subsets `S : Fin (k + 1) → Finset (Fin (d + 1))` of a `d`-simplex `x`,
and proves its functoriality under simplicial operators, injective face maps, and `fatBaryLastVertex`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.ChainSimplex

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexPt

/-- Extensionality for `FatBarySimplex A n`. -/
lemma fatBarySimplex_ext {A : SimpSet} {n : ℕ} {x y : FatBarySimplex A n}
    (hdims : x.dims = y.dims)
    (hsimps : ∀ i, HEq (x.simplices i) (y.simplices i))
    (hmorph : ∀ {i j : Fin (n + 1)} (hij : i ≤ j), HEq (x.morph hij) (y.morph hij)) :
    x = y := by
  cases x with
  | mk dx sx mx _ _ _ _ =>
    cases y with
    | mk dy sy my _ _ _ _ =>
      dsimp only at hdims hsimps hmorph
      subst hdims
      have hs : sx = sy := funext fun i => eq_of_heq (hsimps i)
      have hm : @mx = @my := by
        funext i j hij
        exact eq_of_heq (hmorph hij)
      subst hs
      subst hm
      rfl

/-- Canonical injective simplicial operator `[|S₁| - 1] ↪ [|S₂| - 1]` induced by `S₁ ⊆ S₂`. -/
def subFaceIncl {d : ℕ} {S₁ S₂ : Finset (Fin (d + 1))} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hsub : S₁ ⊆ S₂) :
    SimplexCategory.mk (S₁.card - 1) ⟶ SimplexCategory.mk (S₂.card - 1) :=
  let e₁ := S₁.orderIsoOfFin (Nat.sub_add_cancel h₁.card_pos).symm
  let e₂ := S₂.orderIsoOfFin (Nat.sub_add_cancel h₂.card_pos).symm
  SimplexCategory.mkHom
    ⟨fun i => e₂.symm ⟨(e₁ i).1, hsub (e₁ i).2⟩,
     fun _ _ hij => e₂.symm.monotone (show (e₁ _).1 ≤ (e₁ _).1 from e₁.monotone hij)⟩

lemma subFaceIncl_inj {d : ℕ} {S₁ S₂ : Finset (Fin (d + 1))} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hsub : S₁ ⊆ S₂) : Function.Injective (subFaceIncl h₁ h₂ hsub).toOrderHom := by
  intro i j hij
  let e₁ := S₁.orderIsoOfFin (Nat.sub_add_cancel h₁.card_pos).symm
  let e₂ := S₂.orderIsoOfFin (Nat.sub_add_cancel h₂.card_pos).symm
  have hval : (e₁ i).1 = (e₁ j).1 := by
    have h := congrArg (fun k => (e₂ k).1) hij
    simpa [subFaceIncl, e₁, e₂] using h
  exact Fin.ext (congrArg Fin.val (e₁.injective (Subtype.ext hval)))

lemma subFaceIncl_id {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    subFaceIncl hS hS (Finset.Subset.refl S) = 𝟙 (SimplexCategory.mk (S.card - 1)) := by
  apply SimplexCategory.Hom.ext
  ext i
  let e := S.orderIsoOfFin (Nat.sub_add_cancel hS.card_pos).symm
  have h : e.symm (e i) = i := e.symm_apply_apply i
  exact congrArg Fin.val h

lemma subFaceIncl_comp {d : ℕ} {S₁ S₂ S₃ : Finset (Fin (d + 1))}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty)
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    subFaceIncl h₁ h₂ h₁₂ ≫ subFaceIncl h₂ h₃ h₂₃ =
      subFaceIncl h₁ h₃ (h₁₂.trans h₂₃) := by
  apply SimplexCategory.Hom.ext
  ext i
  let e₁ := S₁.orderIsoOfFin (Nat.sub_add_cancel h₁.card_pos).symm
  let e₂ := S₂.orderIsoOfFin (Nat.sub_add_cancel h₂.card_pos).symm
  let e₃ := S₃.orderIsoOfFin (Nat.sub_add_cancel h₃.card_pos).symm
  have h2 : (e₂ (e₂.symm ⟨(e₁ i).1, h₁₂ (e₁ i).2⟩)).1 = (e₁ i).1 := by simp
  change (e₃.symm ⟨(e₂ (e₂.symm ⟨(e₁ i).1, h₁₂ (e₁ i).2⟩)).1, _⟩).1 =
    (e₃.symm ⟨(e₁ i).1, _⟩).1
  congr 1
  apply congrArg e₃.symm
  exact Subtype.ext h2

lemma subFaceIncl_comp_subFaceHom {d : ℕ} {S₁ S₂ : Finset (Fin (d + 1))}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) :
    subFaceIncl h₁ h₂ hsub ≫ subFaceHom S₂ h₂ = subFaceHom S₁ h₁ := by
  apply SimplexCategory.Hom.ext
  ext i
  let e₁ := S₁.orderIsoOfFin (Nat.sub_add_cancel h₁.card_pos).symm
  let e₂ := S₂.orderIsoOfFin (Nat.sub_add_cancel h₂.card_pos).symm
  change (e₂ (e₂.symm ⟨(e₁ i).1, hsub (e₁ i).2⟩)).1.1 = (e₁ i).1.1
  simp

/-- Build a `k`-simplex of `fatBarySimpSet A` from a monotone family of nonempty vertex subsets
of a `d`-simplex `x : A.obj d`. -/
def fatChainSimplex (A : SimpSet) {d k : ℕ} (x : A.obj d)
    (S : Fin (k + 1) → Finset (Fin (d + 1)))
    (hS_ne : ∀ i, (S i).Nonempty)
    (hS_mono : ∀ ⦃i j⦄, i ≤ j → S i ⊆ S j) :
    FatBarySimplex A k where
  dims i := (S i).card - 1
  simplices i := A.map (subFaceHom (S i) (hS_ne i)) x
  morph {i j} hij := subFaceIncl (hS_ne i) (hS_ne j) (hS_mono hij)
  morph_inj hij := subFaceIncl_inj (hS_ne _) (hS_ne _) (hS_mono hij)
  morph_id i := subFaceIncl_id (S i) (hS_ne i)
  morph_comp hij hjk := subFaceIncl_comp (hS_ne _) (hS_ne _) (hS_ne _) (hS_mono hij) (hS_mono hjk)
  compat hij := by
    rw [← A.map_comp, subFaceIncl_comp_subFaceHom]

/-- Reindexing `fatChainSimplex` along a simplicial operator `β : [m] ⟶ [k]` agrees with
composing the subset family with `β`. -/
lemma fatChainSimplex_map_eq (A : SimpSet) {d m k : ℕ} (x : A.obj d)
    (β : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (S : Fin (k + 1) → Finset (Fin (d + 1)))
    (hS_ne : ∀ i, (S i).Nonempty)
    (hS_mono : ∀ ⦃i j⦄, i ≤ j → S i ⊆ S j)
    (T : Fin (m + 1) → Finset (Fin (d + 1)))
    (hT_ne : ∀ i, (T i).Nonempty)
    (hT_mono : ∀ ⦃i j⦄, i ≤ j → T i ⊆ T j)
    (hST : ∀ i, S (β.toOrderHom i) = T i) :
    (fatBarySimpSet A).map β (fatChainSimplex A x S hS_ne hS_mono) =
      fatChainSimplex A x T hT_ne hT_mono := by
  have hfun : (fun i => S (β.toOrderHom i)) = T := funext hST
  apply fatBarySimplex_ext
  · funext i; dsimp only [fatBarySimpSet, fatChainSimplex]; rw [hST i]
  · intro i
    dsimp only [fatBarySimpSet, fatChainSimplex]
    generalize_proofs h1 h2
    revert h1
    rw [hST i]
    intro h1
    rfl
  · intro i j hij
    dsimp only [fatBarySimpSet, fatChainSimplex]
    generalize_proofs h1 h2 h3 h4 h5 h6
    revert h1 h2 h3
    rw [hST i, hST j]
    intro h1 h2 h3
    rfl

private lemma eqToHom_strictMono' {a b : ℕ} (h : a = b) :
    StrictMono (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom := by
  subst h; intro x y hxy; exact hxy

private lemma eqToHom_comp_symm' {a b : ℕ} (h : a = b) (i : Fin (b + 1)) :
    (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom
      ((eqToHom (congrArg SimplexCategory.mk h.symm)).toOrderHom i) = i := by
  subst h; rfl

/-- Naturality of `subFaceHom` under an injective operator `α : [r] ↪ [d]`. -/
lemma subFaceHom_image_eq {r d : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (hα : Function.Injective α.toOrderHom) (S : Finset (Fin (r + 1))) (hS : S.Nonempty) :
    eqToHom (congrArg SimplexCategory.mk
      (show (S.image α.toOrderHom).card - 1 = S.card - 1 by
        rw [Finset.card_image_of_injective S hα])) ≫
      subFaceHom S hS ≫ α =
    subFaceHom (S.image α.toOrderHom) (hS.image _) := by
  set hcard : (S.image α.toOrderHom).card - 1 = S.card - 1 := by
    rw [Finset.card_image_of_injective S hα]
  apply SimplexCategory.Hom.ext
  have hstrict_α : StrictMono α.toOrderHom := α.toOrderHom.monotone.strictMono_of_injective hα
  have hstrict_L : StrictMono
      (eqToHom (congrArg SimplexCategory.mk hcard) ≫ subFaceHom S hS ≫ α).toOrderHom := by
    intro a b hab
    exact hstrict_α (subFaceHom_strictMono S hS (eqToHom_strictMono' hcard hab))
  have hstrict_R : StrictMono (subFaceHom (S.image α.toOrderHom) (hS.image _)).toOrderHom :=
    subFaceHom_strictMono _ _
  have him : Finset.univ.image
        (eqToHom (congrArg SimplexCategory.mk hcard) ≫ subFaceHom S hS ≫ α).toOrderHom =
      Finset.univ.image (subFaceHom (S.image α.toOrderHom) (hS.image _)).toOrderHom := by
    rw [subFaceHom_image]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(subFaceHom S hS).toOrderHom
        ((eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i),
        subFaceHom_mem S hS _, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [← subFaceHom_image S hS] at hb
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨(eqToHom (congrArg SimplexCategory.mk hcard.symm)).toOrderHom i', ?_⟩
      change α.toOrderHom ((subFaceHom S hS).toOrderHom
        ((eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom
          ((eqToHom (congrArg SimplexCategory.mk hcard.symm)).toOrderHom i'))) = _
      rw [eqToHom_comp_symm' hcard i']
  have hfun := strictMono_eq_of_image_eq hstrict_L hstrict_R him
  ext i
  exact congrArg Fin.val (congrFun hfun i)

private lemma heq_of_eqToHom_map {A : SimpSet} {a b : ℕ} (h : a = b) (x : A.obj b) :
    HEq (A.map (eqToHom (congrArg SimplexCategory.mk h)) x) x := by
  subst h; simp only [eqToHom_refl, A.map_id, heq_eq_eq]

private lemma heq_of_eqToHom_sq {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂)
    (f : SimplexCategory.mk a₁ ⟶ SimplexCategory.mk a₂)
    (g : SimplexCategory.mk b₁ ⟶ SimplexCategory.mk b₂)
    (hsq : f ≫ eqToHom (congrArg SimplexCategory.mk h₂) =
      eqToHom (congrArg SimplexCategory.mk h₁) ≫ g) :
    HEq f g := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hsq
  exact heq_of_eq hsq

/-- Naturality of `fatChainSimplex` under an injective face map `α : [r] ↪ [d]`. -/
lemma fatChainSimplex_image_eq (A : SimpSet) {r d k : ℕ} (x : A.obj d)
    (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) (hα : Function.Injective α.toOrderHom)
    (S : Fin (k + 1) → Finset (Fin (r + 1)))
    (hS_ne : ∀ i, (S i).Nonempty)
    (hS_mono : ∀ ⦃i j⦄, i ≤ j → S i ⊆ S j) :
    fatChainSimplex A x (fun i => (S i).image α.toOrderHom)
        (fun i => (hS_ne i).image _) (fun _ _ h => Finset.image_subset_image (hS_mono h)) =
      fatChainSimplex A (A.map α x) S hS_ne hS_mono := by
  have hcard : ∀ i, ((S i).image α.toOrderHom).card - 1 = (S i).card - 1 := fun i => by
    rw [Finset.card_image_of_injective (S i) hα]
  apply fatBarySimplex_ext
  · funext i; exact hcard i
  · intro i
    dsimp only [fatChainSimplex]
    have hEq := subFaceHom_image_eq α hα (S i) (hS_ne i)
    have hmap : A.map (subFaceHom ((S i).image α.toOrderHom) ((hS_ne i).image _)) x =
        A.map (eqToHom (congrArg SimplexCategory.mk (hcard i)))
          (A.map (subFaceHom (S i) (hS_ne i)) (A.map α x)) := by
      rw [← hEq, A.map_comp, A.map_comp]
    rw [hmap]
    exact heq_of_eqToHom_map (hcard i) _
  · intro i j hij
    dsimp only [fatChainSimplex]
    have hci := hcard i
    have hcj := hcard j
    have hcomp :
        subFaceIncl ((hS_ne i).image _) ((hS_ne j).image _)
          (Finset.image_subset_image (hS_mono hij)) ≫
          eqToHom (congrArg SimplexCategory.mk hcj) ≫ subFaceHom (S j) (hS_ne j) ≫ α =
        eqToHom (congrArg SimplexCategory.mk hci) ≫
          (subFaceIncl (hS_ne i) (hS_ne j) (hS_mono hij) ≫ subFaceHom (S j) (hS_ne j)) ≫ α := by
      rw [subFaceHom_image_eq α hα (S j) (hS_ne j), subFaceIncl_comp_subFaceHom,
        subFaceIncl_comp_subFaceHom, subFaceHom_image_eq α hα (S i) (hS_ne i)]
    have hcancel :
        subFaceIncl ((hS_ne i).image _) ((hS_ne j).image _)
          (Finset.image_subset_image (hS_mono hij)) ≫
          eqToHom (congrArg SimplexCategory.mk hcj) =
        eqToHom (congrArg SimplexCategory.mk hci) ≫
          subFaceIncl (hS_ne i) (hS_ne j) (hS_mono hij) := by
      apply SimplexCategory.Hom.ext
      ext a
      have hpt := congrArg (fun g => g.toOrderHom a) hcomp
      have hpt' : (subFaceHom (S j) (hS_ne j) ≫ α).toOrderHom
          ((subFaceIncl ((hS_ne i).image _) ((hS_ne j).image _)
              (Finset.image_subset_image (hS_mono hij)) ≫
            eqToHom (congrArg SimplexCategory.mk hcj)).toOrderHom a) =
          (subFaceHom (S j) (hS_ne j) ≫ α).toOrderHom
          ((eqToHom (congrArg SimplexCategory.mk hci) ≫
            subFaceIncl (hS_ne i) (hS_ne j) (hS_mono hij)).toOrderHom a) := hpt
      have hinj : Function.Injective (subFaceHom (S j) (hS_ne j) ≫ α).toOrderHom :=
        hα.comp (subFaceHom_inj (S j) (hS_ne j))
      exact congrArg Fin.val (hinj hpt')
    exact heq_of_eqToHom_sq hci hcj _ _ hcancel

/-- On `levelSet u`, `fatBaryLastVertex` recovers `A.map (levelLastVertexHom u) x`. -/
lemma fatBaryLastVertex_levelChain (A : SimpSet) {d : ℕ} (x : A.obj d) (u : StdSimplex d) :
    (fatBaryLastVertex A).toFun (levelDim u)
        (fatChainSimplex A x (levelSet u) (levelSet_nonempty u)
          (fun _ _ h => (levelSet_strictMono u).monotone h)) =
      A.map (levelLastVertexHom u) x := by
  dsimp only [fatBaryLastVertex, fatChainSimplex]
  rw [← A.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  ext m
  have hcomp := subFaceIncl_comp_subFaceHom (levelSet_nonempty u m)
    (levelSet_nonempty u (Fin.last (levelDim u)))
    ((levelSet_strictMono u).monotone (Fin.le_last m))
  have hpt := congrArg (fun g => g.toOrderHom (Fin.last ((levelSet u m).card - 1))) hcomp
  change ((subFaceHom (levelSet u (Fin.last (levelDim u)))
      (levelSet_nonempty u (Fin.last (levelDim u)))).toOrderHom
      ((subFaceIncl (levelSet_nonempty u m) (levelSet_nonempty u (Fin.last (levelDim u)))
        ((levelSet_strictMono u).monotone (Fin.le_last m))).toOrderHom
        (Fin.last ((levelSet u m).card - 1)))) =
    (subFaceHom (levelSet u m) (levelSet_nonempty u m)).toOrderHom
      (Fin.last ((levelSet u m).card - 1)) at hpt
  rw [subFaceHom_last] at hpt
  exact congrArg Fin.val hpt

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatBary.ChainSimplex
