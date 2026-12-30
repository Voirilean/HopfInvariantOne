import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex

/-!
# Sub-Simplex Faces and Monotone Chains in `sdComplex`

Maps nonempty vertex subsets `S ⊆ Fin (d + 1)` of a non-degenerate simplex `y`
to non-degenerate faces `subFace hBns y S hS : NonDegSimp B`, proves monotonicity
and naturality under injective face maps, and packages monotone chains into
simplices of `complexSimpSet (sdComplex B hBfin)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex

/-- Two strictly monotone maps `Fin k → Fin n` with the same image are equal. -/
lemma strictMono_eq_of_image_eq {k n : ℕ} {f g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have haux : ∀ m (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt : g ⟨m, hm⟩ < f ⟨m, hm⟩ := not_le.mp hgt
        have hmem : g ⟨m, hm⟩ ∈ Finset.univ.image f := by
          rw [him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hjlt : j.1 < m := by
          by_contra hge
          have hle : f ⟨m, hm⟩ ≤ f j := hf.monotone (by show m ≤ j.1; omega)
          rw [hj] at hle
          exact not_lt_of_ge hle hlt
        have heq := ih j.1 hjlt j.2
        have hgj : g j = g ⟨m, hm⟩ := heq.symm.trans hj
        have hjeq : j.1 = m := congrArg Fin.val (hg.injective hgj)
        omega
      · by_contra hgt
        have hlt : f ⟨m, hm⟩ < g ⟨m, hm⟩ := not_le.mp hgt
        have hmem : f ⟨m, hm⟩ ∈ Finset.univ.image g := by
          rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hjlt : j.1 < m := by
          by_contra hge
          have hle : g ⟨m, hm⟩ ≤ g j := hg.monotone (by show m ≤ j.1; omega)
          rw [hj] at hle
          exact not_lt_of_ge hle hlt
        have heq := ih j.1 hjlt j.2
        have hfj : f j = f ⟨m, hm⟩ := heq.trans hj
        have hjeq : j.1 = m := congrArg Fin.val (hf.injective hfj)
        omega
  funext i
  exact haux i.1 i.2

/-- Equality criterion for `NonDegSimp B` via an `eqToHom` witness. -/
lemma nonDegSimp_eq {B : SimpSet} {u v : NonDegSimp B} (hn : u.1.1 = v.1.1)
    (hx : B.map (eqToHom (congrArg SimplexCategory.mk hn)) v.1.2 = u.1.2) : u = v := by
  rcases u with ⟨⟨nu, xu⟩, hnu⟩
  rcases v with ⟨⟨nv, xv⟩, hnv⟩
  dsimp only at hn hx
  subst hn
  simp only [eqToHom_refl, B.map_id] at hx
  subst hx
  rfl

/-- Canonical face inclusion `[|S| - 1] ↪ [d]` enumerating a nonempty subset `S ⊆ Fin (d + 1)`. -/
def subFaceHom {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    SimplexCategory.mk (S.card - 1) ⟶ SimplexCategory.mk d :=
  SimplexCategory.mkHom
    ⟨fun i => (S.orderIsoOfFin (Nat.sub_add_cancel hS.card_pos).symm i).1,
     fun _ _ hij => (S.orderIsoOfFin (Nat.sub_add_cancel hS.card_pos).symm).monotone hij⟩

lemma subFaceHom_strictMono {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    StrictMono (subFaceHom S hS).toOrderHom := by
  intro i j hij
  exact (S.orderIsoOfFin (Nat.sub_add_cancel hS.card_pos).symm).strictMono hij

lemma subFaceHom_inj {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    Function.Injective (subFaceHom S hS).toOrderHom :=
  (subFaceHom_strictMono S hS).injective

lemma subFaceHom_image {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    Finset.univ.image (subFaceHom S hS).toOrderHom = S := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  let e := S.orderIsoOfFin (Nat.sub_add_cancel hS.card_pos).symm
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro ha
    refine ⟨e.symm ⟨a, ha⟩, ?_⟩
    show (e (e.symm ⟨a, ha⟩)).1 = a
    simp

lemma subFaceHom_mem {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty)
    (i : Fin (S.card - 1 + 1)) : (subFaceHom S hS).toOrderHom i ∈ S :=
  (S.orderIsoOfFin (Nat.sub_add_cancel hS.card_pos).symm i).2

/-- The last vertex of `subFaceHom S hS` is `S.max' hS`. -/
lemma subFaceHom_last {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    (subFaceHom S hS).toOrderHom (Fin.last (S.card - 1)) = S.max' hS := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_max' S _ (subFaceHom_mem S hS (Fin.last (S.card - 1)))
  · apply Finset.max'_le
    intro a ha
    rw [← subFaceHom_image S hS] at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (subFaceHom S hS).toOrderHom.monotone (Fin.le_last i)

/-- The non-degenerate face of `y` spanned by vertex subset `S`. -/
def subFace {B : SimpSet} (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B)
    (S : Finset (Fin (y.1.1 + 1))) (hS : S.Nonempty) : NonDegSimp B :=
  ⟨⟨S.card - 1, B.map (subFaceHom S hS) y.1.2⟩,
   face_nondeg hBns (subFaceHom S hS) (subFaceHom_inj S hS) y.1.2 y.2⟩

lemma subFace_faceLE {B : SimpSet} (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B)
    {S₁ S₂ : Finset (Fin (y.1.1 + 1))} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hsub : S₁ ⊆ S₂) : FaceLE B (subFace hBns y S₁ h₁) (subFace hBns y S₂ h₂) := by
  let e₁ := S₁.orderIsoOfFin (Nat.sub_add_cancel h₁.card_pos).symm
  let e₂ := S₂.orderIsoOfFin (Nat.sub_add_cancel h₂.card_pos).symm
  let ι : SimplexCategory.mk (S₁.card - 1) ⟶ SimplexCategory.mk (S₂.card - 1) :=
    SimplexCategory.mkHom
      ⟨fun i => e₂.symm ⟨(e₁ i).1, hsub (e₁ i).2⟩,
       fun i j hij => by
         exact e₂.symm.monotone (show (e₁ i).1 ≤ (e₁ j).1 from e₁.monotone hij)⟩
  refine ⟨ι, ?_, ?_⟩
  · intro i j hij
    have hval : (e₁ i).1 = (e₁ j).1 := by
      have h1 : (e₂ (e₂.symm ⟨(e₁ i).1, hsub (e₁ i).2⟩)).1 =
          (e₂ (e₂.symm ⟨(e₁ j).1, hsub (e₁ j).2⟩)).1 :=
        congrArg (fun k => (e₂ k).1) hij
      simpa using h1
    exact Fin.ext (congrArg Fin.val (e₁.injective (Subtype.ext hval)))
  · dsimp only [subFace]
    rw [← B.map_comp]
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    show (e₂ (e₂.symm ⟨(e₁ i).1, hsub (e₁ i).2⟩)).1.1 = (e₁ i).1.1
    simp

private lemma eqToHom_strictMono {a b : ℕ} (h : a = b) :
    StrictMono (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom := by
  subst h; intro x y hxy; exact hxy

private lemma eqToHom_comp_symm {a b : ℕ} (h : a = b) (i : Fin (b + 1)) :
    (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom
      ((eqToHom (congrArg SimplexCategory.mk h.symm)).toOrderHom i) = i := by
  subst h; rfl

lemma subFace_face_comp {B : SimpSet} (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B)
    {r : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk y.1.1)
    (hι : Function.Injective ι.toOrderHom)
    (S : Finset (Fin (r + 1))) (hS : S.Nonempty) :
    subFace hBns y (S.image ι.toOrderHom) (hS.image _) =
      subFace hBns ⟨⟨r, B.map ι y.1.2⟩, face_nondeg hBns ι hι y.1.2 y.2⟩ S hS := by
  have hcard : (S.image ι.toOrderHom).card - 1 = S.card - 1 := by
    rw [Finset.card_image_of_injective S hι]
  apply nonDegSimp_eq hcard
  dsimp only [subFace]
  rw [← B.map_comp, ← B.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  have hstrict_ι : StrictMono ι.toOrderHom := ι.toOrderHom.monotone.strictMono_of_injective hι
  have hstrict_L : StrictMono
      ((eqToHom (congrArg SimplexCategory.mk hcard) ≫ subFaceHom S hS) ≫ ι).toOrderHom := by
    intro a b hab
    exact hstrict_ι (subFaceHom_strictMono S hS (eqToHom_strictMono hcard hab))
  have hstrict_R : StrictMono (subFaceHom (S.image ι.toOrderHom) (hS.image _)).toOrderHom :=
    subFaceHom_strictMono _ _
  have him : Finset.univ.image
        ((eqToHom (congrArg SimplexCategory.mk hcard) ≫ subFaceHom S hS) ≫ ι).toOrderHom =
      Finset.univ.image (subFaceHom (S.image ι.toOrderHom) (hS.image _)).toOrderHom := by
    rw [subFaceHom_image]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      let i' := (eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i
      exact ⟨(subFaceHom S hS).toOrderHom i', subFaceHom_mem S hS i', rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [← subFaceHom_image S hS] at hb
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hb
      let i := (eqToHom (congrArg SimplexCategory.mk hcard.symm)).toOrderHom i'
      refine ⟨i, ?_⟩
      show ι.toOrderHom ((subFaceHom S hS).toOrderHom
        ((eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i)) = _
      rw [eqToHom_comp_symm hcard i']
  have hfun := strictMono_eq_of_image_eq hstrict_L hstrict_R him
  ext i
  exact congrArg Fin.val (congrFun hfun i)

/-- Build a `k`-simplex of `complexSimpSet (sdComplex B hBfin)` from a monotone family of nonempty
vertex subsets of a non-degenerate simplex `y`. -/
noncomputable def chainSimplex {B : SimpSet} (hBfin : IsFiniteSimpSet B)
    (hBns : IsNonSingularSimpSet B) (y : NonDegSimp B) {k : ℕ}
    (S : Fin (k + 1) → Finset (Fin (y.1.1 + 1)))
    (hS_ne : ∀ i, (S i).Nonempty)
    (hS_mono : ∀ ⦃i j⦄, i ≤ j → S i ⊆ S j) :
    (complexSimpSet (sdComplex B hBfin)).obj k :=
  ⟨⟨fun i => subFace hBns y (S i) (hS_ne i),
    fun _ _ hij => dimLex_le_of_faceLE B hBfin (subFace_faceLE hBns y _ _ (hS_mono hij))⟩,
   fun u hu v hv => by
     letI : DecidableEq (NonDegSimp B) := (sdComplex B hBfin).linOrderV.decidableEq
     obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
     obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
     rcases le_total i j with h | h
     · exact Or.inl (subFace_faceLE hBns y _ _ (hS_mono h))
     · exact Or.inr (subFace_faceLE hBns y _ _ (hS_mono h))⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.SubFace
