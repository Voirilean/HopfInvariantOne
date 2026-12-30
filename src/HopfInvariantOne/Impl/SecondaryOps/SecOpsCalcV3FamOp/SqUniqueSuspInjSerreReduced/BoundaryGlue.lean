import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.SimplexBall
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.PrismHornGeom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.CycleExtract

/-!
# Face-Closed Families and Boundary/Horn Gluing Maps

Provides:
1. `FaceClosedFamily` and `mkFaceClosedFamily` for finite face-closed simplex sets.
2. `faceUnmap`, `faceMap_faceUnmap`, `faceMap_comp_faceMap` for `StdSimplex`.
3. `finiteClosedCover_continuous`: pasting lemma for finite closed covers.
4. `glueBoundary`, `gluePrismBoundary`, and `glueHorn` for constructing continuous
   maps on `Sphere p`, `Sphere (p + 1)`, and `ClosedBall (p + 1) × unitInterval`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open CategoryTheory

/-! ### Face-closed simplex families -/

/-- A family of finite sets of singular simplices closed under all face maps. -/
structure FaceClosedFamily (B : Type) [TopologicalSpace B] where
  simplices : (j : ℕ) → Finset (SingSimplex B j)
  face_closed : ∀ (j : ℕ) (s : SingSimplex B (j + 1)),
    s ∈ simplices (j + 1) → ∀ i : Fin (j + 2), s.comp (faceMap i) ∈ simplices j

/-- All `d`-dimensional faces of a finite set of `(d + 1)`-simplices. -/
noncomputable def allFaces {B : Type} [TopologicalSpace B] {d : ℕ}
    (S : Finset (SingSimplex B (d + 1))) : Finset (SingSimplex B d) := by
  classical
  exact S.biUnion (fun s => Finset.univ.image (fun i : Fin (d + 2) => s.comp (faceMap i)))

private noncomputable def mkFaceClosedSimplices {B : Type} [TopologicalSpace B] :
    ∀ {d : ℕ}, Finset (SingSimplex B d) → (j : ℕ) → Finset (SingSimplex B j)
  | 0, S, 0 => S
  | 0, _, _ + 1 => ∅
  | d + 1, S, j =>
      if h : j = d + 1 then h ▸ S
      else mkFaceClosedSimplices (allFaces S) j

private lemma mkFaceClosedSimplices_self {B : Type} [TopologicalSpace B] :
    ∀ {d : ℕ} (S : Finset (SingSimplex B d)), mkFaceClosedSimplices S d = S
  | 0, _ => rfl
  | _ + 1, _ => by simp [mkFaceClosedSimplices]

private lemma mkFaceClosedSimplices_gt {B : Type} [TopologicalSpace B] :
    ∀ {d : ℕ} (S : Finset (SingSimplex B d)) {j : ℕ}, d < j → mkFaceClosedSimplices S j = ∅
  | 0, _, j, hj => by
      cases j with
      | zero => omega
      | succ _ => rfl
  | d + 1, S, j, hj => by
      have hne : j ≠ d + 1 := by omega
      simp only [mkFaceClosedSimplices, dif_neg hne]
      exact mkFaceClosedSimplices_gt (allFaces S) (by omega)

/-- Build a face-closed family whose `d`-dimensional simplices are `S`. -/
noncomputable def mkFaceClosedFamily {B : Type} [TopologicalSpace B] {d : ℕ}
    (S : Finset (SingSimplex B d)) : FaceClosedFamily B where
  simplices := mkFaceClosedSimplices S
  face_closed := by
    induction d with
    | zero =>
      intro j s hs
      simp [mkFaceClosedSimplices] at hs
    | succ d ih =>
      intro j s hs i
      by_cases hjd : j = d
      · subst hjd
        simp only [mkFaceClosedSimplices, dite_true] at hs
        have hne : j ≠ j + 1 := by omega
        simp only [mkFaceClosedSimplices, dif_neg hne, mkFaceClosedSimplices_self]
        unfold allFaces
        classical
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      · have hne1 : j + 1 ≠ d + 1 := by omega
        simp only [mkFaceClosedSimplices, dif_neg hne1] at hs
        have hlt : j + 1 ≤ d := by
          by_contra hgt
          push_neg at hgt
          rw [mkFaceClosedSimplices_gt (allFaces S) hgt] at hs
          exact Finset.not_mem_empty _ hs
        have hne2 : j ≠ d + 1 := by omega
        simp only [mkFaceClosedSimplices, dif_neg hne2]
        exact ih (allFaces S) j s hs i

lemma mkFaceClosedFamily_top {B : Type} [TopologicalSpace B] {d : ℕ}
    (S : Finset (SingSimplex B d)) :
    (mkFaceClosedFamily S).simplices d = S :=
  mkFaceClosedSimplices_self S

/-! ### Coordinate helpers for `faceMap` and `faceUnmap` -/

lemma faceMap_coord {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (j : Fin (n + 2)) :
    (faceMap i t).1 j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), t.1 a := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
  simp only [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h2 h1 h3
  · rfl
  · exact absurd h2 h1
  · exact absurd h3 h2
  · rfl

lemma faceMap_coord_self {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) :
    ((faceMap i t).1 i : ℝ) = 0 := by
  rw [faceMap_coord]
  have hfilt : Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = i) = ∅ := by
    ext a; simp [Fin.succAbove_ne]
  rw [hfilt, Finset.sum_empty]
  rfl

lemma faceMap_coord_succAbove {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (a : Fin (n + 1)) :
    (faceMap i t).1 (i.succAbove a) = t.1 a := by
  rw [faceMap_coord]
  have hfilt : Finset.univ.filter (fun b : Fin (n + 1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b; simp [Fin.succAbove_right_injective.eq_iff]
  rw [hfilt, Finset.sum_singleton]

/-- Continuous inverse of `faceMap i` on the closed face `{ t | (t.1 i : ℝ) = 0 }`. -/
def faceUnmap {p : ℕ} (i : Fin (p + 2)) :
    C({ t : StdSimplex (p + 1) // (t.1 i : ℝ) = 0 }, StdSimplex p) where
  toFun t := ⟨fun a => t.1.1 (i.succAbove a), by
    have hsum : (∑ j : Fin (p + 2), t.1.1 j) = 1 := t.1.2
    rw [Fin.sum_univ_succAbove _ i] at hsum
    have h0 : t.1.1 i = 0 := NNReal.coe_eq_zero.mp t.2
    rw [h0, zero_add] at hsum
    exact hsum⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun a => ?_
    exact (continuous_apply (i.succAbove a)).comp
      (continuous_subtype_val.comp continuous_subtype_val)

lemma faceMap_faceUnmap {p : ℕ} (i : Fin (p + 2))
    (t : { t : StdSimplex (p + 1) // (t.1 i : ℝ) = 0 }) :
    faceMap i (faceUnmap i t) = t.1 := by
  apply Subtype.ext; funext j
  by_cases hji : j = i
  · subst hji
    have h1 : ((faceMap j (faceUnmap j t)).1 j : ℝ) = 0 := faceMap_coord_self j _
    exact (NNReal.coe_eq_zero.mp h1).trans (NNReal.coe_eq_zero.mp t.2).symm
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hji
    exact faceMap_coord_succAbove i (faceUnmap i t) a

lemma faceUnmap_faceMap {p : ℕ} (i : Fin (p + 2)) (u : StdSimplex p) :
    faceUnmap i ⟨faceMap i u, faceMap_coord_self i u⟩ = u := by
  apply Subtype.ext; funext a
  exact faceMap_coord_succAbove i u a

lemma faceMap_comp_faceMap {r : ℕ} {i j : Fin (r + 3)} (hij : i < j) :
    (faceMap i).comp (faceMap (j.pred (by intro h; rw [h] at hij; exact Nat.not_lt_zero _ hij))) =
      (faceMap j).comp
        (faceMap (i.castPred (by intro h; rw [h] at hij; exact not_lt.mpr (Fin.le_last j) hij))) := by
  set j' : Fin (r + 2) := j.pred (by intro h; rw [h] at hij; exact Nat.not_lt_zero _ hij)
  set i' : Fin (r + 2) := i.castPred (by intro h; rw [h] at hij; exact not_lt.mpr (Fin.le_last j) hij)
  have hcomp : SimplexCategory.δ j' ≫ SimplexCategory.δ i =
      SimplexCategory.δ i' ≫ SimplexCategory.δ j := by
    ext a
    change (i.succAbove (j'.succAbove a)).1 = (j.succAbove (i'.succAbove a)).1
    have hij' : i.1 < j.1 := hij
    have hj'v : j'.1 = j.1 - 1 := Fin.coe_pred _ _
    have hi'v : i'.1 = i.1 := Fin.coe_castPred _ _
    simp only [Fin.succAbove, Fin.lt_iff_val_lt_val]
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
  have hmap := congrArg SimplexCategory.toTop.map hcomp
  simpa only [CategoryTheory.Functor.map_comp] using hmap

/-! ### Finite closed cover pasting lemma -/

/-- Pasting lemma for a finite closed cover, returning the glued continuous map and its
agreement with each piece. -/
noncomputable def glueFiniteClosedCover {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] (C : ι → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hcover : ∀ x : X, ∃ i, x ∈ C i) (piece : ∀ i, C(C i, Y))
    (hagree : ∀ i j (x : X) (hi : x ∈ C i) (hj : x ∈ C j), piece i ⟨x, hi⟩ = piece j ⟨x, hj⟩) :
    { f : C(X, Y) // ∀ i (x : X) (hi : x ∈ C i), f x = piece i ⟨x, hi⟩ } := by
  classical
  let f : X → Y := fun x => piece (Classical.choose (hcover x)) ⟨x, Classical.choose_spec (hcover x)⟩
  have hval : ∀ i (x : X) (hi : x ∈ C i), f x = piece i ⟨x, hi⟩ := fun i x hi =>
    hagree (Classical.choose (hcover x)) i x (Classical.choose_spec (hcover x)) hi
  have hf_cont : Continuous f := by
    rw [continuous_iff_isClosed]
    intro K hK
    have heq : f ⁻¹' K = ⋃ i : ι, (Subtype.val : C i → X) '' (piece i ⁻¹' K) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := hcover x
        refine ⟨i, x, hi, ?_, rfl⟩
        rwa [← hval i x hi]
      · rintro ⟨i, y, hy, hgy, rfl⟩
        rwa [hval i y hy]
    rw [heq]
    refine isClosed_iUnion_of_finite fun i => ?_
    exact (hclosed i).isClosedMap_subtype_val _ (hK.preimage (piece i).continuous)
  exact ⟨⟨f, hf_cont⟩, hval⟩

/-! ### Boundary gluing on `Sphere p` -/

/-- Image of a face point `faceMap i u ∈ ∂Δ^{p+1}` in `Sphere p`. -/
noncomputable def sphereOfFace {p : ℕ} (i : Fin (p + 2)) (u : StdSimplex p) : Sphere p :=
  ⟨(simplexBallHomeo p (faceMap i u)).1, by
    rw [Metric.mem_sphere, dist_zero_right, simplexBallHomeo_boundary_iff]
    exact ⟨i, faceMap_coord_self i u⟩⟩

/-- Glue face maps `g : Fin (p + 2) → C(StdSimplex p, Y)` agreeing on codimension-2 overlaps
into a continuous map `Sphere p → Y`. -/
noncomputable def glueBoundary {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (g : Fin (p + 2) → C(StdSimplex p, Y))
    (hcompat : ∀ (i j : Fin (p + 2)) (t : StdSimplex (p + 1))
      (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
      g i (faceUnmap i ⟨t, hi⟩) = g j (faceUnmap j ⟨t, hj⟩)) :
    { F : C(Sphere p, Y) // ∀ (i : Fin (p + 2)) (u : StdSimplex p), F (sphereOfFace i u) = g i u } := by
  let inv : C(Sphere p, StdSimplex (p + 1)) :=
    ((simplexBallHomeo p).symm : C(ClosedBall (p + 1), StdSimplex (p + 1))).comp (sphereToClosedBall p)
  have hex : ∀ x : Sphere p, ∃ i : Fin (p + 2), ((inv x).1 i : ℝ) = 0 := by
    intro x
    have hnorm : ‖(simplexBallHomeo p (inv x)).1‖ = 1 := by
      have : simplexBallHomeo p (inv x) = sphereToClosedBall p x :=
        (simplexBallHomeo p).apply_symm_apply _
      rw [this]
      have hx := Metric.mem_sphere.mp x.2
      rwa [dist_zero_right] at hx
    exact (simplexBallHomeo_boundary_iff (inv x)).mp hnorm
  let res := glueFiniteClosedCover
    (fun i : Fin (p + 2) => { x : Sphere p | ((inv x).1 i : ℝ) = 0 })
    (fun i => isClosed_eq
      (NNReal.continuous_coe.comp ((continuous_apply i).comp (continuous_subtype_val.comp inv.continuous)))
      continuous_const)
    hex
    (fun i => (g i).comp ((faceUnmap i).comp
      ⟨fun x => ⟨inv x.1, x.2⟩, (inv.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (fun i j x hi hj => hcompat i j (inv x) hi hj)
  refine ⟨res.1, fun i u => ?_⟩
  have hinv : inv (sphereOfFace i u) = faceMap i u := (simplexBallHomeo p).symm_apply_apply _
  have hi : ((inv (sphereOfFace i u)).1 i : ℝ) = 0 := by rw [hinv]; exact faceMap_coord_self i u
  rw [res.2 i (sphereOfFace i u) hi]
  change g i (faceUnmap i ⟨inv (sphereOfFace i u), hi⟩) = g i u
  have hsub : (⟨inv (sphereOfFace i u), hi⟩ : { t : StdSimplex (p + 1) // (t.1 i : ℝ) = 0 }) =
      ⟨faceMap i u, faceMap_coord_self i u⟩ := Subtype.ext hinv
  rw [hsub, faceUnmap_faceMap]

/-- Check `hcompat` from simplicial face compatibility on codimension-2 faces. -/
lemma face_overlap_of_compat {p : ℕ} {Y : Type*}
    (g : Fin (p + 2) → StdSimplex p → Y)
    (hface : ∀ {r : ℕ} (hp : p = r + 1) (i j : Fin (r + 3)) (hij : i < j) (u : StdSimplex r),
      g (hp ▸ i) (hp ▸ faceMap (j.pred (by intro h; rw [h] at hij; exact Nat.not_lt_zero _ hij)) u) =
      g (hp ▸ j) (hp ▸ faceMap (i.castPred (by intro h; rw [h] at hij; exact not_lt.mpr (Fin.le_last j) hij)) u))
    (i j : Fin (p + 2)) (t : StdSimplex (p + 1))
    (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0) :
    g i (faceUnmap i ⟨t, hi⟩) = g j (faceUnmap j ⟨t, hj⟩) := by
  have hlt_case : ∀ {a b : Fin (p + 2)} (hab : a < b)
      (ha : (t.1 a : ℝ) = 0) (hb : (t.1 b : ℝ) = 0),
      g a (faceUnmap a ⟨t, ha⟩) = g b (faceUnmap b ⟨t, hb⟩) := by
    intro a b hab ha hb
    cases p with
    | zero =>
      exfalso
      have ha0 : a = 0 := Fin.ext (by have := a.2; have := b.2; have : a.1 < b.1 := hab; simp only [Fin.val_zero]; omega)
      have hb1 : b = 1 := Fin.ext (by have := a.2; have := b.2; have : a.1 < b.1 := hab; simp only [Fin.val_one]; omega)
      subst ha0 hb1
      have hsum : (∑ k : Fin 2, (t.1 k : ℝ)) = 1 := by exact_mod_cast t.2
      rw [Fin.sum_univ_two, ha, hb] at hsum
      norm_num at hsum
    | succ r =>
      set b' : Fin (r + 2) := b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab)
      set a' : Fin (r + 2) := a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab)
      have hab' : a.succAbove b' = b := by
        apply Fin.ext
        have habv : a.1 < b.1 := hab
        have hb'v : b'.1 = b.1 - 1 := Fin.coe_pred _ _
        simp only [Fin.succAbove, Fin.lt_iff_val_lt_val]
        split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
      have hba' : b.succAbove a' = a := by
        apply Fin.ext
        have habv : a.1 < b.1 := hab
        have ha'v : a'.1 = a.1 := Fin.coe_castPred _ _
        simp only [Fin.succAbove, Fin.lt_iff_val_lt_val]
        split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
      have hta : ((faceUnmap a ⟨t, ha⟩).1 b' : ℝ) = 0 := by
        change (t.1 (a.succAbove b') : ℝ) = 0; rw [hab']; exact hb
      let u : StdSimplex r := faceUnmap b' ⟨faceUnmap a ⟨t, ha⟩, hta⟩
      have hu1 : faceMap b' u = faceUnmap a ⟨t, ha⟩ := faceMap_faceUnmap b' _
      have hu2 : faceMap a' u = faceUnmap b ⟨t, hb⟩ := by
        have hcomp := congrFun (congrArg DFunLike.coe (faceMap_comp_faceMap hab)) u
        simp only [ContinuousMap.comp_apply] at hcomp
        rw [hu1, faceMap_faceUnmap] at hcomp
        have heq : faceMap b (faceMap a' u) = faceMap b (faceUnmap b ⟨t, hb⟩) :=
          hcomp.symm.trans (faceMap_faceUnmap b ⟨t, hb⟩).symm
        apply Subtype.ext; funext c
        have hc := congrFun (congrArg Subtype.val heq) (b.succAbove c)
        simpa [faceMap_coord_succAbove] using hc
      rw [← hu1, ← hu2]
      exact hface rfl a b hab u
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt_case hij hi hj
  · rfl
  · exact (hlt_case hji hj hi).symm

/-! ### Prism boundary gluing (`∂(Δ^{p+1} × I) ≃ₜ S^{p+1}`) and Horn gluing -/

/-- Homeomorphism `Δ^{p+1} × I ≃ₜ D^{p+2}`. -/
noncomputable def simplexPrismHomeo (p : ℕ) :
    StdSimplex (p + 1) × unitInterval ≃ₜ ClosedBall (p + 2) :=
  ((simplexBallHomeo p).prodCongr (Homeomorph.refl unitInterval)).trans
    (ballProdIntervalHomeo (p + 1))

lemma simplexPrismHomeo_boundary_iff {p : ℕ} (ts : StdSimplex (p + 1) × unitInterval) :
    ‖(simplexPrismHomeo p ts).1‖ = 1 ↔
      (∃ i : Fin (p + 2), (ts.1.1 i : ℝ) = 0) ∨ ts.2 = 0 ∨ ts.2 = 1 := by
  change ‖(ballProdIntervalHomeo (p + 1) (simplexBallHomeo p ts.1, ts.2)).1‖ = 1 ↔ _
  rw [ballProdIntervalHomeo_boundary_iff, simplexBallHomeo_boundary_iff]

/-- Glue `(s0 on s = 0, const b₁ on s = 1, H_face on t_i = 0)` into `C(Sphere (p + 1), B)`. -/
noncomputable def gluePrismBoundary {p : ℕ} {B : Type} [TopologicalSpace B] (b₁ : B)
    (s0 : SingSimplex B (p + 1))
    (H_face : Fin (p + 2) → C(unitInterval × StdSimplex p, B))
    (h0 : ∀ i u, H_face i (0, u) = s0 (faceMap i u))
    (h1 : ∀ i u, H_face i (1, u) = b₁)
    (hcompat : ∀ (i j : Fin (p + 2)) (s : unitInterval) (t : StdSimplex (p + 1))
      (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
      H_face i (s, faceUnmap i ⟨t, hi⟩) = H_face j (s, faceUnmap j ⟨t, hj⟩)) :
    { G : C(Sphere (p + 1), B) //
      (∀ t : StdSimplex (p + 1),
        G ⟨(simplexPrismHomeo p (t, 0)).1, by
          rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]; exact Or.inr (Or.inl rfl)⟩ = s0 t) ∧
      (∀ t : StdSimplex (p + 1),
        G ⟨(simplexPrismHomeo p (t, 1)).1, by
          rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]; exact Or.inr (Or.inr rfl)⟩ = b₁) ∧
      (∀ (i : Fin (p + 2)) (s : unitInterval) (u : StdSimplex p),
        G ⟨(simplexPrismHomeo p (faceMap i u, s)).1, by
          rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
          exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩ = H_face i (s, u)) } := by
  let inv : C(Sphere (p + 1), StdSimplex (p + 1) × unitInterval) :=
    ((simplexPrismHomeo p).symm : C(ClosedBall (p + 2), StdSimplex (p + 1) × unitInterval)).comp
      (sphereToClosedBall (p + 1))
  let C : Option (Option (Fin (p + 2))) → Set (Sphere (p + 1))
    | none => { x | (inv x).2 = 0 }
    | some none => { x | (inv x).2 = 1 }
    | some (some i) => { x | ((inv x).1.1 i : ℝ) = 0 }
  have hcover : ∀ x : Sphere (p + 1), ∃ idx, x ∈ C idx := by
    intro x
    have hnorm : ‖(simplexPrismHomeo p (inv x)).1‖ = 1 := by
      have : simplexPrismHomeo p (inv x) = sphereToClosedBall (p + 1) x :=
        (simplexPrismHomeo p).apply_symm_apply _
      rw [this]
      have hx := Metric.mem_sphere.mp x.2
      rwa [dist_zero_right] at hx
    rcases (simplexPrismHomeo_boundary_iff (inv x)).mp hnorm with ⟨i, hi⟩ | h0' | h1'
    · exact ⟨some (some i), hi⟩
    · exact ⟨none, h0'⟩
    · exact ⟨some none, h1'⟩
  let piece : ∀ idx, C(C idx, B)
    | none => s0.comp (ContinuousMap.fst.comp (inv.comp ⟨Subtype.val, continuous_subtype_val⟩))
    | some none => ContinuousMap.const _ b₁
    | some (some i) =>
        (H_face i).comp (ContinuousMap.prodMk
          (ContinuousMap.snd.comp (inv.comp ⟨Subtype.val, continuous_subtype_val⟩))
          ((faceUnmap i).comp ⟨fun x => ⟨(inv x.1).1, x.2⟩,
            (continuous_fst.comp (inv.continuous.comp continuous_subtype_val)).subtype_mk _⟩))
  have hclosed : ∀ idx, IsClosed (C idx) := by
    rintro (_ | _ | i)
    · exact isClosed_eq (continuous_snd.comp inv.continuous) continuous_const
    · exact isClosed_eq (continuous_snd.comp inv.continuous) continuous_const
    · exact isClosed_eq
        (NNReal.continuous_coe.comp ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_fst.comp inv.continuous))))
        continuous_const
  have hpiece_eq : ∀ idx₁ idx₂ (x : Sphere (p + 1)) (h₁ : x ∈ C idx₁) (h₂ : x ∈ C idx₂),
      piece idx₁ ⟨x, h₁⟩ = piece idx₂ ⟨x, h₂⟩ := by
    rintro (_ | _ | i) (_ | _ | j) x h₁ h₂
    · rfl
    · exfalso; exact zero_ne_one (h₁.symm.trans h₂)
    · change s0 (inv x).1 = H_face j ((inv x).2, faceUnmap j ⟨(inv x).1, h₂⟩)
      rw [h₁, h0, faceMap_faceUnmap]
    · exfalso; exact zero_ne_one (h₂.symm.trans h₁)
    · rfl
    · change b₁ = H_face j ((inv x).2, faceUnmap j ⟨(inv x).1, h₂⟩)
      rw [h₁, h1]
    · change H_face i ((inv x).2, faceUnmap i ⟨(inv x).1, h₁⟩) = s0 (inv x).1
      rw [h₂, h0, faceMap_faceUnmap]
    · change H_face i ((inv x).2, faceUnmap i ⟨(inv x).1, h₁⟩) = b₁
      rw [h₂, h1]
    · exact hcompat i j (inv x).2 (inv x).1 h₁ h₂
  let res := glueFiniteClosedCover C hclosed hcover piece hpiece_eq
  refine ⟨res.1, ?_, ?_, ?_⟩
  · intro t
    set x : Sphere (p + 1) := ⟨(simplexPrismHomeo p (t, 0)).1, by
      rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]; exact Or.inr (Or.inl rfl)⟩
    have hinv : inv x = (t, 0) := (simplexPrismHomeo p).symm_apply_apply (t, 0)
    rw [res.2 none x (by change (inv x).2 = 0; rw [hinv])]
    change s0 (inv x).1 = s0 t; rw [hinv]
  · intro t
    set x : Sphere (p + 1) := ⟨(simplexPrismHomeo p (t, 1)).1, by
      rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]; exact Or.inr (Or.inr rfl)⟩
    have hinv : inv x = (t, 1) := (simplexPrismHomeo p).symm_apply_apply (t, 1)
    rw [res.2 (some none) x (by change (inv x).2 = 1; rw [hinv])]
    rfl
  · intro i s u
    set x : Sphere (p + 1) := ⟨(simplexPrismHomeo p (faceMap i u, s)).1, by
      rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
      exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩
    have hinv : inv x = (faceMap i u, s) := (simplexPrismHomeo p).symm_apply_apply (faceMap i u, s)
    have hi : ((inv x).1.1 i : ℝ) = 0 := by rw [hinv]; exact faceMap_coord_self i u
    rw [res.2 (some (some i)) x hi]
    change H_face i ((inv x).2, faceUnmap i ⟨(inv x).1, hi⟩) = H_face i (s, u)
    have h1' : (inv x).2 = s := by rw [hinv]
    have hsub : (⟨(inv x).1, hi⟩ : { t : StdSimplex (p + 1) // (t.1 i : ℝ) = 0 }) =
        ⟨faceMap i u, faceMap_coord_self i u⟩ := Subtype.ext (congrArg Prod.fst hinv)
    rw [h1', hsub, faceUnmap_faceMap]

/-- Glue `(s0 on s = 0, H_face on t_i = 0)` onto the horn and extend via `hornRetract p`
to a continuous map `ClosedBall (p + 1) × unitInterval → B`. -/
noncomputable def glueHorn {p : ℕ} {B : Type} [TopologicalSpace B]
    (s0 : SingSimplex B (p + 1))
    (H_face : Fin (p + 2) → C(unitInterval × StdSimplex p, B))
    (h0 : ∀ i u, H_face i (0, u) = s0 (faceMap i u))
    (hcompat : ∀ (i j : Fin (p + 2)) (s : unitInterval) (t : StdSimplex (p + 1))
      (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
      H_face i (s, faceUnmap i ⟨t, hi⟩) = H_face j (s, faceUnmap j ⟨t, hj⟩)) :
    { K : C(ClosedBall (p + 1) × unitInterval, B) //
      (∀ t : StdSimplex (p + 1), K (simplexBallHomeo p t, 0) = s0 t) ∧
      (∀ (i : Fin (p + 2)) (s : unitInterval) (u : StdSimplex p),
        K (simplexBallHomeo p (faceMap i u), s) = H_face i (s, u)) } := by
  let Horn := { q : ClosedBall (p + 1) × unitInterval // ‖q.1.1‖ = 1 ∨ q.2 = 0 }
  let inv : C(Horn, StdSimplex (p + 1)) :=
    ((simplexBallHomeo p).symm : C(ClosedBall (p + 1), StdSimplex (p + 1))).comp
      (ContinuousMap.fst.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let C : Option (Fin (p + 2)) → Set Horn
    | none => { q | q.1.2 = 0 }
    | some i => { q | ((inv q).1 i : ℝ) = 0 }
  have hcover : ∀ q : Horn, ∃ idx, q ∈ C idx := by
    intro q
    rcases q.2 with hnorm | h0'
    · have : ‖(simplexBallHomeo p (inv q)).1‖ = 1 := by
        have heq : simplexBallHomeo p (inv q) = q.1.1 := (simplexBallHomeo p).apply_symm_apply _
        rw [heq]; exact hnorm
      obtain ⟨i, hi⟩ := (simplexBallHomeo_boundary_iff (inv q)).mp this
      exact ⟨some i, hi⟩
    · exact ⟨none, h0'⟩
  let piece : ∀ idx, C(C idx, B)
    | none => s0.comp (inv.comp ⟨Subtype.val, continuous_subtype_val⟩)
    | some i =>
        (H_face i).comp (ContinuousMap.prodMk
          ⟨fun q : C (some i) => q.1.1.2,
            continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
          ((faceUnmap i).comp ⟨fun q => ⟨inv q.1, q.2⟩,
            (inv.continuous.comp continuous_subtype_val).subtype_mk _⟩))
  have hclosed : ∀ idx, IsClosed (C idx) := by
    rintro (_ | i)
    · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    · exact isClosed_eq
        (NNReal.continuous_coe.comp ((continuous_apply i).comp (continuous_subtype_val.comp inv.continuous)))
        continuous_const
  have hpiece_eq : ∀ idx₁ idx₂ (q : Horn) (h₁ : q ∈ C idx₁) (h₂ : q ∈ C idx₂),
      piece idx₁ ⟨q, h₁⟩ = piece idx₂ ⟨q, h₂⟩ := by
    rintro (_ | i) (_ | j) q h₁ h₂
    · rfl
    · change s0 (inv q) = H_face j (q.1.2, faceUnmap j ⟨inv q, h₂⟩)
      rw [h₁, h0, faceMap_faceUnmap]
    · change H_face i (q.1.2, faceUnmap i ⟨inv q, h₁⟩) = s0 (inv q)
      rw [h₂, h0, faceMap_faceUnmap]
    · exact hcompat i j q.1.2 (inv q) h₁ h₂
  let res := glueFiniteClosedCover C hclosed hcover piece hpiece_eq
  let toHorn : C(ClosedBall (p + 1) × unitInterval, Horn) :=
    ⟨fun q => ⟨hornRetract p q, (hornRetract_mem_horn q).symm⟩,
      (hornRetract p).continuous.subtype_mk _⟩
  refine ⟨res.1.comp toHorn, ?_, ?_⟩
  · intro t
    have hret : hornRetract p (simplexBallHomeo p t, 0) = (simplexBallHomeo p t, 0) :=
      hornRetract_bottom _
    have hq0 : (toHorn (simplexBallHomeo p t, 0)).1.2 = 0 := by change (hornRetract p _).2 = 0; rw [hret]
    change res.1 (toHorn (simplexBallHomeo p t, 0)) = s0 t
    rw [res.2 none _ hq0]
    change s0 ((simplexBallHomeo p).symm (hornRetract p (simplexBallHomeo p t, 0)).1) = s0 t
    rw [hret, (simplexBallHomeo p).symm_apply_apply]
  · intro i s u
    have hret : hornRetract p (simplexBallHomeo p (faceMap i u), s) =
        (simplexBallHomeo p (faceMap i u), s) := hornRetract_side (sphereOfFace i u) s
    have hinv : inv (toHorn (simplexBallHomeo p (faceMap i u), s)) = faceMap i u := by
      change (simplexBallHomeo p).symm (hornRetract p _).1 = faceMap i u
      rw [hret, (simplexBallHomeo p).symm_apply_apply]
    have hi : ((inv (toHorn (simplexBallHomeo p (faceMap i u), s))).1 i : ℝ) = 0 := by
      rw [hinv]; exact faceMap_coord_self i u
    change res.1 (toHorn (simplexBallHomeo p (faceMap i u), s)) = H_face i (s, u)
    rw [res.2 (some i) _ hi]
    change H_face i ((hornRetract p _).2, faceUnmap i ⟨inv _, hi⟩) = H_face i (s, u)
    have h1' : (hornRetract p (simplexBallHomeo p (faceMap i u), s)).2 = s := by rw [hret]
    have hsub : (⟨inv (toHorn (simplexBallHomeo p (faceMap i u), s)), hi⟩ :
        { t : StdSimplex (p + 1) // (t.1 i : ℝ) = 0 }) =
        ⟨faceMap i u, faceMap_coord_self i u⟩ := Subtype.ext hinv
    rw [h1', hsub, faceUnmap_faceMap]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
