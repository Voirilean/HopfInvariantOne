import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue

/-!
# Inductive Killing of `≤ n`-Skeleton and Cell Attachment Above `n`

Given a finite face-closed family `F` of singular simplices in an `n`-connected space `B`
(`n ≥ 1`) with basepoint `b₁ : B`, constructs inductively for every `k : ℕ`:
- a finite reduced CW complex `X` with cells only in dimensions `≥ n + 1` (`IsFinReducedCW n X`),
- a pointed continuous map `f : (X, X.base) → (B, b₁)`,
- simplicial lifts `α j s : SingSimplex X.space j` and face-compatible homotopies
  `H j s : C(unitInterval × StdSimplex j, B)` from `s` to `f ∘ α j s`, stationary at `b₁`
  on simplices landing in `{b₁}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-- The one-point pointed space. -/
def ptSpace : PointedSpace where
  space := PUnit
  top := inferInstance
  base := PUnit.unit

/-- Inductive state after constructing lifts and homotopies on all simplices of `F`
of dimension `≤ k`. -/
structure SkeletonState (n : ℕ) {B : Type} [TopologicalSpace B] (b₁ : B)
    (F : FaceClosedFamily B) (k : ℕ) where
  X : PointedSpace
  hCW : IsFinReducedCW n X
  f : C(X.space, B)
  hf : f X.base = b₁
  isPt : k ≤ n → ∀ x : X.space, x = X.base
  α : ∀ j : ℕ, SingSimplex B j → SingSimplex X.space j
  H : ∀ j : ℕ, SingSimplex B j → C(unitInterval × StdSimplex j, B)
  α_compat : ∀ j : ℕ, j + 1 ≤ k → ∀ s ∈ F.simplices (j + 1), ∀ i : Fin (j + 2),
    (α (j + 1) s).comp (faceMap i) = α j (s.comp (faceMap i))
  α_rel : ∀ j : ℕ, j ≤ k → ∀ s : SingSimplex B j,
    Set.range s ⊆ {b₁} → α j s = ContinuousMap.const (StdSimplex j) X.base
  H0 : ∀ j : ℕ, j ≤ k → ∀ s ∈ F.simplices j, ∀ t, H j s (0, t) = s t
  H1 : ∀ j : ℕ, j ≤ k → ∀ s ∈ F.simplices j, ∀ t, H j s (1, t) = f (α j s t)
  H_compat : ∀ j : ℕ, j + 1 ≤ k → ∀ s ∈ F.simplices (j + 1),
    ∀ (i : Fin (j + 2)) (r : unitInterval) (t : StdSimplex j),
      H (j + 1) s (r, faceMap i t) = H j (s.comp (faceMap i)) (r, t)
  H_rel : ∀ j : ℕ, j ≤ k → ∀ s : SingSimplex B j,
    Set.range s ⊆ {b₁} → ∀ r t, H j s (r, t) = b₁

private lemma range_comp_faceMap_subset {B : Type} [TopologicalSpace B] {j : ℕ}
    {s : SingSimplex B (j + 1)} {A : Set B} (hs : Set.range s ⊆ A) (i : Fin (j + 2)) :
    Set.range (s.comp (faceMap i)) ⊆ A := by
  rintro _ ⟨t, rfl⟩
  exact hs ⟨faceMap i t, rfl⟩

/-- Base case `k = 0`: contract every `0`-simplex to `b₁` using path-connectedness of `B`. -/
noncomputable def skeleton_step_zero (n : ℕ) {B : Type} [TopologicalSpace B]
    (hB : IsNConnected n B) (b₁ : B) (F : FaceClosedFamily B) :
    SkeletonState n b₁ F 0 := by
  classical
  haveI : PathConnectedSpace B := hB.1
  let H0fun : SingSimplex B 0 → C(unitInterval × StdSimplex 0, B) := fun s =>
    if Set.range s ⊆ {b₁} then ContinuousMap.const _ b₁
    else (PathConnectedSpace.somePath (s stdSimplex0Pt) b₁).toContinuousMap.comp ContinuousMap.fst
  refine
    { X := ptSpace
      hCW := @IsFinReducedCW.pt n ptSpace (inferInstanceAs (Unique PUnit))
      f := ContinuousMap.const PUnit b₁
      hf := rfl
      isPt := fun _ x => by cases x; rfl
      α := fun j _ => ContinuousMap.const (StdSimplex j) PUnit.unit
      H := fun j s =>
        match j with
        | 0 => H0fun s
        | _ + 1 => ContinuousMap.const _ b₁
      α_compat := fun j hj => by omega
      α_rel := fun _ _ _ _ => rfl
      H0 := fun j hj s _ t => by
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        dsimp only [H0fun]
        split_ifs with hsub
        · exact (Set.mem_singleton_iff.mp (hsub ⟨t, rfl⟩)).symm
        · change (PathConnectedSpace.somePath (s stdSimplex0Pt) b₁) 0 = s t
          rw [Path.source, stdSimplex0_eq t]
      H1 := fun j hj s _ t => by
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        dsimp only [H0fun]
        split_ifs with hsub
        · rfl
        · change (PathConnectedSpace.somePath (s stdSimplex0Pt) b₁) 1 = b₁
          exact Path.target _
      H_compat := fun j hj => by omega
      H_rel := fun j hj s hsub r t => by
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        dsimp only [H0fun]
        rw [if_pos hsub]; rfl }

/-- Inductive step for `k = p + 1 ≤ n`: keep `X` a point and extend each `(p + 1)`-prism
using `n`-connectedness of `B` and `extendFromSphere`. -/
noncomputable def skeleton_step_le_n {n p : ℕ} (hp : p + 1 ≤ n)
    {B : Type} [TopologicalSpace B] (hB : IsNConnected n B) (b₁ : B)
    (F : FaceClosedFamily B) (st : SkeletonState n b₁ F p) :
    SkeletonState n b₁ F (p + 1) := by
  classical
  have hisPt : ∀ x : st.X.space, x = st.X.base := st.isPt (by omega)
  have hf_const : ∀ x : st.X.space, st.f x = b₁ := fun x => by rw [hisPt x, st.hf]
  have hext : ∀ s : SingSimplex B (p + 1), s ∈ F.simplices (p + 1) →
      ∃ Hnew : C(unitInterval × StdSimplex (p + 1), B),
        (∀ t, Hnew (0, t) = s t) ∧
        (∀ t, Hnew (1, t) = b₁) ∧
        (∀ (i : Fin (p + 2)) (r : unitInterval) (t : StdSimplex p),
          Hnew (r, faceMap i t) = st.H p (s.comp (faceMap i)) (r, t)) := by
    intro s hs
    have h0 : ∀ (i : Fin (p + 2)) (u : StdSimplex p),
        st.H p (s.comp (faceMap i)) (0, u) = s (faceMap i u) := fun i u =>
      st.H0 p le_rfl (s.comp (faceMap i)) (F.face_closed p s hs i) u
    have h1 : ∀ (i : Fin (p + 2)) (u : StdSimplex p),
        st.H p (s.comp (faceMap i)) (1, u) = b₁ := fun i u => by
      rw [st.H1 p le_rfl (s.comp (faceMap i)) (F.face_closed p s hs i) u, hf_const]
    have hcompat : ∀ (i j : Fin (p + 2)) (r : unitInterval) (t : StdSimplex (p + 1))
        (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
        st.H p (s.comp (faceMap i)) (r, faceUnmap i ⟨t, hi⟩) =
        st.H p (s.comp (faceMap j)) (r, faceUnmap j ⟨t, hj⟩) := by
      intro i j r t hi hj
      exact face_overlap_of_compat (fun k u => st.H p (s.comp (faceMap k)) (r, u))
        (fun {r'} hpr a b hab u => by
          subst hpr
          have hfa := st.H_compat r' le_rfl (s.comp (faceMap a)) (F.face_closed (r' + 1) s hs a)
            (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab)) r u
          have hfb := st.H_compat r' le_rfl (s.comp (faceMap b)) (F.face_closed (r' + 1) s hs b)
            (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab)) r u
          dsimp only
          rw [hfa, hfb]
          have hcomp := faceMap_comp_faceMap hab
          have hsim : (s.comp (faceMap a)).comp
                (faceMap (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab))) =
              (s.comp (faceMap b)).comp
                (faceMap (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab))) := by
            ext x; exact congrArg s (congrFun (congrArg DFunLike.coe hcomp) x)
          rw [hsim])
        i j t hi hj
    let G := gluePrismBoundary b₁ s (fun i => st.H p (s.comp (faceMap i))) h0 h1 hcompat
    have hhom : ContinuousMap.Homotopic G.1 (ContinuousMap.const (Sphere (p + 1)) b₁) :=
      hB.2 (p + 1) (Nat.succ_le_succ (Nat.zero_le p)) hp G.1 (ContinuousMap.const _ b₁)
    obtain ⟨Fext, hFext⟩ := extendFromSphere b₁ G.1 hhom
    let Hnew : C(unitInterval × StdSimplex (p + 1), B) :=
      Fext.comp ((simplexPrismHomeo p : C(StdSimplex (p + 1) × unitInterval, ClosedBall (p + 2))).comp
        ContinuousMap.prodSwap)
    refine ⟨Hnew, ?_, ?_, ?_⟩
    · intro t
      change Fext (simplexPrismHomeo p (t, 0)) = s t
      have hx := hFext ⟨(simplexPrismHomeo p (t, 0)).1, by
        rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]; exact Or.inr (Or.inl rfl)⟩
      exact hx.trans (G.2.1 t)
    · intro t
      change Fext (simplexPrismHomeo p (t, 1)) = b₁
      have hx := hFext ⟨(simplexPrismHomeo p (t, 1)).1, by
        rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]; exact Or.inr (Or.inr rfl)⟩
      exact hx.trans (G.2.2.1 t)
    · intro i r u
      change Fext (simplexPrismHomeo p (faceMap i u, r)) = st.H p (s.comp (faceMap i)) (r, u)
      have hx := hFext ⟨(simplexPrismHomeo p (faceMap i u, r)).1, by
        rw [Metric.mem_sphere, dist_zero_right, simplexPrismHomeo_boundary_iff]
        exact Or.inl ⟨i, faceMap_coord_self i u⟩⟩
      exact hx.trans (G.2.2.2 i r u)
  let Htop : SingSimplex B (p + 1) → C(unitInterval × StdSimplex (p + 1), B) := fun s =>
    if hsub : Set.range s ⊆ {b₁} then ContinuousMap.const _ b₁
    else if hs : s ∈ F.simplices (p + 1) then Classical.choose (hext s hs)
    else ContinuousMap.const _ b₁
  refine
    { X := st.X
      hCW := st.hCW
      f := st.f
      hf := st.hf
      isPt := fun _ => hisPt
      α := fun j s =>
        if h : j = p + 1 then ContinuousMap.const (StdSimplex j) st.X.base else st.α j s
      H := fun j s =>
        if h : j = p + 1 then h ▸ Htop (h ▸ s) else st.H j s
      α_compat := fun j hj s hs i => by
        by_cases hjp : j = p
        · subst hjp
          have hne : j ≠ j + 1 := by omega
          simp only [dite_true, dif_neg hne]
          ext t; exact (hisPt _).symm
        · have hne1 : j + 1 ≠ p + 1 := by omega
          have hne2 : j ≠ p + 1 := by omega
          simp only [dif_neg hne1, dif_neg hne2]
          exact st.α_compat j (by omega) s hs i
      α_rel := fun j hj s hsub => by
        by_cases hjp : j = p + 1
        · simp only [dif_pos hjp]
        · simp only [dif_neg hjp]; exact st.α_rel j (by omega) s hsub
      H0 := fun j hj s hs t => by
        by_cases hjp : j = p + 1
        · subst hjp
          simp only [dite_true, Htop]
          split_ifs with hsub
          · exact (Set.mem_singleton_iff.mp (hsub ⟨t, rfl⟩)).symm
          · exact (Classical.choose_spec (hext s hs)).1 t
        · simp only [dif_neg hjp]; exact st.H0 j (by omega) s hs t
      H1 := fun j hj s hs t => by
        by_cases hjp : j = p + 1
        · subst hjp
          simp only [dite_true, Htop]
          rw [hf_const]
          split_ifs with hsub
          · rfl
          · exact (Classical.choose_spec (hext s hs)).2.1 t
        · simp only [dif_neg hjp]; exact st.H1 j (by omega) s hs t
      H_compat := fun j hj s hs i r t => by
        by_cases hjp : j = p
        · subst hjp
          have hne : j ≠ j + 1 := by omega
          simp only [dite_true, dif_neg hne, Htop]
          split_ifs with hsub
          · exact (st.H_rel j le_rfl (s.comp (faceMap i))
              (range_comp_faceMap_subset hsub i) r t).symm
          · exact (Classical.choose_spec (hext s hs)).2.2 i r t
        · have hne1 : j + 1 ≠ p + 1 := by omega
          have hne2 : j ≠ p + 1 := by omega
          simp only [dif_neg hne1, dif_neg hne2]
          exact st.H_compat j (by omega) s hs i r t
      H_rel := fun j hj s hsub r t => by
        by_cases hjp : j = p + 1
        · subst hjp
          simp only [dite_true, Htop, dif_pos hsub]; rfl
        · simp only [dif_neg hjp]; exact st.H_rel j (by omega) s hsub r t }

/-- Partial state while attaching `(p + 1)`-cells one by one for `s ∈ Done ⊆ F.simplices (p + 1)`. -/
private structure PartialState (n : ℕ) {B : Type} [TopologicalSpace B] (b₁ : B)
    (F : FaceClosedFamily B) (p : ℕ) (Done : Finset (SingSimplex B (p + 1))) where
  X : PointedSpace
  hCW : IsFinReducedCW n X
  f : C(X.space, B)
  hf : f X.base = b₁
  α : ∀ j : ℕ, SingSimplex B j → SingSimplex X.space j
  H : ∀ j : ℕ, SingSimplex B j → C(unitInterval × StdSimplex j, B)
  α_compat : ∀ j : ℕ, j + 1 ≤ p → ∀ s ∈ F.simplices (j + 1), ∀ i : Fin (j + 2),
    (α (j + 1) s).comp (faceMap i) = α j (s.comp (faceMap i))
  α_rel : ∀ j : ℕ, j ≤ p → ∀ s : SingSimplex B j,
    Set.range s ⊆ {b₁} → α j s = ContinuousMap.const (StdSimplex j) X.base
  H0 : ∀ j : ℕ, j ≤ p → ∀ s ∈ F.simplices j, ∀ t, H j s (0, t) = s t
  H1 : ∀ j : ℕ, j ≤ p → ∀ s ∈ F.simplices j, ∀ t, H j s (1, t) = f (α j s t)
  H_compat : ∀ j : ℕ, j + 1 ≤ p → ∀ s ∈ F.simplices (j + 1),
    ∀ (i : Fin (j + 2)) (r : unitInterval) (t : StdSimplex j),
      H (j + 1) s (r, faceMap i t) = H j (s.comp (faceMap i)) (r, t)
  H_rel : ∀ j : ℕ, j ≤ p → ∀ s : SingSimplex B j,
    Set.range s ⊆ {b₁} → ∀ r t, H j s (r, t) = b₁
  α_compat_top : ∀ s ∈ Done, ∀ i : Fin (p + 2),
    (α (p + 1) s).comp (faceMap i) = α p (s.comp (faceMap i))
  α_rel_top : ∀ s : SingSimplex B (p + 1),
    Set.range s ⊆ {b₁} → α (p + 1) s = ContinuousMap.const (StdSimplex (p + 1)) X.base
  H0_top : ∀ s ∈ Done, ∀ t, H (p + 1) s (0, t) = s t
  H1_top : ∀ s ∈ Done, ∀ t, H (p + 1) s (1, t) = f (α (p + 1) s t)
  H_compat_top : ∀ s ∈ Done, ∀ (i : Fin (p + 2)) (r : unitInterval) (t : StdSimplex p),
    H (p + 1) s (r, faceMap i t) = H p (s.comp (faceMap i)) (r, t)
  H_rel_top : ∀ s : SingSimplex B (p + 1),
    Set.range s ⊆ {b₁} → ∀ r t, H (p + 1) s (r, t) = b₁

/-- Attach one `(p + 1)`-cell (if `s0` does not land in `{b₁}`) to extend `Done` to `insert s0 Done`. -/
private noncomputable def attachOneSimplex {n p : ℕ} (hp : n ≤ p)
    {B : Type} [TopologicalSpace B] [DecidableEq (SingSimplex B (p + 1))]
    (b₁ : B) (F : FaceClosedFamily B)
    {Done : Finset (SingSimplex B (p + 1))} (ps : PartialState n b₁ F p Done)
    (s0 : SingSimplex B (p + 1)) (hs0 : s0 ∈ F.simplices (p + 1)) (hnotmem : s0 ∉ Done) :
    PartialState n b₁ F p (insert s0 Done) := by
  classical
  by_cases hsub0 : Set.range s0 ⊆ {b₁}
  · exact
      { X := ps.X, hCW := ps.hCW, f := ps.f, hf := ps.hf, α := ps.α, H := ps.H
        α_compat := ps.α_compat, α_rel := ps.α_rel, H0 := ps.H0, H1 := ps.H1
        H_compat := ps.H_compat, H_rel := ps.H_rel
        α_rel_top := ps.α_rel_top, H_rel_top := ps.H_rel_top
        α_compat_top := fun s hs i => by
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · rw [ps.α_rel_top s hsub0, ps.α_rel p le_rfl (s.comp (faceMap i))
              (range_comp_faceMap_subset hsub0 i)]
            rfl
          · exact ps.α_compat_top s hsd i
        H0_top := fun s hs t => by
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · rw [ps.H_rel_top s hsub0]; exact (Set.mem_singleton_iff.mp (hsub0 ⟨t, rfl⟩)).symm
          · exact ps.H0_top s hsd t
        H1_top := fun s hs t => by
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · rw [ps.H_rel_top s hsub0, ps.α_rel_top s hsub0]; exact ps.hf.symm
          · exact ps.H1_top s hsd t
        H_compat_top := fun s hs i r t => by
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · rw [ps.H_rel_top s hsub0, ps.H_rel p le_rfl (s.comp (faceMap i))
              (range_comp_faceMap_subset hsub0 i)]
          · exact ps.H_compat_top s hsd i r t }
  · have hg_compat : ∀ (i j : Fin (p + 2)) (t : StdSimplex (p + 1))
        (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
        ps.α p (s0.comp (faceMap i)) (faceUnmap i ⟨t, hi⟩) =
        ps.α p (s0.comp (faceMap j)) (faceUnmap j ⟨t, hj⟩) :=
      face_overlap_of_compat (fun k u => ps.α p (s0.comp (faceMap k)) u)
        (fun {r'} hpr a b hab u => by
          subst hpr
          have hfa := congrFun (congrArg DFunLike.coe
            (ps.α_compat r' le_rfl (s0.comp (faceMap a)) (F.face_closed (r' + 1) s0 hs0 a)
              (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab)))) u
          have hfb := congrFun (congrArg DFunLike.coe
            (ps.α_compat r' le_rfl (s0.comp (faceMap b)) (F.face_closed (r' + 1) s0 hs0 b)
              (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab)))) u
          simp only [ContinuousMap.comp_apply] at hfa hfb
          dsimp only
          rw [hfa, hfb]
          have hcomp := faceMap_comp_faceMap hab
          have hsim : (s0.comp (faceMap a)).comp
                (faceMap (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab))) =
              (s0.comp (faceMap b)).comp
                (faceMap (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab))) := by
            ext x; exact congrArg s0 (congrFun (congrArg DFunLike.coe hcomp) x)
          rw [hsim])
    let gRes := glueBoundary (fun i => ps.α p (s0.comp (faceMap i))) hg_compat
    let g : C(Sphere p, ps.X.space) := gRes.1
    have hK_compat : ∀ (i j : Fin (p + 2)) (r : unitInterval) (t : StdSimplex (p + 1))
        (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
        ps.H p (s0.comp (faceMap i)) (r, faceUnmap i ⟨t, hi⟩) =
        ps.H p (s0.comp (faceMap j)) (r, faceUnmap j ⟨t, hj⟩) := fun i j r t hi hj =>
      face_overlap_of_compat (fun k u => ps.H p (s0.comp (faceMap k)) (r, u))
        (fun {r'} hpr a b hab u => by
          subst hpr
          have hfa := ps.H_compat r' le_rfl (s0.comp (faceMap a)) (F.face_closed (r' + 1) s0 hs0 a)
            (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab)) r u
          have hfb := ps.H_compat r' le_rfl (s0.comp (faceMap b)) (F.face_closed (r' + 1) s0 hs0 b)
            (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab)) r u
          dsimp only
          rw [hfa, hfb]
          have hcomp := faceMap_comp_faceMap hab
          have hsim : (s0.comp (faceMap a)).comp
                (faceMap (b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab))) =
              (s0.comp (faceMap b)).comp
                (faceMap (a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab))) := by
            ext x; exact congrArg s0 (congrFun (congrArg DFunLike.coe hcomp) x)
          rw [hsim])
        i j t hi hj
    let KRes := glueHorn s0 (fun i => ps.H p (s0.comp (faceMap i)))
      (fun i u => ps.H0 p le_rfl (s0.comp (faceMap i)) (F.face_closed p s0 hs0 i) u) hK_compat
    let K : C(ClosedBall (p + 1) × unitInterval, B) := KRes.1
    have hglue : ∀ u : Sphere p, K (sphereToClosedBall p u, 1) = ps.f (g u) := by
      intro u
      let t : StdSimplex (p + 1) := (simplexBallHomeo p).symm (sphereToClosedBall p u)
      have hbt : simplexBallHomeo p t = sphereToClosedBall p u :=
        (simplexBallHomeo p).apply_symm_apply _
      have hnorm : ‖(simplexBallHomeo p t).1‖ = 1 := by
        rw [hbt]; have hx := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at hx
      obtain ⟨i, hi⟩ := (simplexBallHomeo_boundary_iff t).mp hnorm
      let v : StdSimplex p := faceUnmap i ⟨t, hi⟩
      have hfv : faceMap i v = t := faceMap_faceUnmap i ⟨t, hi⟩
      have hu_eq : sphereOfFace i v = u := by
        apply Subtype.ext
        change (simplexBallHomeo p (faceMap i v)).1 = u.1
        rw [hfv, hbt]; rfl
      have hsb : sphereToClosedBall p u = simplexBallHomeo p (faceMap i v) := by
        rw [hfv, hbt]
      rw [hsb, KRes.2.2 i 1 v, ps.H1 p le_rfl (s0.comp (faceMap i)) (F.face_closed p s0 hs0 i) v,
        ← gRes.2 i v, hu_eq]
    let f' : C((attachCell ps.X p g).space, B) :=
      { toFun := Quot.lift (Sum.elim (fun x => K (x, 1)) ps.f) (by
          rintro _ _ ⟨u⟩
          exact hglue u)
        continuous_toFun := continuous_quot_lift _ (Continuous.sum_elim
          (K.continuous.comp (continuous_id.prod_mk continuous_const)) ps.f.continuous) }
    have hf'_inr : ∀ y : ps.X.space, f' (mappingConeInr g y) = ps.f y := fun _ => rfl
    have hf'_inl : ∀ x : ClosedBall (p + 1), f' (mappingConeInl g x) = K (x, 1) := fun _ => rfl
    let inr : C(ps.X.space, (attachCell ps.X p g).space) := mappingConeInr g
    let α_s0 : SingSimplex (attachCell ps.X p g).space (p + 1) :=
      (mappingConeInl g).comp (simplexBallHomeo p : C(StdSimplex (p + 1), ClosedBall (p + 1)))
    let H_s0 : C(unitInterval × StdSimplex (p + 1), B) :=
      K.comp (ContinuousMap.prodMk
        ((simplexBallHomeo p : C(StdSimplex (p + 1), ClosedBall (p + 1))).comp ContinuousMap.snd)
        ContinuousMap.fst)
    refine
      { X := attachCell ps.X p g
        hCW := IsFinReducedCW.attach ps.hCW p hp g
        f := f'
        hf := ps.hf
        α := fun j s =>
          if h : j = p + 1 then
            if s = h ▸ s0 then h ▸ α_s0 else inr.comp (ps.α j s)
          else inr.comp (ps.α j s)
        H := fun j s =>
          if h : j = p + 1 then
            if s = h ▸ s0 then h ▸ H_s0 else ps.H j s
          else ps.H j s
        α_compat := fun j hj s hs i => by
          have hne1 : j + 1 ≠ p + 1 := by omega
          have hne2 : j ≠ p + 1 := by omega
          simp only [dif_neg hne1, dif_neg hne2]
          ext t
          exact congrArg inr (congrFun (congrArg DFunLike.coe (ps.α_compat j hj s hs i)) t)
        α_rel := fun j hj s hsub => by
          have hne : j ≠ p + 1 := by omega
          simp only [dif_neg hne]
          rw [ps.α_rel j hj s hsub]; rfl
        H0 := fun j hj s hs t => by
          have hne : j ≠ p + 1 := by omega
          simp only [dif_neg hne]; exact ps.H0 j hj s hs t
        H1 := fun j hj s hs t => by
          have hne : j ≠ p + 1 := by omega
          simp only [dif_neg hne]
          change ps.H j s (1, t) = f' (mappingConeInr g (ps.α j s t))
          rw [hf'_inr]; exact ps.H1 j hj s hs t
        H_compat := fun j hj s hs i r t => by
          have hne1 : j + 1 ≠ p + 1 := by omega
          have hne2 : j ≠ p + 1 := by omega
          simp only [dif_neg hne1, dif_neg hne2]
          exact ps.H_compat j hj s hs i r t
        H_rel := fun j hj s hsub r t => by
          have hne : j ≠ p + 1 := by omega
          simp only [dif_neg hne]; exact ps.H_rel j hj s hsub r t
        α_compat_top := fun s hs i => by
          have hne : p ≠ p + 1 := by omega
          simp only [dite_true, dif_neg hne]
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · simp only [ite_true]
            ext u
            change mappingConeInl g (simplexBallHomeo p (faceMap i u)) =
              mappingConeInr g (ps.α p (s.comp (faceMap i)) u)
            rw [← gRes.2 i u]
            exact Quot.sound (MappingConeRel.glue (sphereOfFace i u))
          · have hnes : s ≠ s0 := fun h => hnotmem (h ▸ hsd)
            simp only [if_neg hnes]
            ext u
            exact congrArg inr (congrFun (congrArg DFunLike.coe (ps.α_compat_top s hsd i)) u)
        α_rel_top := fun s hsub => by
          have hnes : s ≠ s0 := fun h => hsub0 (h ▸ hsub)
          simp only [dite_true, if_neg hnes]
          rw [ps.α_rel_top s hsub]; rfl
        H0_top := fun s hs t => by
          simp only [dite_true]
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · simp only [ite_true]; exact KRes.2.1 t
          · have hnes : s ≠ s0 := fun h => hnotmem (h ▸ hsd)
            simp only [if_neg hnes]; exact ps.H0_top s hsd t
        H1_top := fun s hs t => by
          simp only [dite_true]
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · simp only [ite_true]; rfl
          · have hnes : s ≠ s0 := fun h => hnotmem (h ▸ hsd)
            simp only [if_neg hnes]
            change ps.H (p + 1) s (1, t) = f' (mappingConeInr g (ps.α (p + 1) s t))
            rw [hf'_inr]; exact ps.H1_top s hsd t
        H_compat_top := fun s hs i r t => by
          have hne : p ≠ p + 1 := by omega
          simp only [dite_true, dif_neg hne]
          rcases Finset.mem_insert.mp hs with rfl | hsd
          · simp only [ite_true]; exact KRes.2.2 i r t
          · have hnes : s ≠ s0 := fun h => hnotmem (h ▸ hsd)
            simp only [if_neg hnes]; exact ps.H_compat_top s hsd i r t
        H_rel_top := fun s hsub r t => by
          have hnes : s ≠ s0 := fun h => hsub0 (h ▸ hsub)
          simp only [dite_true, if_neg hnes]
          exact ps.H_rel_top s hsub r t }

/-- Inductive step for `k = p + 1` with `n ≤ p`: attach one `(p + 1)`-cell per non-degenerate
simplex in `F.simplices (p + 1)`. -/
noncomputable def skeleton_step_gt_n {n p : ℕ} (hp : n ≤ p)
    {B : Type} [TopologicalSpace B] (b₁ : B)
    (F : FaceClosedFamily B) (st : SkeletonState n b₁ F p) :
    SkeletonState n b₁ F (p + 1) := by
  classical
  have hbuild : ∀ (Done : Finset (SingSimplex B (p + 1))),
      Done ⊆ F.simplices (p + 1) → Nonempty (PartialState n b₁ F p Done) := by
    intro Done
    induction Done using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨{
        X := st.X, hCW := st.hCW, f := st.f, hf := st.hf
        α := fun j s =>
          if j = p + 1 then ContinuousMap.const (StdSimplex j) st.X.base else st.α j s
        H := fun j s =>
          if j = p + 1 then ContinuousMap.const _ b₁ else st.H j s
        α_compat := fun j hj s hs i => by
          have h1 : j + 1 ≠ p + 1 := by omega
          have h2 : j ≠ p + 1 := by omega
          simp only [if_neg h1, if_neg h2]; exact st.α_compat j hj s hs i
        α_rel := fun j hj s hsub => by
          have h1 : j ≠ p + 1 := by omega
          simp only [if_neg h1]; exact st.α_rel j hj s hsub
        H0 := fun j hj s hs t => by
          have h1 : j ≠ p + 1 := by omega
          simp only [if_neg h1]; exact st.H0 j hj s hs t
        H1 := fun j hj s hs t => by
          have h1 : j ≠ p + 1 := by omega
          simp only [if_neg h1]; exact st.H1 j hj s hs t
        H_compat := fun j hj s hs i r t => by
          have h1 : j + 1 ≠ p + 1 := by omega
          have h2 : j ≠ p + 1 := by omega
          simp only [if_neg h1, if_neg h2]; exact st.H_compat j hj s hs i r t
        H_rel := fun j hj s hsub r t => by
          have h1 : j ≠ p + 1 := by omega
          simp only [if_neg h1]; exact st.H_rel j hj s hsub r t
        α_compat_top := fun _ hs => absurd hs (Finset.not_mem_empty _)
        α_rel_top := fun _ _ => by simp
        H0_top := fun _ hs => absurd hs (Finset.not_mem_empty _)
        H1_top := fun _ hs => absurd hs (Finset.not_mem_empty _)
        H_compat_top := fun _ hs => absurd hs (Finset.not_mem_empty _)
        H_rel_top := fun _ _ _ _ => by simp }⟩
    | @insert s0 Done hnotmem ih =>
      intro hsub
      obtain ⟨ps⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      exact ⟨attachOneSimplex hp b₁ F ps s0 (hsub (Finset.mem_insert_self s0 Done)) hnotmem⟩
  let ps := Classical.choice (hbuild (F.simplices (p + 1)) (Finset.Subset.refl _))
  exact
    { X := ps.X, hCW := ps.hCW, f := ps.f, hf := ps.hf
      isPt := fun h => by omega
      α := ps.α, H := ps.H
      α_compat := fun j hj s hs i => by
        by_cases hjp : j = p
        · subst hjp; exact ps.α_compat_top s hs i
        · exact ps.α_compat j (by omega) s hs i
      α_rel := fun j hj s hsub => by
        by_cases hjp : j = p + 1
        · subst hjp; exact ps.α_rel_top s hsub
        · exact ps.α_rel j (by omega) s hsub
      H0 := fun j hj s hs t => by
        by_cases hjp : j = p + 1
        · subst hjp; exact ps.H0_top s hs t
        · exact ps.H0 j (by omega) s hs t
      H1 := fun j hj s hs t => by
        by_cases hjp : j = p + 1
        · subst hjp; exact ps.H1_top s hs t
        · exact ps.H1 j (by omega) s hs t
      H_compat := fun j hj s hs i r t => by
        by_cases hjp : j = p
        · subst hjp; exact ps.H_compat_top s hs i r t
        · exact ps.H_compat j (by omega) s hs i r t
      H_rel := fun j hj s hsub r t => by
        by_cases hjp : j = p + 1
        · subst hjp; exact ps.H_rel_top s hsub r t
        · exact ps.H_rel j (by omega) s hsub r t }

/-- Build a complete `SkeletonState n b₁ F k` for any `k : ℕ`. -/
noncomputable def buildSkeletonState (n : ℕ) {B : Type} [TopologicalSpace B]
    (hB : IsNConnected n B) (b₁ : B) (F : FaceClosedFamily B) :
    ∀ k : ℕ, SkeletonState n b₁ F k
  | 0 => skeleton_step_zero n hB b₁ F
  | p + 1 =>
      let st := buildSkeletonState n hB b₁ F p
      if hp : p + 1 ≤ n then skeleton_step_le_n hp hB b₁ F st
      else skeleton_step_gt_n (by omega) b₁ F st

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
