import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.TubeGlue

/-!
# Inductive Construction of `SimplexHomotopyFamily` from `PairCompress`

Proves `nonempty_simplexHomotopyFamily_of_pairCompress` and
`subsingleton_relCohomology_of_pairCompress`: if `(Z, A)` satisfies `PairCompress Z A N`,
then `RelSingCohomology Z A q` is subsingleton for all `1 ≤ q ≤ N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology

noncomputable section

private lemma overlap_agree_lt {Z : Type} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    (F : SimplexHomotopyFamily Z A k) (σ : SingSimplex Z (k + 1))
    (t : unitInterval) (u : StdSimplex (k + 1))
    {i j : Fin (k + 2)} (hij : i.1 < j.1) (hi : u.1 i = 0) (hj : u.1 j = 0) :
    F.P k le_rfl (σ.comp (faceMap i)) (t, faceUnmap i u hi) =
      F.P k le_rfl (σ.comp (faceMap j)) (t, faceUnmap j u hj) := by
  cases k with
  | zero =>
    exfalso
    have hsum : u.1 (0 : Fin 2) + u.1 (1 : Fin 2) = 1 := by
      have h2 : (∑ a : Fin 2, u.1 a) = 1 := u.2
      simpa [Fin.sum_univ_two] using h2
    have hi0 : i = (0 : Fin 2) := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hj1 : j = (1 : Fin 2) := Fin.ext (by simp only [Fin.val_one]; omega)
    subst hi0; subst hj1
    rw [hi, hj, add_zero] at hsum
    exact zero_ne_one hsum
  | succ m =>
    obtain ⟨i', j', hcomm, hisucc, hjsucc⟩ := face_face_comm_aux hij
    have h1 : (faceUnmap i u hi).1 j' = 0 := by
      change u.1 (i.succAbove j') = 0
      rw [hisucc, hj]
    let w : StdSimplex m := faceUnmap j' (faceUnmap i u hi) h1
    have hw1 : faceMap j' w = faceUnmap i u hi := faceMap_faceUnmap j' _ h1
    have hw2 : faceMap i' w = faceUnmap j u hj := by
      apply faceMap_injective j
      rw [faceMap_faceUnmap]
      have hcomp : faceMap j (faceMap i' w) = faceMap i (faceMap j' w) :=
        congrArg (fun f : C(StdSimplex m, StdSimplex (m + 2)) => f w) hcomm.symm
      rw [hcomp, hw1, faceMap_faceUnmap]
    rw [← hw1, ← hw2]
    rw [F.face_compat m le_rfl (σ.comp (faceMap i)) j' t w]
    rw [F.face_compat m le_rfl (σ.comp (faceMap j)) i' t w]
    have hσ : (σ.comp (faceMap i)).comp (faceMap j') = (σ.comp (faceMap j)).comp (faceMap i') := by
      ext x; exact congrArg σ (congrArg (fun f : C(StdSimplex m, StdSimplex (m + 2)) => f x) hcomm)
    rw [hσ]

private lemma overlap_agree {Z : Type} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    (F : SimplexHomotopyFamily Z A k) (σ : SingSimplex Z (k + 1))
    (t : unitInterval) (u : StdSimplex (k + 1))
    (i j : Fin (k + 2)) (hi : u.1 i = 0) (hj : u.1 j = 0) :
    F.P k le_rfl (σ.comp (faceMap i)) (t, faceUnmap i u hi) =
      F.P k le_rfl (σ.comp (faceMap j)) (t, faceUnmap j u hj) := by
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · exact overlap_agree_lt F σ t u hij hi hj
  · have hij' : i = j := Fin.ext heq; subst hij'; rfl
  · exact (overlap_agree_lt F σ t u hji hj hi).symm

private def buildRetractHomotopy {Z : Type} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    (F : SimplexHomotopyFamily Z A k) (σ : SingSimplex Z (k + 1)) :
    {H₁ : C(unitInterval × StdSimplex (k + 1), Z) //
      (∀ u, H₁ (0, u) = σ u) ∧
      (∀ i t u, H₁ (t, faceMap i u) = F.P k le_rfl (σ.comp (faceMap i)) (t, u))} := by
  let gFun : unitInterval × StdSimplex (k + 1) → Z := fun q =>
    if h0 : q.1 = 0 then σ q.2
    else if hb : q.2 ∈ simplexBoundary k then
      let i := Classical.choose hb
      F.P k le_rfl (σ.comp (faceMap i)) (q.1, faceUnmap i q.2 (Classical.choose_spec hb))
    else σ q.2
  have hg_zero : ∀ u, gFun (0, u) = σ u := fun u => dif_pos rfl
  have hg_face : ∀ (i : Fin (k + 2)) (q : unitInterval × StdSimplex (k + 1)) (hi : q.2.1 i = 0),
      gFun q = F.P k le_rfl (σ.comp (faceMap i)) (q.1, faceUnmap i q.2 hi) := by
    intro i q hi
    simp only [gFun]
    split_ifs with h0 hb
    · rw [h0, F.map_zero]; exact congrArg σ (faceMap_faceUnmap i q.2 hi).symm
    · exact overlap_agree F σ q.1 q.2 (Classical.choose hb) i (Classical.choose_spec hb) hi
    · exact absurd ⟨i, hi⟩ hb
  have hcont : Continuous (fun p => gFun (radialRetract p)) := by
    rw [continuous_iff_isClosed]
    intro C hC
    let S : Option (Fin (k + 2)) → Set (unitInterval × StdSimplex (k + 1)) := fun o =>
      match o with
      | none => {p | (radialRetract p).1 = 0}
      | some i => {p | (radialRetract p).2.1 i = 0}
    have hS_closed : ∀ o, IsClosed (S o) := by
      rintro (rfl | i)
      · exact isClosed_eq (continuous_fst.comp radialRetract.continuous) continuous_const
      · exact isClosed_eq ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_snd.comp radialRetract.continuous)))
          continuous_const
    have hcov : ∀ p, ∃ o, p ∈ S o := by
      intro p
      rcases radialRetract_mem_J p with h0 | ⟨i, hi⟩
      · exact ⟨none, h0⟩
      · exact ⟨some i, hi⟩
    have heq : (fun p => gFun (radialRetract p)) ⁻¹' C =
        ⋃ o : Option (Fin (k + 2)), ((fun p => gFun (radialRetract p)) ⁻¹' C) ∩ S o := by
      ext p; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hp => let ⟨o, ho⟩ := hcov p; ⟨o, hp, ho⟩, fun ⟨_, hp, _⟩ => hp⟩
    rw [heq]
    refine isClosed_iUnion_of_finite fun o => ?_
    cases o with
    | none =>
      have hpiece : ((fun p => gFun (radialRetract p)) ⁻¹' C) ∩ S none =
          ((σ.comp (ContinuousMap.snd.comp radialRetract)) ⁻¹' C) ∩ S none := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_preimage]
        refine and_congr_left fun hp => ?_
        have h0 : (radialRetract p).1 = 0 := hp
        have : gFun (radialRetract p) = σ (radialRetract p).2 := by
          conv_lhs => rw [show radialRetract p = (0, (radialRetract p).2) from Prod.ext h0 rfl]
          exact hg_zero _
        rw [this]; rfl
      rw [hpiece]
      exact (hC.preimage (σ.comp (ContinuousMap.snd.comp radialRetract)).continuous).inter
        (hS_closed none)
    | some i =>
      let φ : S (some i) → Z := fun p =>
        F.P k le_rfl (σ.comp (faceMap i))
          ((radialRetract p.1).1, faceUnmap i (radialRetract p.1).2 p.2)
      have hφ_cont : Continuous φ := by
        refine (F.P k le_rfl (σ.comp (faceMap i))).continuous.comp ?_
        refine (continuous_fst.comp (radialRetract.continuous.comp continuous_subtype_val)).prod_mk ?_
        exact (continuous_faceUnmap i).comp (Continuous.subtype_mk
          (continuous_snd.comp (radialRetract.continuous.comp continuous_subtype_val))
          (fun x => x.2))
      have hpiece : ((fun p => gFun (radialRetract p)) ⁻¹' C) ∩ S (some i) =
          Subtype.val '' (φ ⁻¹' C) := by
        ext p; constructor
        · rintro ⟨hpC, hpS⟩
          refine ⟨⟨p, hpS⟩, ?_, rfl⟩
          show φ ⟨p, hpS⟩ ∈ C
          dsimp only [φ]
          rwa [← hg_face i (radialRetract p) hpS]
        · rintro ⟨⟨q, hqS⟩, hqC, rfl⟩
          refine ⟨?_, hqS⟩
          show gFun (radialRetract q) ∈ C
          rw [hg_face i (radialRetract q) hqS]
          exact hqC
      rw [hpiece]
      exact (hS_closed (some i)).isClosedMap_subtype_val _ (hC.preimage hφ_cont)
  refine ⟨⟨fun p => gFun (radialRetract p), hcont⟩, fun u => ?_, fun i t u => ?_⟩
  · change gFun (radialRetract (0, u)) = σ u
    rw [radialRetract_eq_self (0, u) (Or.inl rfl), hg_zero]
  · change gFun (radialRetract (t, faceMap i u)) = _
    rw [radialRetract_eq_self (t, faceMap i u) (Or.inr (faceMap_mem_boundary i u))]
    rw [hg_face i (t, faceMap i u) (faceMap_apply_self i u), faceUnmap_faceMap]

private def extendFamily {Z : Type} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    (F : SimplexHomotopyFamily Z A k)
    (hcomp : ∀ (σ' : SingSimplex Z (k + 1)),
      (∀ u ∈ simplexBoundary k, σ' u ∈ A) →
      ∃ H : C(unitInterval × StdSimplex (k + 1), Z),
        (∀ u, H (0, u) = σ' u) ∧
        (∀ u, H (1, u) ∈ A) ∧
        (∀ t u, u ∈ simplexBoundary k → H (t, u) = σ' u)) :
    SimplexHomotopyFamily Z A (k + 1) := by
  let extTop (σ : SingSimplex Z (k + 1)) :
      {H : C(unitInterval × StdSimplex (k + 1), Z) //
        (∀ u, H (0, u) = σ u) ∧
        (∀ u, H (1, u) ∈ A) ∧
        (∀ i t u, H (t, faceMap i u) = F.P k le_rfl (σ.comp (faceMap i)) (t, u)) ∧
        (Set.range σ ⊆ A → ∀ t u, H (t, u) = σ u)} := by
    by_cases hA : Set.range σ ⊆ A
    · refine ⟨σ.comp ContinuousMap.snd, fun _ => rfl, fun u => hA ⟨u, rfl⟩, ?_, fun _ _ _ => rfl⟩
      intro i t u
      symm
      exact F.stat_on_A k le_rfl (σ.comp (faceMap i))
        (fun y ⟨v, hv⟩ => hv ▸ hA ⟨faceMap i v, rfl⟩) t u
    · obtain ⟨H₁, hH₁_zero, hH₁_face⟩ := buildRetractHomotopy F σ
      let σ' : SingSimplex Z (k + 1) :=
        H₁.comp (ContinuousMap.prodMk (ContinuousMap.const (StdSimplex (k + 1)) 1) (ContinuousMap.id _))
      have hσ'_bdry : ∀ u ∈ simplexBoundary k, σ' u ∈ A := by
        rintro u ⟨i, hi⟩
        have hu : u = faceMap i (faceUnmap i u hi) := (faceMap_faceUnmap i u hi).symm
        change H₁ (1, u) ∈ A
        rw [hu, hH₁_face]
        exact F.map_one_mem k le_rfl (σ.comp (faceMap i)) (faceUnmap i u hi)
      let hH₂ := Classical.choose_spec (hcomp σ' hσ'_bdry)
      let H₂ := Classical.choose (hcomp σ' hσ'_bdry)
      let H := tubeGlue H₁ H₂ hH₂.1 hH₂.2.2
      refine ⟨H, fun u => (tubeGlue_zero H₁ H₂ hH₂.1 hH₂.2.2 u).trans (hH₁_zero u),
        tubeGlue_one_mem H₁ H₂ hH₂.1 hH₂.2.2 hσ'_bdry hH₂.2.1,
        fun i t u => (tubeGlue_boundary H₁ H₂ hH₂.1 hH₂.2.2 t (faceMap_mem_boundary i u)).trans
          (hH₁_face i t u),
        fun hA' => absurd hA' hA⟩
  exact
    { P := fun m hm σ =>
        if hmk : m ≤ k then F.P m hmk σ
        else
          have heq : m = k + 1 := by omega
          heq ▸ (extTop (heq ▸ σ)).1
      map_zero := fun m hm σ u => by
        dsimp only
        split_ifs with hmk
        · exact F.map_zero m hmk σ u
        · have heq : m = k + 1 := by omega
          subst heq; exact (extTop σ).2.1 u
      map_one_mem := fun m hm σ u => by
        dsimp only
        split_ifs with hmk
        · exact F.map_one_mem m hmk σ u
        · have heq : m = k + 1 := by omega
          subst heq; exact (extTop σ).2.2.1 u
      face_compat := fun m hm σ i t u => by
        dsimp only
        split_ifs with h1 h2
        · exact F.face_compat m h1 σ i t u
        · omega
        · have hmk : m = k := by omega
          subst hmk
          exact (extTop σ).2.2.2.1 i t u
        · omega
      stat_on_A := fun m hm σ hσ t u => by
        dsimp only
        split_ifs with hmk
        · exact F.stat_on_A m hmk σ hσ t u
        · have heq : m = k + 1 := by omega
          subst heq; exact (extTop σ).2.2.2.2 hσ t u }

private def pt0 : StdSimplex 0 :=
  ⟨fun _ => 1, by change (∑ _ : Fin 1, (1 : NNReal)) = 1; simp⟩

private def baseFamily {Z : Type} [TopologicalSpace Z] {A : Set Z}
    (h0 : ∀ z : Z, ∃ γ : C(unitInterval, Z), γ 0 = z ∧ γ 1 ∈ A) :
    SimplexHomotopyFamily Z A 0 where
  P m hm σ :=
    if hA : Set.range σ ⊆ A then σ.comp ContinuousMap.snd
    else
      have hm0 : m = 0 := Nat.le_zero.mp hm
      (Classical.choose (h0 (σ (hm0 ▸ pt0)))).comp ContinuousMap.fst
  map_zero m hm σ u := by
    dsimp only
    split_ifs with hA
    · rfl
    · have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      have hu : u = pt0 := by
        apply Subtype.ext; funext i
        have hi : i = (0 : Fin 1) := Fin.eq_zero i
        subst hi
        have ha : u.1 (0 : Fin 1) = 1 := by
          have h1 : (∑ a : Fin 1, u.1 a) = 1 := u.2
          simpa using h1
        exact ha
      rw [hu]
      exact (Classical.choose_spec (h0 (σ pt0))).1
  map_one_mem m hm σ u := by
    dsimp only
    split_ifs with hA
    · exact hA ⟨u, rfl⟩
    · exact (Classical.choose_spec (h0 _)).2
  face_compat m hm := by omega
  stat_on_A m hm σ hσ t u := by dsimp only; rw [dif_pos hσ]; rfl

/-- Main theorem: `PairCompress Z A N` implies `Nonempty (SimplexHomotopyFamily Z A N)`. -/
theorem nonempty_simplexHomotopyFamily_of_pairCompress {Z : Type} [TopologicalSpace Z]
    {A : Set Z} {N : ℕ} (h : PairCompress Z A N) :
    Nonempty (SimplexHomotopyFamily Z A N) := by
  induction N with
  | zero => exact ⟨baseFamily h.compress_zero⟩
  | succ k ih =>
    obtain ⟨F⟩ := ih ⟨h.compress_zero, fun m hm => h.compress_succ m (by omega)⟩
    exact ⟨extendFamily F (h.compress_succ k le_rfl)⟩

/-- Corollary: `PairCompress Z A N` kills `RelSingCohomology Z A q` for all `1 ≤ q ≤ N`. -/
theorem subsingleton_relCohomology_of_pairCompress {Z : Type} [TopologicalSpace Z]
    {A : Set Z} {N : ℕ} (h : PairCompress Z A N) (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    Subsingleton (RelSingCohomology Z A q) := by
  obtain ⟨F⟩ := nonempty_simplexHomotopyFamily_of_pairCompress h
  exact subsingleton_relCohomology_of_simplexHomotopyFamily F q hq1 hqN

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
