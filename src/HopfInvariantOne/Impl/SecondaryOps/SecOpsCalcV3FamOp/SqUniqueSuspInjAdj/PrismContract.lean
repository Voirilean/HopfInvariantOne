import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PrismGeom

/-!
# Relative Cohomology Contraction from a Face-Compatible Simplex Homotopy Family

Given a face-compatible family of simplex compressions `P_k(σ) : I × Δ^k → Z` into `A ⊆ Z`
for all `0 ≤ k ≤ N`, proves `Subsingleton (RelSingCohomology Z A q)` for all `1 ≤ q ≤ N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open HopfInvariantOne.Specs.SingularCohomology

noncomputable section

/-- A face-compatible family of homotopies compressing all `k`-simplices (`k ≤ N`) of `Z` into `A`,
stationary on simplices already lying in `A`. -/
structure SimplexHomotopyFamily (Z : Type) [TopologicalSpace Z] (A : Set Z) (N : ℕ) where
  P : ∀ (k : ℕ), k ≤ N → SingSimplex Z k → C(unitInterval × StdSimplex k, Z)
  map_zero : ∀ k (hk : k ≤ N) (σ : SingSimplex Z k) (u : StdSimplex k), P k hk σ (0, u) = σ u
  map_one_mem : ∀ k (hk : k ≤ N) (σ : SingSimplex Z k) (u : StdSimplex k), P k hk σ (1, u) ∈ A
  face_compat : ∀ k (hk : k + 1 ≤ N) (σ : SingSimplex Z (k + 1)) (i : Fin (k + 2))
      (t : unitInterval) (u : StdSimplex k),
    P (k + 1) hk σ (t, faceMap i u) = P k (by omega) (σ.comp (faceMap i)) (t, u)
  stat_on_A : ∀ k (hk : k ≤ N) (σ : SingSimplex Z k),
    Set.range σ ⊆ A → ∀ t u, P k hk σ (t, u) = σ u

private def famPrismSimplex {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) {n : ℕ} (hn : n ≤ N)
    (σ : SingSimplex Z n) (k : Fin (n + 1)) : SingSimplex Z (n + 1) :=
  (F.P n hn σ).comp (prismMap k)

private def famPrismOp {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) (n : ℕ) (hn : n ≤ N) :
    SingCochain Z (n + 1) →ₗ[ZMod 2] SingCochain Z n where
  toFun φ σ := ∑ k : Fin (n + 1), φ (famPrismSimplex F hn σ k)
  map_add' φ ψ := by ext σ; simp [Finset.sum_add_distrib]
  map_smul' r φ := by ext σ; simp [Finset.mul_sum]

private lemma famPrismOp_mem_rel {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) (n : ℕ) (hn : n ≤ N)
    {φ : SingCochain Z (n + 1)} (hφ : φ ∈ RelSingCochain Z A (n + 1)) :
    famPrismOp F n hn φ ∈ RelSingCochain Z A n := by
  intro σ hσ
  change ∑ k : Fin (n + 1), φ (famPrismSimplex F hn σ k) = 0
  refine Finset.sum_eq_zero fun k _ => hφ _ ?_
  rintro _ ⟨t, rfl⟩
  change F.P n hn σ (prismTime k t, degenMap k t) ∈ A
  rw [F.stat_on_A n hn σ hσ]
  exact hσ ⟨degenMap k t, rfl⟩

private def famTopSimplex {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) {n : ℕ} (hn : n ≤ N)
    (σ : SingSimplex Z n) : SingSimplex Z n :=
  (F.P n hn σ).comp (ContinuousMap.prodMk (ContinuousMap.const (StdSimplex n) 1) (ContinuousMap.id _))

private lemma famTopSimplex_range_subset {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) {n : ℕ} (hn : n ≤ N) (σ : SingSimplex Z n) :
    Set.range (famTopSimplex F hn σ) ⊆ A := by
  rintro _ ⟨u, rfl⟩
  exact F.map_one_mem n hn σ u

private lemma famPrismSimplex_comp_face_zero {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) {n : ℕ} (hn : n ≤ N) (σ : SingSimplex Z n) :
    (famPrismSimplex F hn σ (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      famTopSimplex F hn σ := by
  ext t
  have ht : prismTime (0 : Fin (n + 1)) (faceMap (0 : Fin (n + 2)) t) = 1 :=
    congrArg (fun m : C(StdSimplex n, unitInterval) => m t) (prismTime_comp_face_zero n)
  have hd : degenMap (0 : Fin (n + 1)) (faceMap (0 : Fin (n + 2)) t) = t := by
    have h := congrArg (fun m : C(StdSimplex n, StdSimplex n) => m t)
      (degenMap_comp_face_self (0 : Fin (n + 1)))
    simpa using h
  change F.P n hn σ (prismTime 0 (faceMap 0 t), degenMap 0 (faceMap 0 t)) = F.P n hn σ (1, t)
  rw [ht, hd]

private lemma famPrismSimplex_comp_face_last {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) {n : ℕ} (hn : n ≤ N) (σ : SingSimplex Z n) :
    (famPrismSimplex F hn σ (Fin.last n)).comp (faceMap (Fin.last (n + 1))) = σ := by
  ext t
  have ht : prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) t) = 0 :=
    congrArg (fun m : C(StdSimplex n, unitInterval) => m t) (prismTime_comp_face_last n)
  have hd : degenMap (Fin.last n) (faceMap (Fin.last (n + 1)) t) = t := by
    have h := congrArg (fun m : C(StdSimplex n, StdSimplex n) => m t)
      (degenMap_comp_face_succ (Fin.last n))
    simpa [Fin.succ_last] using h
  change F.P n hn σ (prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) t),
    degenMap (Fin.last n) (faceMap (Fin.last (n + 1)) t)) = σ t
  rw [ht, hd, F.map_zero]

private lemma famPrism_homotopy_succ {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) (n : ℕ) (hn : n + 1 ≤ N)
    (φ : SingCochain Z (n + 1)) (hφ : φ ∈ RelSingCochain Z A (n + 1)) :
    coboundary Z n (famPrismOp F n (by omega) φ) +
      famPrismOp F (n + 1) hn (coboundary Z (n + 1) φ) = φ := by
  ext σ
  let G : Fin (n + 2) × Fin (n + 3) → ZMod 2 := fun p =>
    φ ((famPrismSimplex F hn σ p.1).comp (faceMap p.2))
  have hPδ : famPrismOp F (n + 1) hn (coboundary Z (n + 1) φ) σ =
      ∑ p : Fin (n + 2) × Fin (n + 3), G p := by
    change ∑ k : Fin (n + 2), ∑ i : Fin (n + 3), G (k, i) = _
    rw [Fintype.sum_prod_type]
  have hδP : coboundary Z n (famPrismOp F n (by omega) φ) σ =
      ∑ q : Fin (n + 2) × Fin (n + 1), φ (famPrismSimplex F (by omega) (σ.comp (faceMap q.1)) q.2) := by
    change ∑ i : Fin (n + 2), ∑ k : Fin (n + 1),
      φ (famPrismSimplex F (by omega) (σ.comp (faceMap i)) k) = _
    rw [Fintype.sum_prod_type]
  let Off : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1)
  let Diag : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter (fun p => ¬ (p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1))
  have hsplit : (∑ p : Fin (n + 2) × Fin (n + 3), G p) = (∑ p ∈ Off, G p) + (∑ p ∈ Diag, G p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1)]
  have hOff_eq : (∑ p ∈ Off, G p) =
      ∑ q : Fin (n + 2) × Fin (n + 1), φ (famPrismSimplex F (by omega) (σ.comp (faceMap q.1)) q.2) := by
    refine Finset.sum_bij
      (fun p hp =>
        if h : p.2.1 < p.1.1 then
          (⟨p.2.1, by omega⟩, p.1.pred (by intro h0; rw [h0] at h; simp at h))
        else
          (p.2.pred (by
            have hor := (Finset.mem_filter.mp hp).2
            have hgt : p.1.1 + 1 < p.2.1 := hor.resolve_left h
            intro h0; rw [h0] at hgt; simp at hgt),
           ⟨p.1.1, by
            have hor := (Finset.mem_filter.mp hp).2
            have hgt : p.1.1 + 1 < p.2.1 := hor.resolve_left h
            omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hor₁ := (Finset.mem_filter.mp hp₁).2
      have hor₂ := (Finset.mem_filter.mp hp₂).2
      by_cases h₁ : p₁.2.1 < p₁.1.1 <;> by_cases h₂ : p₂.2.1 < p₂.1.1
      · simp only [dif_pos h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        ext
        · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
          omega
        · simpa using congrArg Fin.val ha
      · have hgt₂ : p₂.1.1 + 1 < p₂.2.1 := hor₂.resolve_left h₂
        simp only [dif_pos h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : p₁.2.1 = p₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : p₁.1.1 - 1 = p₂.1.1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ : p₁.1.1 + 1 < p₁.2.1 := hor₁.resolve_left h₁
        simp only [dif_neg h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : p₁.2.1 - 1 = p₂.2.1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : p₁.1.1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ : p₁.1.1 + 1 < p₁.2.1 := hor₁.resolve_left h₁
        have hgt₂ : p₂.1.1 + 1 < p₂.2.1 := hor₂.resolve_left h₂
        simp only [dif_neg h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        ext
        · simpa using congrArg Fin.val hb
        · have ha' : p₁.2.1 - 1 = p₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
          omega
    · intro q _
      by_cases hq : q.1.1 ≤ q.2.1
      · refine ⟨(q.2.succ, q.1.castSucc), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
          simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        · have hlt : (q.1.castSucc : Fin (n + 3)).1 < q.2.succ.1 := by
            simp only [Fin.coe_castSucc, Fin.val_succ]; omega
          simp only [dif_pos hlt]; ext <;> simp
      · refine ⟨(q.2.castSucc, q.1.succ), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
          simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        · have hnot : ¬ (q.1.succ : Fin (n + 3)).1 < q.2.castSucc.1 := by
            simp only [Fin.coe_castSucc, Fin.val_succ]; omega
          simp only [dif_neg hnot]; ext <;> simp
    · intro p hp
      have hor := (Finset.mem_filter.mp hp).2
      by_cases h : p.2.1 < p.1.1
      · simp only [dif_pos h]; dsimp only [G]; congr 1; ext t
        have ht : prismTime p.1 (faceMap p.2 t) =
            prismTime (p.1.pred (by intro h0; rw [h0] at h; simp at h)) t :=
          congrArg (fun m : C(StdSimplex (n + 1), unitInterval) => m t) (prismTime_comp_face_lt h)
        have hd : degenMap p.1 (faceMap p.2 t) =
            faceMap ⟨p.2.1, by omega⟩
              (degenMap (p.1.pred (by intro h0; rw [h0] at h; simp at h)) t) :=
          congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t) (degenMap_comp_face_lt h)
        change F.P (n + 1) hn σ (prismTime p.1 (faceMap p.2 t), degenMap p.1 (faceMap p.2 t)) =
          F.P n (by omega) (σ.comp (faceMap ⟨p.2.1, by omega⟩)) (prismTime _ t, degenMap _ t)
        rw [ht, hd, F.face_compat]
      · have hgt : p.1.1 + 1 < p.2.1 := hor.resolve_left h
        simp only [dif_neg h]; dsimp only [G]; congr 1; ext t
        have ht : prismTime p.1 (faceMap p.2 t) = prismTime ⟨p.1.1, by omega⟩ t :=
          congrArg (fun m : C(StdSimplex (n + 1), unitInterval) => m t) (prismTime_comp_face_gt hgt)
        have hd : degenMap p.1 (faceMap p.2 t) =
            faceMap (p.2.pred (by intro h0; rw [h0] at hgt; simp at hgt))
              (degenMap ⟨p.1.1, by omega⟩ t) :=
          congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t) (degenMap_comp_face_gt hgt)
        change F.P (n + 1) hn σ (prismTime p.1 (faceMap p.2 t), degenMap p.1 (faceMap p.2 t)) =
          F.P n (by omega) (σ.comp (faceMap (p.2.pred _))) (prismTime ⟨p.1.1, by omega⟩ t, degenMap ⟨p.1.1, by omega⟩ t)
        rw [ht, hd, F.face_compat]
  have hDiag_eq : (∑ p ∈ Diag, G p) = φ σ := by
    have hDiag_split :
        (∑ p ∈ Diag, G p) =
        (∑ k : Fin (n + 2), G (k, k.castSucc)) + (∑ k : Fin (n + 2), G (k, k.succ)) := by
      let D₁ : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ.filter (fun p => p.2.1 = p.1.1)
      let D₂ : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ.filter (fun p => p.2.1 = p.1.1 + 1)
      have hU : Diag = D₁ ∪ D₂ := by
        ext p; simp only [Diag, D₁, D₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]; intro p hp1 hp2; rw [Finset.mem_filter] at hp1 hp2; omega
      rw [hU, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h1; dsimp only at h1
          have h1' := (Finset.mem_filter.mp hp₁).2; have h2' := (Finset.mem_filter.mp hp₂).2
          ext; exact congrArg Fin.val h1; have hv := congrArg Fin.val h1; omega
        · intro k _; exact ⟨(k, k.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp; have hp' := (Finset.mem_filter.mp hp).2; congr 1; ext; rfl; exact hp'
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h1; dsimp only at h1
          have h1' := (Finset.mem_filter.mp hp₁).2; have h2' := (Finset.mem_filter.mp hp₂).2
          ext; exact congrArg Fin.val h1; have hv := congrArg Fin.val h1; omega
        · intro k _; exact ⟨(k, k.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp; have hp' := (Finset.mem_filter.mp hp).2; congr 1; ext; rfl; exact hp'
    rw [hDiag_split, Fin.sum_univ_succ (f := fun k : Fin (n + 2) => G (k, k.castSucc)),
      Fin.sum_univ_castSucc (f := fun k : Fin (n + 2) => G (k, k.succ))]
    have h0 : G (0, (0 : Fin (n + 2)).castSucc) = 0 := by
      dsimp only [G]
      rw [show (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) from rfl,
        famPrismSimplex_comp_face_zero F hn σ]
      exact hφ _ (famTopSimplex_range_subset F hn σ)
    have hlast : G (Fin.last (n + 1), (Fin.last (n + 1)).succ) = φ σ := by
      dsimp only [G]
      rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from Fin.succ_last (n + 1),
        famPrismSimplex_comp_face_last F hn σ]
    have hmid : ∀ k : Fin (n + 1), G (k.succ, k.succ.castSucc) = G (k.castSucc, k.castSucc.succ) := by
      intro k; dsimp only [G]; congr 1; ext t
      have ht : prismTime k.castSucc (faceMap k.succ.castSucc t) =
          prismTime k.succ (faceMap k.succ.castSucc t) :=
        congrArg (fun m : C(StdSimplex (n + 1), unitInterval) => m t) (prismTime_comp_face_eq_succ k)
      have hd1 : degenMap k.succ (faceMap k.succ.castSucc t) = t := by
        simpa using congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t)
          (degenMap_comp_face_self k.succ)
      have hd2 : degenMap k.castSucc (faceMap k.castSucc.succ t) = t := by
        simpa using congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t)
          (degenMap_comp_face_succ k.castSucc)
      change F.P (n + 1) hn σ (prismTime k.succ (faceMap k.succ.castSucc t),
          degenMap k.succ (faceMap k.succ.castSucc t)) =
        F.P (n + 1) hn σ (prismTime k.castSucc (faceMap k.castSucc.succ t),
          degenMap k.castSucc (faceMap k.castSucc.succ t))
      have hidx : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hidx, ht, hd1, ← hidx, hd2]
    simp_rw [hmid]
    rw [h0, hlast, zero_add]
    set S := ∑ x : Fin (n + 1), G (x.castSucc, x.castSucc.succ)
    calc S + (S + φ σ) = (S + S) + φ σ := by rw [add_assoc]
      _ = 0 + φ σ := by rw [CharTwo.add_self_eq_zero]
      _ = φ σ := by rw [zero_add]
  change coboundary Z n (famPrismOp F n (by omega) φ) σ +
      famPrismOp F (n + 1) hn (coboundary Z (n + 1) φ) σ = φ σ
  rw [hδP, hPδ, hsplit, hOff_eq, hDiag_eq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- If `(Z, A)` admits a face-compatible simplex compression family up to dimension `N`,
then `RelSingCohomology Z A q` is subsingleton for all `1 ≤ q ≤ N`. -/
theorem subsingleton_relCohomology_of_simplexHomotopyFamily
    {Z : Type} [TopologicalSpace Z] {A : Set Z} {N : ℕ}
    (F : SimplexHomotopyFamily Z A N) (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    Subsingleton (RelSingCohomology Z A q) := by
  cases q with
  | zero => omega
  | succ n =>
    refine ⟨fun a b => ?_⟩
    have hzero : ∀ x : RelSingCohomology Z A (n + 1), x = 0 := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ z =>
        change Submodule.Quotient.mk z = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨famPrismOp F n (by omega) z.1.1, famPrismOp_mem_rel F n (by omega) z.1.2⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        have hcoc : coboundary Z (n + 1) z.1.1 = 0 := congrArg Subtype.val z.2
        have hhom := famPrism_homotopy_succ F n hqN z.1.1 z.1.2
        rw [hcoc, map_zero, add_zero] at hhom
        exact hhom
    rw [hzero a, hzero b]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
