import HopfInvariantOne.Impl.Cohomology.Excision.Defs

namespace HopfInvariantOne.Impl.Cohomology.Excision

open HopfInvariantOne.Specs.SingularCohomology
open CategoryTheory

/-! ### Basic Affine Simplex Identities -/

theorem affineSimplex_stdVertex (n : ℕ) :
    affineSimplex (stdVertex n) = ContinuousMap.id (StdSimplex n) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext j
  let j' : Fin (n + 1) := j
  change ∑ i : Fin (n + 1), t.1 i * (if j' = i then (1 : NNReal) else 0) = t.1 j'
  simp

private lemma toTop_map_apply_val {n m : ℕ}
    (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (t : StdSimplex n) (j : Fin (m + 1)) :
    ((SimplexCategory.toTop.map f) t).1 j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => f.toOrderHom k = j), t.1 k := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap]
  convert rfl

theorem affineSimplex_comp_toTop_map {n m p : ℕ}
    (v : Fin (m + 1) → StdSimplex p)
    (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    (affineSimplex v).comp (SimplexCategory.toTop.map f) =
      affineSimplex (fun k => v (f.toOrderHom k)) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext l
  change ∑ j : Fin (m + 1),
      ((SimplexCategory.toTop.map f) t).1 j * (v j).1 l =
    ∑ k : Fin (n + 1), t.1 k * (v (f.toOrderHom k)).1 l
  simp_rw [toTop_map_apply_val, Finset.sum_mul]
  have hrew : ∀ j : Fin (m + 1),
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => f.toOrderHom k = j),
        t.1 k * (v j).1 l) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => f.toOrderHom k = j),
        t.1 k * (v (f.toOrderHom k)).1 l := by
    intro j
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  simp_rw [hrew]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem toTop_map_comp_affineSimplex {n m p : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk p)
    (v : Fin (n + 1) → StdSimplex m) :
    (SimplexCategory.toTop.map f).comp (affineSimplex v) =
      affineSimplex (fun k => (SimplexCategory.toTop.map f) (v k)) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext l
  change ((SimplexCategory.toTop.map f) (affineSimplex v t)).1 l =
    ∑ k : Fin (n + 1), t.1 k * ((SimplexCategory.toTop.map f) (v k)).1 l
  simp_rw [toTop_map_apply_val]
  change ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => f.toOrderHom j = l),
      ∑ k : Fin (n + 1), t.1 k * (v k).1 j =
    ∑ k : Fin (n + 1), t.1 k *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => f.toOrderHom j = l), (v k).1 j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]

theorem affineSimplex_comp_faceMap {n m : ℕ}
    (v : Fin (n + 2) → StdSimplex m) (i : Fin (n + 2)) :
    (affineSimplex v).comp (faceMap i) =
      affineSimplex (fun j => v ((SimplexCategory.δ i).toOrderHom j)) :=
  affineSimplex_comp_toTop_map v (SimplexCategory.δ i)

theorem faceMap_comp_affineSimplex {n m : ℕ}
    (i : Fin (m + 2)) (v : Fin (n + 1) → StdSimplex m) :
    (faceMap i).comp (affineSimplex v) =
      affineSimplex (fun k => faceMap i (v k)) :=
  toTop_map_comp_affineSimplex (SimplexCategory.δ i) v

theorem faceMap_stdVertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    faceMap i (stdVertex n j) = stdVertex (n + 1) ((SimplexCategory.δ i).toOrderHom j) := by
  apply Subtype.ext
  funext l
  let l' : Fin (n + 2) := l
  change ((SimplexCategory.toTop.map (SimplexCategory.δ i)) (stdVertex n j)).1 l' =
    (stdVertex (n + 1) ((SimplexCategory.δ i).toOrderHom j)).1 l'
  rw [toTop_map_apply_val]
  change ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (SimplexCategory.δ i).toOrderHom k = l'),
      (if k = j then (1 : NNReal) else 0) =
    if l' = (SimplexCategory.δ i).toOrderHom j then 1 else 0
  by_cases h : l' = (SimplexCategory.δ i).toOrderHom j
  · subst h
    rw [if_pos rfl]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exfalso; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkj : k ≠ j := by
      intro heq; subst heq
      exact h (Finset.mem_filter.mp hk).2.symm
    simp [hkj]

/-! ### Affine Chains, Boundary, Cone, and Pushforward -/

abbrev AffineChain (m n : ℕ) : Type :=
  (Fin (n + 1) → StdSimplex m) →₀ ZMod 2

noncomputable def toSingChain {m n : ℕ} :
    AffineChain m n →ₗ[ZMod 2] SingChain (StdSimplex m) n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) affineSimplex

noncomputable def mapAffineFace {m n : ℕ} (i : Fin (m + 2)) :
    AffineChain m n →ₗ[ZMod 2] AffineChain (m + 1) n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => faceMap i (v j))

noncomputable def coneAffine {m n : ℕ} (b : StdSimplex m) :
    AffineChain m n →ₗ[ZMod 2] AffineChain m (n + 1) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun (v : Fin (n + 1) → StdSimplex m) => Fin.cons (α := fun _ => StdSimplex m) b v)

noncomputable def affineBoundary {m n : ℕ} :
    AffineChain m (n + 1) →ₗ[ZMod 2] AffineChain m n :=
  Finsupp.linearCombination (ZMod 2)
    (fun v : Fin (n + 2) → StdSimplex m =>
      ∑ i : Fin (n + 2), Finsupp.single (fun j => v ((SimplexCategory.δ i).toOrderHom j)) (1 : ZMod 2))

@[simp]
theorem toSingChain_single {m n : ℕ} (v : Fin (n + 1) → StdSimplex m) (r : ZMod 2) :
    toSingChain (Finsupp.single v r) = Finsupp.single (affineSimplex v) r := by
  simp [toSingChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp]
theorem mapAffineFace_single {m n : ℕ} (i : Fin (m + 2))
    (v : Fin (n + 1) → StdSimplex m) (r : ZMod 2) :
    mapAffineFace i (Finsupp.single v r) =
      Finsupp.single (fun j => faceMap i (v j)) r := by
  simp [mapAffineFace, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp]
theorem coneAffine_single {m n : ℕ} (b : StdSimplex m)
    (v : Fin (n + 1) → StdSimplex m) (r : ZMod 2) :
    coneAffine b (Finsupp.single v r) =
      Finsupp.single (Fin.cons (α := fun _ => StdSimplex m) b v) r := by
  simp [coneAffine, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp]
theorem affineBoundary_single {m n : ℕ} (v : Fin (n + 2) → StdSimplex m) :
    affineBoundary (Finsupp.single v 1) =
      ∑ i : Fin (n + 2),
        Finsupp.single (fun j => v ((SimplexCategory.δ i).toOrderHom j)) (1 : ZMod 2) := by
  simp [affineBoundary]

theorem toSingChain_mapAffineFace {m n : ℕ} (i : Fin (m + 2)) (c : AffineChain m n) :
    toSingChain (mapAffineFace i c) = mapChain (faceMap i) n (toSingChain c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle v r =>
      simp [faceMap_comp_affineSimplex]

theorem toSingChain_affineBoundary {m n : ℕ} (c : AffineChain m (n + 1)) :
    toSingChain (affineBoundary c) = boundary (StdSimplex m) n (toSingChain c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp [affineBoundary_single, boundary_single, map_sum, affineSimplex_comp_faceMap]

theorem mapAffineFace_affineBoundary {m n : ℕ} (i : Fin (m + 2)) (c : AffineChain m (n + 1)) :
    mapAffineFace i (affineBoundary c) = affineBoundary (mapAffineFace i c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp [affineBoundary_single, map_sum]

theorem sum_mapAffineFace_comp_zero {m n : ℕ} (c : AffineChain m n) :
    (∑ j : Fin (m + 3), mapAffineFace j (∑ i : Fin (m + 2), mapAffineFace i c)) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [h₁, h₂, add_zero]
  | hsingle v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1]
      simp only [map_smul, ← Finset.smul_sum]
      suffices h :
          (∑ j : Fin (m + 3), ∑ i : Fin (m + 2),
            Finsupp.single (fun k => faceMap j (faceMap i (v k))) (1 : ZMod 2)) = 0 by
        simpa [map_sum] using congrArg (r • ·) h
      have hsplit :
          (∑ j : Fin (m + 3), ∑ i : Fin (m + 2),
            Finsupp.single (fun k => faceMap j (faceMap i (v k))) (1 : ZMod 2)) =
          ∑ p : Fin (m + 3) × Fin (m + 2),
            Finsupp.single (fun k => ((faceMap p.1).comp (faceMap p.2)) (v k)) (1 : ZMod 2) := by
        rw [Fintype.sum_prod_type]; rfl
      rw [hsplit]
      let S₁ : Finset (Fin (m + 3) × Fin (m + 2)) :=
        Finset.univ.filter (fun p => p.2.1 < p.1.1)
      let S₂ : Finset (Fin (m + 3) × Fin (m + 2)) :=
        Finset.univ.filter (fun p => ¬ p.2.1 < p.1.1)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin (m + 3) × Fin (m + 2) => p.2.1 < p.1.1)]
      have heq :
          (∑ p ∈ S₁, Finsupp.single (fun k => ((faceMap p.1).comp (faceMap p.2)) (v k)) (1 : ZMod 2)) =
          (∑ p ∈ S₂, Finsupp.single (fun k => ((faceMap p.1).comp (faceMap p.2)) (v k)) (1 : ZMod 2)) := by
        refine Finset.sum_bij
          (fun p hp => (p.2.castSucc, p.1.pred (by
            intro h0
            have hlt := (Finset.mem_filter.mp hp).2
            rw [h0] at hlt; simp at hlt)))
          ?_ ?_ ?_ ?_
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Fin.coe_castSucc, Fin.coe_pred]; omega
        · intro p₁ hp₁ p₂ hp₂ heq_pair
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          rcases Prod.mk.inj heq_pair with ⟨ha, hb⟩
          ext
          · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by
              simpa [Fin.coe_pred] using congrArg Fin.val hb
            omega
          · simpa [Fin.coe_castSucc] using congrArg Fin.val ha
        · intro q hq
          have hge : q.1.1 ≤ q.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Fin.val_succ]; omega
          · ext <;> simp
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
          let j : Fin (m + 2) := p.1.pred hpne
          have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
          have hij : p.2 ≤ j := by show p.2.1 ≤ p.1.1 - 1; omega
          have hface := faceMap_comp_faceMap hij
          rw [hj] at hface
          rw [hface]
      rw [heq]
      ext w
      simp only [Finsupp.add_apply, Finsupp.zero_apply]
      exact CharTwo.add_self_eq_zero _

private lemma fin_cons_delta_zero {α : Type*} {n : ℕ} (b : α) (v : Fin (n + 1) → α) :
    (fun j : Fin (n + 1) =>
      Fin.cons (α := fun _ => α) b v ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom j)) = v := by
  funext j
  change Fin.cons (α := fun _ => α) b v (Fin.succ j) = v j
  simp

private lemma fin_cons_delta_succ {α : Type*} {n : ℕ} (b : α) (v : Fin (n + 2) → α)
    (i : Fin (n + 2)) :
    (fun j : Fin (n + 2) =>
      Fin.cons (α := fun _ => α) b v ((SimplexCategory.δ i.succ).toOrderHom j)) =
      Fin.cons (α := fun _ => α) b (fun k : Fin (n + 1) => v ((SimplexCategory.δ i).toOrderHom k)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · change Fin.cons (α := fun _ => α) b v (Fin.succAbove i.succ 0) = b
    have h0 : Fin.succAbove i.succ (0 : Fin (n + 2)) = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.succ_pos i
    rw [h0]
    simp
  · intro k
    change Fin.cons (α := fun _ => α) b v (Fin.succAbove i.succ k.succ) = v (Fin.succAbove i k)
    have hss : Fin.succAbove i.succ k.succ = (Fin.succAbove i k).succ := by
      by_cases h : k.castSucc < i
      · have h' : k.succ.castSucc < i.succ := by
          change k.1 + 1 < i.1 + 1; exact Nat.add_lt_add_right h 1
        rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
        rfl
      · have hle : i ≤ k.castSucc := le_of_not_lt h
        have hle' : i.succ ≤ k.succ.castSucc := by
          change i.1 + 1 ≤ k.1 + 1; exact Nat.add_le_add_right hle 1
        rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
    rw [hss]
    simp

theorem affineBoundary_coneAffine_zero {m : ℕ} (b : StdSimplex m) (c : AffineChain m 0) :
    affineBoundary (coneAffine b c) =
      c + (c.sum (fun _ r => r)) • Finsupp.single (fun _ : Fin 1 => b) (1 : ZMod 2) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        add_smul]
      abel
  | hsingle v r =>
      rw [Finsupp.sum_single_index rfl]
      have h1 : Finsupp.single v r = r • Finsupp.single v (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, ← smul_add]
      congr 1
      rw [coneAffine_single, affineBoundary_single, Fin.sum_univ_two]
      have h0 : (fun j : Fin 1 =>
          Fin.cons (α := fun _ => StdSimplex m) b v ((SimplexCategory.δ (0 : Fin 2)).toOrderHom j)) = v :=
        fin_cons_delta_zero b v
      have h1' : (fun j : Fin 1 =>
          Fin.cons (α := fun _ => StdSimplex m) b v ((SimplexCategory.δ (1 : Fin 2)).toOrderHom j)) =
          (fun _ : Fin 1 => b) := by
        funext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change Fin.cons (α := fun _ => StdSimplex m) b v (Fin.succAbove 1 0) = b
        simp
      erw [h0, h1']

theorem affineBoundary_coneAffine {m n : ℕ} (b : StdSimplex m) (c : AffineChain m (n + 1)) :
    affineBoundary (coneAffine b c) = c + coneAffine b (affineBoundary c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      abel
  | hsingle v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, map_smul, ← smul_add]
      congr 1
      rw [coneAffine_single, affineBoundary_single, Fin.sum_univ_succ]
      have h0 := fin_cons_delta_zero b v
      erw [h0]
      congr 1
      rw [affineBoundary_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coneAffine_single]
      erw [fin_cons_delta_succ]
      rfl

/-! ### Chain Map Property for `barySubdiv` -/

theorem barySubdivVertices_succ (n : ℕ) :
    barySubdivVertices (n + 1) =
      coneAffine (barycenter (n + 1))
        (∑ i : Fin (n + 2), mapAffineFace i (barySubdivVertices n)) := by
  simp only [barySubdivVertices, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Finsupp.mapDomain
      (fun v : Fin (n + 1) → StdSimplex n =>
        Fin.cons (α := fun _ => StdSimplex (n + 1)) (barycenter (n + 1)) (fun j => faceMap i (v j)))
      (barySubdivVertices n) =
    Finsupp.mapDomain (Fin.cons (α := fun _ => StdSimplex (n + 1)) (barycenter (n + 1)))
      (Finsupp.mapDomain (fun (v : Fin (n + 1) → StdSimplex n) j => faceMap i (v j))
        (barySubdivVertices n))
  rw [← Finsupp.mapDomain_comp]
  rfl

theorem affineBoundary_barySubdivVertices (n : ℕ) :
    affineBoundary (barySubdivVertices (n + 1)) =
      ∑ i : Fin (n + 2), mapAffineFace i (barySubdivVertices n) := by
  induction n with
  | zero =>
      rw [barySubdivVertices_succ, affineBoundary_coneAffine_zero]
      have hsum :
          (∑ i : Fin 2, mapAffineFace i (barySubdivVertices 0)).sum (fun _ r => r) = 0 := by
        rw [Fin.sum_univ_two]
        simp only [barySubdivVertices, mapAffineFace_single]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        exact CharTwo.add_self_eq_zero 1
      rw [hsum, zero_smul, add_zero]
  | succ n ih =>
      rw [barySubdivVertices_succ, affineBoundary_coneAffine]
      have hbd :
          affineBoundary (∑ i : Fin (n + 3), mapAffineFace i (barySubdivVertices (n + 1))) = 0 := by
        rw [map_sum]
        have hstep : ∀ i : Fin (n + 3),
            affineBoundary (mapAffineFace i (barySubdivVertices (n + 1))) =
              mapAffineFace i (∑ j : Fin (n + 2), mapAffineFace j (barySubdivVertices n)) := by
          intro i
          rw [← mapAffineFace_affineBoundary, ih]
        simp_rw [hstep]
        exact sum_mapAffineFace_comp_zero (barySubdivVertices n)
      rw [hbd, map_zero, add_zero]

theorem boundary_barySubdiv (n : ℕ) :
    boundary (StdSimplex (n + 1)) n (barySubdiv (n + 1)) =
      ∑ i : Fin (n + 2), mapChain (faceMap i) n (barySubdiv n) := by
  have hdef : ∀ k : ℕ, barySubdiv k = toSingChain (barySubdivVertices k) := fun _ => rfl
  rw [hdef (n + 1), ← toSingChain_affineBoundary, affineBoundary_barySubdivVertices, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toSingChain_mapAffineFace, hdef n]

/-! ### Universal Chain Homotopy `T` between `id` and `barySubdiv` -/

noncomputable def baryHomotopyVertices : ∀ n : ℕ, AffineChain n (n + 1)
  | 0 => 0
  | n + 1 =>
      coneAffine (barycenter (n + 1))
        (Finsupp.single (stdVertex (n + 1)) 1 +
          ∑ i : Fin (n + 2), mapAffineFace i (baryHomotopyVertices n))

noncomputable def baryHomotopy (n : ℕ) : SingChain (StdSimplex n) (n + 1) :=
  toSingChain (baryHomotopyVertices n)

private lemma affineBoundary_stdVertex (n : ℕ) :
    affineBoundary (Finsupp.single (stdVertex (n + 1)) (1 : ZMod 2)) =
      ∑ i : Fin (n + 2), mapAffineFace i (Finsupp.single (stdVertex n) (1 : ZMod 2)) := by
  rw [affineBoundary_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapAffineFace_single]
  congr 1
  funext j
  exact (faceMap_stdVertex i j).symm

theorem affineBoundary_baryHomotopyVertices_zero :
    affineBoundary (baryHomotopyVertices 0) =
      Finsupp.single (stdVertex 0) 1 + barySubdivVertices 0 := by
  simp only [baryHomotopyVertices, map_zero, barySubdivVertices]
  ext v
  simp only [Finsupp.zero_apply, Finsupp.add_apply]
  exact (CharTwo.add_self_eq_zero _).symm

theorem affineBoundary_baryHomotopyVertices_succ (n : ℕ) :
    affineBoundary (baryHomotopyVertices (n + 1)) +
      ∑ i : Fin (n + 2), mapAffineFace i (baryHomotopyVertices n) =
      Finsupp.single (stdVertex (n + 1)) 1 + barySubdivVertices (n + 1) := by
  induction n with
  | zero =>
      change affineBoundary
          (coneAffine (barycenter 1)
            (Finsupp.single (stdVertex 1) 1 +
              ∑ i : Fin 2, mapAffineFace i (baryHomotopyVertices 0))) +
          ∑ i : Fin 2, mapAffineFace i (baryHomotopyVertices 0) =
        Finsupp.single (stdVertex 1) 1 + barySubdivVertices 1
      simp only [baryHomotopyVertices, map_zero, Finset.sum_const_zero, add_zero]
      rw [affineBoundary_coneAffine, affineBoundary_stdVertex, barySubdivVertices_succ]
      rfl
  | succ n ih =>
      let prevSum : AffineChain (n + 2) (n + 2) :=
        ∑ i : Fin (n + 3), mapAffineFace i (baryHomotopyVertices (n + 1))
      change affineBoundary
          (coneAffine (barycenter (n + 2)) (Finsupp.single (stdVertex (n + 2)) 1 + prevSum)) +
          prevSum =
        Finsupp.single (stdVertex (n + 2)) 1 + barySubdivVertices (n + 2)
      rw [affineBoundary_coneAffine]
      have hbd_prev :
          affineBoundary prevSum =
            ∑ i : Fin (n + 3), mapAffineFace i
              (Finsupp.single (stdVertex (n + 1)) 1 + barySubdivVertices (n + 1)) := by
        dsimp only [prevSum]
        rw [map_sum]
        have hstep : ∀ i : Fin (n + 3),
            affineBoundary (mapAffineFace i (baryHomotopyVertices (n + 1))) +
              mapAffineFace i (∑ j : Fin (n + 2), mapAffineFace j (baryHomotopyVertices n)) =
            mapAffineFace i
              (Finsupp.single (stdVertex (n + 1)) 1 + barySubdivVertices (n + 1)) := by
          intro i
          rw [← mapAffineFace_affineBoundary, ← map_add, ih]
        have hsum_eq :
            (∑ i : Fin (n + 3), affineBoundary (mapAffineFace i (baryHomotopyVertices (n + 1)))) +
              (∑ i : Fin (n + 3),
                mapAffineFace i (∑ j : Fin (n + 2), mapAffineFace j (baryHomotopyVertices n))) =
            ∑ i : Fin (n + 3), mapAffineFace i
              (Finsupp.single (stdVertex (n + 1)) 1 + barySubdivVertices (n + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => hstep i
        rw [sum_mapAffineFace_comp_zero, add_zero] at hsum_eq
        exact hsum_eq
      have hbd_c :
          affineBoundary (Finsupp.single (stdVertex (n + 2)) 1 + prevSum) =
            ∑ i : Fin (n + 3), mapAffineFace i (barySubdivVertices (n + 1)) := by
        rw [map_add, affineBoundary_stdVertex, hbd_prev]
        simp only [map_add, Finset.sum_add_distrib]
        ext v
        simp only [Finsupp.add_apply]
        have hself :
            (∑ i : Fin (n + 3), mapAffineFace i (Finsupp.single (stdVertex (n + 1)) 1)) v +
            (∑ i : Fin (n + 3), mapAffineFace i (Finsupp.single (stdVertex (n + 1)) 1)) v = 0 :=
          CharTwo.add_self_eq_zero _
        calc _ = ((∑ i : Fin (n + 3), mapAffineFace i (Finsupp.single (stdVertex (n + 1)) 1)) v +
                  (∑ i : Fin (n + 3), mapAffineFace i (Finsupp.single (stdVertex (n + 1)) 1)) v) +
                  (∑ i : Fin (n + 3), mapAffineFace i (barySubdivVertices (n + 1))) v := by abel
          _ = (∑ i : Fin (n + 3), mapAffineFace i (barySubdivVertices (n + 1))) v := by
                rw [hself, zero_add]
      rw [hbd_c, ← barySubdivVertices_succ]
      ext v
      simp only [Finsupp.add_apply]
      have hself : prevSum v + prevSum v = 0 := CharTwo.add_self_eq_zero _
      calc _ = (Finsupp.single (stdVertex (n + 2)) (1 : ZMod 2)) v +
                (barySubdivVertices (n + 2)) v + (prevSum v + prevSum v) := by abel
        _ = (Finsupp.single (stdVertex (n + 2)) (1 : ZMod 2)) v +
              (barySubdivVertices (n + 2)) v := by rw [hself, add_zero]

theorem boundary_baryHomotopy_zero :
    boundary (StdSimplex 0) 0 (baryHomotopy 0) =
      Finsupp.single (ContinuousMap.id (StdSimplex 0)) 1 + barySubdiv 0 := by
  have h := congrArg toSingChain affineBoundary_baryHomotopyVertices_zero
  simpa [baryHomotopy, barySubdiv, toSingChain_affineBoundary, affineSimplex_stdVertex] using h

theorem boundary_baryHomotopy_succ (n : ℕ) :
    boundary (StdSimplex (n + 1)) (n + 1) (baryHomotopy (n + 1)) +
      ∑ i : Fin (n + 2), mapChain (faceMap i) (n + 1) (baryHomotopy n) =
      Finsupp.single (ContinuousMap.id (StdSimplex (n + 1))) 1 + barySubdiv (n + 1) := by
  have h := congrArg toSingChain (affineBoundary_baryHomotopyVertices_succ n)
  simpa [baryHomotopy, barySubdiv, toSingChain_affineBoundary, toSingChain_mapAffineFace,
    affineSimplex_stdVertex, map_sum] using h

end HopfInvariantOne.Impl.Cohomology.Excision
