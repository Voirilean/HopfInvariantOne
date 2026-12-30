import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Chain

/-!
# Affine Cone Operator on `StdSimplex p × StdSimplex q`

Constructs the contracting chain homotopy `coneOp b k` on `SingChain (StdSimplex p × StdSimplex q)`
used for the acyclic-models Eilenberg–Zilber construction.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology

/-- Vertex `0` of `StdSimplex p`. -/
def vtx0 (p : ℕ) : StdSimplex p :=
  ⟨fun i : Fin (p + 1) => if i = 0 then 1 else 0, by
    change ∑ i : Fin (p + 1), (if i = 0 then (1 : NNReal) else 0) = 1
    simp⟩

/-- Sum of all coordinates of `t : StdSimplex (k + 1)` except `t₀`. -/
def coneTail {k : ℕ} (t : StdSimplex (k + 1)) : NNReal :=
  ∑ i : Fin (k + 1), t.1 i.succ

lemma coneTail_continuous (k : ℕ) : Continuous (coneTail (k := k)) :=
  continuous_finset_sum _ fun i _ =>
    (continuous_apply (i.succ : Fin (k + 2))).comp continuous_subtype_val

lemma coneHead_add_coneTail {k : ℕ} (t : StdSimplex (k + 1)) :
    t.1 (0 : Fin (k + 2)) + coneTail t = 1 := by
  have h : ∑ i : Fin (k + 2), t.1 i = 1 := t.2
  rw [Fin.sum_univ_succ] at h
  exact h

/-- Normalized tail projection `StdSimplex (k + 1) → StdSimplex k` when `coneTail t ≠ 0`. -/
noncomputable def coneProj {k : ℕ} (t : StdSimplex (k + 1)) (ht : coneTail t ≠ 0) : StdSimplex k :=
  ⟨fun i : Fin (k + 1) => t.1 i.succ / coneTail t, by
    change ∑ i : Fin (k + 1), t.1 i.succ / coneTail t = 1
    rw [← Finset.sum_div]
    exact div_self ht⟩

lemma stdSimplex_coord_le_one {p : ℕ} (x : StdSimplex p) (j : Fin (p + 1)) : x.1 j ≤ 1 := by
  calc x.1 j ≤ ∑ i : Fin (p + 1), x.1 i :=
        Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ j)
    _ = 1 := x.2

/-- Underlying function of the affine cone of `σ : Δ^k → Δ^p` with apex `b : Δ^p`. -/
noncomputable def coneSimplex1Fun {p k : ℕ} (b : StdSimplex p)
    (σ : SingSimplex (StdSimplex p) k) (t : StdSimplex (k + 1)) : StdSimplex p :=
  ⟨fun j : Fin (p + 1) =>
    t.1 (0 : Fin (k + 2)) * b.1 j +
      if h : coneTail t = 0 then 0 else coneTail t * (σ (coneProj t h)).1 j, by
    change ∑ j : Fin (p + 1), _ = 1
    have hb : ∑ j : Fin (p + 1), b.1 j = 1 := b.2
    by_cases h : coneTail t = 0
    · simp only [h, ↓reduceDIte, add_zero, ← Finset.mul_sum, hb, mul_one]
      have h0 := coneHead_add_coneTail t
      rw [h, add_zero] at h0
      exact h0
    · have hσ : ∑ j : Fin (p + 1), (σ (coneProj t h)).1 j = 1 := (σ (coneProj t h)).2
      simp only [h, ↓reduceDIte, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hσ, mul_one]
      exact coneHead_add_coneTail t⟩

lemma coneSimplex1Fun_continuous {p k : ℕ} (b : StdSimplex p)
    (σ : SingSimplex (StdSimplex p) k) : Continuous (coneSimplex1Fun b σ) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply Continuous.add
  · exact ((continuous_apply (0 : Fin (k + 2))).comp continuous_subtype_val).mul continuous_const
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : coneTail t = 0
    · change Filter.Tendsto
        (fun t' => if h : coneTail t' = 0 then (0 : NNReal)
          else coneTail t' * (σ (coneProj t' h)).1 j)
        (nhds t) (nhds (if h : coneTail t = 0 then 0 else coneTail t * (σ (coneProj t h)).1 j))
      simp only [ht, ↓reduceDIte]
      have htail : Filter.Tendsto (coneTail (k := k)) (nhds t) (nhds 0) := by
        rw [← ht]
        exact (coneTail_continuous k).continuousAt
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
        (fun _ => zero_le _) (fun t' => ?_)
      by_cases ht' : coneTail t' = 0
      · simp [ht']
      · simp only [ht', ↓reduceDIte]
        calc coneTail t' * (σ (coneProj t' ht')).1 j
            ≤ coneTail t' * 1 := mul_le_mul_of_nonneg_left (stdSimplex_coord_le_one _ j) (zero_le _)
          _ = coneTail t' := mul_one _
    · let projAux : StdSimplex (k + 1) → StdSimplex k :=
        fun t' => if h : coneTail t' = 0 then vtx0 k else coneProj t' h
      have hopen : IsOpen {t' : StdSimplex (k + 1) | coneTail t' ≠ 0} :=
        isOpen_ne.preimage (coneTail_continuous k)
      have hmem : {t' : StdSimplex (k + 1) | coneTail t' ≠ 0} ∈ nhds t :=
        hopen.mem_nhds ht
      have hproj : ContinuousAt projAux t := by
        have hraw : ContinuousAt (fun t' : StdSimplex (k + 1) =>
            fun i : Fin (k + 1) => t'.1 i.succ / coneTail t') t := by
          rw [continuousAt_pi]
          intro i
          exact (((continuous_apply (i.succ : Fin (k + 2))).comp continuous_subtype_val).continuousAt).div
            (coneTail_continuous k).continuousAt ht
        have hcoe : ContinuousAt (fun t' => (projAux t').1) t := by
          refine hraw.congr ?_
          filter_upwards [hmem] with t' ht'
          funext i
          simp [projAux, ht', coneProj]
        change Filter.Tendsto projAux (nhds t) (nhds (projAux t))
        rw [show nhds (projAux t) = Filter.comap Subtype.val (nhds (projAux t).1) from
          nhds_induced Subtype.val (projAux t), Filter.tendsto_comap_iff]
        exact hcoe
      have hcont : ContinuousAt (fun t' => coneTail t' * (σ (projAux t')).1 j) t := by
        have h1 : ContinuousAt (fun t' => (σ (projAux t')).1 j) t :=
          ((continuous_apply j).comp (continuous_subtype_val.comp σ.continuous)).continuousAt.comp hproj
        exact (coneTail_continuous k).continuousAt.mul h1
      refine hcont.congr ?_
      filter_upwards [hmem] with t' ht'
      simp [projAux, ht']

/-- Affine cone simplex `coneSimplex1 b σ : Δ^{k+1} → Δ^p`. -/
noncomputable def coneSimplex1 {p k : ℕ} (b : StdSimplex p)
    (σ : SingSimplex (StdSimplex p) k) : SingSimplex (StdSimplex p) (k + 1) :=
  ⟨coneSimplex1Fun b σ, coneSimplex1Fun_continuous b σ⟩

lemma faceMap_apply_coord {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex k) (j : Fin (k + 2)) :
    (faceMap i t).1 j = ∑ a : Fin (k + 1), if i.succAbove a = j then t.1 a else 0 := by
  simp [faceMap, SimplexCategory.toTop, SimplexCategory.toTopMap, SimplexCategory.δ,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  congr 1

lemma faceMap_zero_coord0 {k : ℕ} (t : StdSimplex k) :
    (faceMap (0 : Fin (k + 2)) t).1 (0 : Fin (k + 2)) = 0 := by
  rw [faceMap_apply_coord]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [Fin.succAbove_zero, Fin.succ_ne_zero]

lemma faceMap_zero_coord_succ {k : ℕ} (t : StdSimplex k) (b : Fin (k + 1)) :
    (faceMap (0 : Fin (k + 2)) t).1 b.succ = t.1 b := by
  rw [faceMap_apply_coord]
  simp [Fin.succAbove_zero, Fin.succ_inj]

lemma coneSimplex1_face0 {p k : ℕ} (b : StdSimplex p) (σ : SingSimplex (StdSimplex p) k) :
    (coneSimplex1 b σ).comp (faceMap 0) = σ := by
  refine ContinuousMap.ext fun t => Subtype.ext <| funext fun j => ?_
  change (faceMap (0 : Fin (k + 2)) t).1 (0 : Fin (k + 2)) * b.1 j +
      (if h : coneTail (faceMap 0 t) = 0 then 0
        else coneTail (faceMap 0 t) * (σ (coneProj (faceMap 0 t) h)).1 j) = (σ t).1 j
  have htail : coneTail (faceMap 0 t) = 1 := by
    simp only [coneTail, faceMap_zero_coord_succ]
    exact t.2
  have hne : coneTail (faceMap 0 t) ≠ 0 := by rw [htail]; exact one_ne_zero
  have hproj : coneProj (faceMap 0 t) hne = t := by
    ext a
    simp [coneProj, faceMap_zero_coord_succ, htail]
  simp [faceMap_zero_coord0, hne, htail, hproj]

lemma coneSimplex1_zero_face1 {p : ℕ} (b : StdSimplex p) (σ : SingSimplex (StdSimplex p) 0) :
    (coneSimplex1 b σ).comp (faceMap (1 : Fin 2)) = ContinuousMap.const (StdSimplex 0) b := by
  refine ContinuousMap.ext fun t => Subtype.ext <| funext fun j => ?_
  change (faceMap (1 : Fin 2) t).1 (0 : Fin 2) * b.1 j +
      (if h : coneTail (faceMap (1 : Fin 2) t) = 0 then 0
        else coneTail (faceMap (1 : Fin 2) t) * (σ (coneProj (faceMap (1 : Fin 2) t) h)).1 j) = b.1 j
  have ht0 : t.1 (0 : Fin 1) = 1 := by
    have h : ∑ i : Fin 1, t.1 i = 1 := t.2
    simpa [Fin.sum_univ_one] using h
  have h0 : (faceMap (1 : Fin 2) t).1 (0 : Fin 2) = 1 := by
    rw [faceMap_apply_coord, Fin.sum_univ_one]
    simp [Fin.succAbove, ht0]
  have htail : coneTail (faceMap (1 : Fin 2) t) = 0 := by
    rw [coneTail, Fin.sum_univ_one, faceMap_apply_coord, Fin.sum_univ_one]
    simp [Fin.succAbove]
  simp [h0, htail]

lemma succAbove_succ_succ_eq {m : ℕ} (i : Fin (m + 2)) (a : Fin (m + 1)) :
    i.succ.succAbove a.succ = (i.succAbove a).succ := by
  simp only [Fin.succAbove]
  by_cases h : a.castSucc < i
  · have h' : a.succ.castSucc < i.succ := by
      rw [Fin.lt_def] at h ⊢; simp at h ⊢; omega
    simp [h, h', Fin.ext_iff]
  · have h' : ¬ a.succ.castSucc < i.succ := by
      rw [Fin.lt_def] at h ⊢; simp at h ⊢; omega
    simp [h, h', Fin.ext_iff]

lemma faceMap_succ_coord0 {m : ℕ} (i : Fin (m + 2)) (t : StdSimplex (m + 1)) :
    (faceMap i.succ t).1 (0 : Fin (m + 3)) = t.1 (0 : Fin (m + 2)) := by
  rw [faceMap_apply_coord, Fin.sum_univ_succ]
  have h0 : i.succ.succAbove (0 : Fin (m + 2)) = (0 : Fin (m + 3)) := by
    simp [Fin.succAbove, Fin.lt_def]
  have hs : ∀ a : Fin (m + 1), i.succ.succAbove a.succ ≠ (0 : Fin (m + 3)) := by
    intro a; rw [succAbove_succ_succ_eq]; exact Fin.succ_ne_zero _
  simp [h0, hs, Fin.succ_ne_zero]

lemma faceMap_succ_coord_succ {m : ℕ} (i : Fin (m + 2)) (t : StdSimplex (m + 1))
    (c : Fin (m + 2)) :
    (faceMap i.succ t).1 c.succ =
      ∑ a : Fin (m + 1), if i.succAbove a = c then t.1 a.succ else 0 := by
  rw [faceMap_apply_coord, Fin.sum_univ_succ]
  have h0 : i.succ.succAbove (0 : Fin (m + 2)) ≠ c.succ := by
    have h0' : i.succ.succAbove (0 : Fin (m + 2)) = (0 : Fin (m + 3)) := by
      simp [Fin.succAbove, Fin.lt_def]
    rw [h0']; exact (Fin.succ_ne_zero c).symm
  simp [h0, succAbove_succ_succ_eq, Fin.succ_inj, (Fin.succ_ne_zero c).symm]

lemma coneTail_faceMap_succ {m : ℕ} (i : Fin (m + 2)) (t : StdSimplex (m + 1)) :
    coneTail (faceMap i.succ t) = coneTail t := by
  simp only [coneTail, faceMap_succ_coord_succ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

lemma coneSimplex1_succ_face_succ {p m : ℕ} (b : StdSimplex p)
    (σ : SingSimplex (StdSimplex p) (m + 1)) (i : Fin (m + 2)) :
    (coneSimplex1 b σ).comp (faceMap i.succ) = coneSimplex1 b (σ.comp (faceMap i)) := by
  refine ContinuousMap.ext fun t => Subtype.ext <| funext fun j => ?_
  change (faceMap i.succ t).1 (0 : Fin (m + 3)) * b.1 j +
      (if h : coneTail (faceMap i.succ t) = 0 then 0
        else coneTail (faceMap i.succ t) * (σ (coneProj (faceMap i.succ t) h)).1 j) =
    t.1 (0 : Fin (m + 2)) * b.1 j +
      if h : coneTail t = 0 then 0
        else coneTail t * (σ (faceMap i (coneProj t h))).1 j
  rw [faceMap_succ_coord0]
  by_cases ht : coneTail t = 0
  · have ht' : coneTail (faceMap i.succ t) = 0 := by rw [coneTail_faceMap_succ, ht]
    simp [ht, ht']
  · have ht' : coneTail (faceMap i.succ t) ≠ 0 := by rwa [coneTail_faceMap_succ]
    simp only [ht, ht', ↓reduceDIte, coneTail_faceMap_succ]
    have hproj : coneProj (faceMap i.succ t) ht' = faceMap i (coneProj t ht) := by
      refine Subtype.ext <| funext fun c => ?_
      change (faceMap i.succ t).1 c.succ / coneTail (faceMap i.succ t) = (faceMap i (coneProj t ht)).1 c
      rw [faceMap_succ_coord_succ, coneTail_faceMap_succ, faceMap_apply_coord, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp [coneProj]
    rw [hproj]

/-! ### Product cone operator on `StdSimplex p × StdSimplex q` -/

/-- Affine cone simplex on `StdSimplex p × StdSimplex q` with apex `b`. -/
noncomputable def coneSimplex {p q k : ℕ} (b : StdSimplex p × StdSimplex q)
    (σ : SingSimplex (StdSimplex p × StdSimplex q) k) :
    SingSimplex (StdSimplex p × StdSimplex q) (k + 1) :=
  ContinuousMap.prodMk
    (coneSimplex1 b.1 (ContinuousMap.fst.comp σ))
    (coneSimplex1 b.2 (ContinuousMap.snd.comp σ))

lemma coneSimplex_face0 {p q k : ℕ} (b : StdSimplex p × StdSimplex q)
    (σ : SingSimplex (StdSimplex p × StdSimplex q) k) :
    (coneSimplex b σ).comp (faceMap 0) = σ :=
  ContinuousMap.ext fun t => Prod.ext
    (ContinuousMap.congr_fun (coneSimplex1_face0 b.1 (ContinuousMap.fst.comp σ)) t)
    (ContinuousMap.congr_fun (coneSimplex1_face0 b.2 (ContinuousMap.snd.comp σ)) t)

lemma coneSimplex_zero_face1 {p q : ℕ} (b : StdSimplex p × StdSimplex q)
    (σ : SingSimplex (StdSimplex p × StdSimplex q) 0) :
    (coneSimplex b σ).comp (faceMap (1 : Fin 2)) =
      ContinuousMap.const (StdSimplex 0) b :=
  ContinuousMap.ext fun t => Prod.ext
    (ContinuousMap.congr_fun (coneSimplex1_zero_face1 b.1 (ContinuousMap.fst.comp σ)) t)
    (ContinuousMap.congr_fun (coneSimplex1_zero_face1 b.2 (ContinuousMap.snd.comp σ)) t)

lemma coneSimplex_succ_face_succ {p q m : ℕ} (b : StdSimplex p × StdSimplex q)
    (σ : SingSimplex (StdSimplex p × StdSimplex q) (m + 1)) (i : Fin (m + 2)) :
    (coneSimplex b σ).comp (faceMap i.succ) = coneSimplex b (σ.comp (faceMap i)) :=
  ContinuousMap.ext fun t => Prod.ext
    (ContinuousMap.congr_fun (coneSimplex1_succ_face_succ b.1 (ContinuousMap.fst.comp σ) i) t)
    (ContinuousMap.congr_fun (coneSimplex1_succ_face_succ b.2 (ContinuousMap.snd.comp σ) i) t)

/-- Linear cone operator `coneOp b k : C_k(Δ^p × Δ^q) → C_{k+1}(Δ^p × Δ^q)`. -/
noncomputable def coneOp {p q : ℕ} (b : StdSimplex p × StdSimplex q) (k : ℕ) :
    SingChain (StdSimplex p × StdSimplex q) k →ₗ[ZMod 2]
      SingChain (StdSimplex p × StdSimplex q) (k + 1) :=
  Finsupp.linearCombination (ZMod 2) fun σ => Finsupp.single (coneSimplex b σ) (1 : ZMod 2)

lemma boundary_coneOp_zero {p q : ℕ} (b : StdSimplex p × StdSimplex q)
    (c : SingChain (StdSimplex p × StdSimplex q) 0) :
    boundary (StdSimplex p × StdSimplex q) 0 (coneOp b 0 c) =
      c + (aug _ c) • Finsupp.single (ContinuousMap.const (StdSimplex 0) b) 1 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy, add_smul]; abel
  | hsingle σ r =>
    rw [← Finsupp.smul_single_one σ r]
    simp only [map_smul, smul_eq_mul, mul_smul, ← smul_add]
    congr 1
    simp only [coneOp, Finsupp.linearCombination_single, one_smul, boundary_single,
      aug_single]
    rw [Fin.sum_univ_two]
    simp [coneSimplex_face0, coneSimplex_zero_face1]

lemma boundary_coneOp_succ {p q m : ℕ} (b : StdSimplex p × StdSimplex q)
    (c : SingChain (StdSimplex p × StdSimplex q) (m + 1)) :
    boundary (StdSimplex p × StdSimplex q) (m + 1) (coneOp b (m + 1) c) =
      c + coneOp b m (boundary (StdSimplex p × StdSimplex q) m c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]; abel
  | hsingle σ r =>
    rw [← Finsupp.smul_single_one σ r]
    simp only [map_smul, ← smul_add]
    congr 1
    rw [coneOp, Finsupp.linearCombination_single, one_smul, boundary_single, Fin.sum_univ_succ,
      coneSimplex_face0]
    simp only [coneSimplex_succ_face_succ, boundary_single, coneOp, map_sum,
      Finsupp.linearCombination_single, one_smul]

/-- Default basepoint `(vtx0 p, vtx0 q)` in `StdSimplex p × StdSimplex q`. -/
def prodBasepoint (p q : ℕ) : StdSimplex p × StdSimplex q := (vtx0 p, vtx0 q)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ
