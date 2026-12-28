import HopfInvariantOne.Impl.Cohomology.Excision.Algebra
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic

namespace HopfInvariantOne.Impl.Cohomology.Excision

open HopfInvariantOne.Specs.SingularCohomology

/-! ### Composition of Affine Simplices -/

theorem affineSimplex_comp_affineSimplex {n m p : ℕ}
    (w : Fin (m + 1) → StdSimplex p) (v : Fin (n + 1) → StdSimplex m) :
    (affineSimplex w).comp (affineSimplex v) =
      affineSimplex (fun j => affineSimplex w (v j)) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext l
  change ∑ k : Fin (m + 1), (∑ j : Fin (n + 1), t.1 j * (v j).1 k) * (w k).1 l =
    ∑ j : Fin (n + 1), t.1 j * (∑ k : Fin (m + 1), (v j).1 k * (w k).1 l)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-! ### Coordinate-wise Sup-Metric Bounds on `StdSimplex m` -/

private lemma dist_le_iff_coord {m : ℕ} {x y : StdSimplex m} {d : ℝ} (hd : 0 ≤ d) :
    dist x y ≤ d ↔ ∀ l : Fin (m + 1), |(x.1 l : ℝ) - (y.1 l : ℝ)| ≤ d := by
  change dist x.1 y.1 ≤ d ↔ _
  rw [dist_pi_le_iff hd]
  refine ⟨fun h l => ?_, fun h l => ?_⟩
  · simpa [NNReal.dist_eq] using h l
  · simpa [NNReal.dist_eq] using h l

private lemma coord_sum_one {n : ℕ} (t : StdSimplex n) :
    ∑ i : Fin (n + 1), (t.1 i : ℝ) = 1 := by
  have h : ∑ i : Fin (n + 1), t.1 i = 1 := t.2
  exact_mod_cast h

theorem dist_affineSimplex_le {n m : ℕ} (v : Fin (n + 1) → StdSimplex m)
    {d : ℝ} (hd : 0 ≤ d) (hv : ∀ a b : Fin (n + 1), dist (v a) (v b) ≤ d)
    (t s : StdSimplex n) :
    dist (affineSimplex v t) (affineSimplex v s) ≤ d := by
  rw [dist_le_iff_coord hd]
  intro l
  have ht := coord_sum_one t
  have hs := coord_sum_one s
  have hdiff :
      ((affineSimplex v t).1 l : ℝ) - ((affineSimplex v s).1 l : ℝ) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (t.1 i : ℝ) * (s.1 j : ℝ) * (((v i).1 l : ℝ) - ((v j).1 l : ℝ)) := by
    have hL : ((affineSimplex v t).1 l : ℝ) =
        ∑ i : Fin (n + 1), (t.1 i : ℝ) * ((v i).1 l : ℝ) := by
      change ((∑ i : Fin (n + 1), t.1 i * (v i).1 l : NNReal) : ℝ) = _
      push_cast; rfl
    have hR : ((affineSimplex v s).1 l : ℝ) =
        ∑ j : Fin (n + 1), (s.1 j : ℝ) * ((v j).1 l : ℝ) := by
      change ((∑ j : Fin (n + 1), s.1 j * (v j).1 l : NNReal) : ℝ) = _
      push_cast; rfl
    rw [hL, hR]
    have h1 : (∑ i : Fin (n + 1), (t.1 i : ℝ) * ((v i).1 l : ℝ)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t.1 i : ℝ) * (s.1 j : ℝ) * ((v i).1 l : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (t.1 i : ℝ) * ((v i).1 l : ℝ)
          = (t.1 i : ℝ) * ((v i).1 l : ℝ) * (∑ j : Fin (n + 1), (s.1 j : ℝ)) := by
              rw [hs, mul_one]
        _ = ∑ j : Fin (n + 1), (t.1 i : ℝ) * (s.1 j : ℝ) * ((v i).1 l : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ j : Fin (n + 1), (s.1 j : ℝ) * ((v j).1 l : ℝ)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t.1 i : ℝ) * (s.1 j : ℝ) * ((v j).1 l : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc (s.1 j : ℝ) * ((v j).1 l : ℝ)
          = (s.1 j : ℝ) * ((v j).1 l : ℝ) * (∑ i : Fin (n + 1), (t.1 i : ℝ)) := by
              rw [ht, mul_one]
        _ = ∑ i : Fin (n + 1), (t.1 i : ℝ) * (s.1 j : ℝ) * ((v j).1 l : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t.1 i : ℝ) * (s.1 j : ℝ) * (((v i).1 l : ℝ) - ((v j).1 l : ℝ))|
      ≤ ∑ i : Fin (n + 1), |∑ j : Fin (n + 1),
          (t.1 i : ℝ) * (s.1 j : ℝ) * (((v i).1 l : ℝ) - ((v j).1 l : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          |(t.1 i : ℝ) * (s.1 j : ℝ) * (((v i).1 l : ℝ) - ((v j).1 l : ℝ))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (t.1 i : ℝ) * (s.1 j : ℝ) * d := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (t.1 i)),
          abs_of_nonneg (NNReal.coe_nonneg (s.1 j))]
        have hij : |((v i).1 l : ℝ) - ((v j).1 l : ℝ)| ≤ d :=
          (dist_le_iff_coord hd).mp (hv i j) l
        exact mul_le_mul_of_nonneg_left hij (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
    _ = d := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, ht, one_mul]

theorem dist_barycenter_affineSimplex_le {n m : ℕ} (v : Fin (n + 1) → StdSimplex m)
    {d : ℝ} (hd : 0 ≤ d) (hv : ∀ a b : Fin (n + 1), dist (v a) (v b) ≤ d)
    (t : StdSimplex n) :
    dist (affineSimplex v (barycenter n)) (affineSimplex v t) ≤ ((n : ℝ) / (n + 1)) * d := by
  have hratio_nn : 0 ≤ ((n : ℝ) / (n + 1)) * d := by positivity
  rw [dist_le_iff_coord hratio_nn]
  intro l
  have hb_coord : ∀ j : Fin (n + 1),
      |((affineSimplex v (barycenter n)).1 l : ℝ) - ((v j).1 l : ℝ)| ≤
        ((n : ℝ) / (n + 1)) * d := by
    intro j
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff :
        ((affineSimplex v (barycenter n)).1 l : ℝ) - ((v j).1 l : ℝ) =
        ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), (((v i).1 l : ℝ) - ((v j).1 l : ℝ)) := by
      have hL : ((affineSimplex v (barycenter n)).1 l : ℝ) =
          ∑ i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) * ((v i).1 l : ℝ) := by
        change ((∑ i : Fin (n + 1), (barycenter n).1 i * (v i).1 l : NNReal) : ℝ) = _
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [barycenter]
      rw [hL, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      congr 1
      have hne : (n + 1 : ℝ) ≠ 0 := ne_of_gt hn1
      field_simp [hne]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hn1))]
    have hsum_le :
        |∑ i : Fin (n + 1), (((v i).1 l : ℝ) - ((v j).1 l : ℝ))| ≤ (n : ℝ) * d := by
      have herase :
          (∑ i : Fin (n + 1), (((v i).1 l : ℝ) - ((v j).1 l : ℝ))) =
          ∑ i ∈ Finset.univ.erase j, (((v i).1 l : ℝ) - ((v j).1 l : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp
      rw [herase]
      calc |∑ i ∈ Finset.univ.erase j, (((v i).1 l : ℝ) - ((v j).1 l : ℝ))|
          ≤ ∑ i ∈ Finset.univ.erase j, |((v i).1 l : ℝ) - ((v j).1 l : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.erase j, d :=
            Finset.sum_le_sum fun i _ => (dist_le_iff_coord hd).mp (hv i j) l
        _ = (n : ℝ) * d := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
            simp
    calc ((n + 1 : ℝ)⁻¹) * |∑ i : Fin (n + 1), (((v i).1 l : ℝ) - ((v j).1 l : ℝ))|
        ≤ ((n + 1 : ℝ)⁻¹) * ((n : ℝ) * d) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hn1))
      _ = ((n : ℝ) / (n + 1)) * d := by ring
  have ht := coord_sum_one t
  have hdiff2 :
      ((affineSimplex v (barycenter n)).1 l : ℝ) - ((affineSimplex v t).1 l : ℝ) =
      ∑ j : Fin (n + 1), (t.1 j : ℝ) *
        (((affineSimplex v (barycenter n)).1 l : ℝ) - ((v j).1 l : ℝ)) := by
    have hR : ((affineSimplex v t).1 l : ℝ) =
        ∑ j : Fin (n + 1), (t.1 j : ℝ) * ((v j).1 l : ℝ) := by
      change ((∑ j : Fin (n + 1), t.1 j * (v j).1 l : NNReal) : ℝ) = _
      push_cast; rfl
    rw [hR]
    calc ((affineSimplex v (barycenter n)).1 l : ℝ) -
            ∑ j : Fin (n + 1), (t.1 j : ℝ) * ((v j).1 l : ℝ)
        = (∑ j : Fin (n + 1), (t.1 j : ℝ)) * ((affineSimplex v (barycenter n)).1 l : ℝ) -
            ∑ j : Fin (n + 1), (t.1 j : ℝ) * ((v j).1 l : ℝ) := by rw [ht, one_mul]
      _ = ∑ j : Fin (n + 1), (t.1 j : ℝ) *
            (((affineSimplex v (barycenter n)).1 l : ℝ) - ((v j).1 l : ℝ)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff2]
  calc |∑ j : Fin (n + 1), (t.1 j : ℝ) *
          (((affineSimplex v (barycenter n)).1 l : ℝ) - ((v j).1 l : ℝ))|
      ≤ ∑ j : Fin (n + 1), |(t.1 j : ℝ) *
          (((affineSimplex v (barycenter n)).1 l : ℝ) - ((v j).1 l : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), (t.1 j : ℝ) * (((n : ℝ) / (n + 1)) * d) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (t.1 j))]
        exact mul_le_mul_of_nonneg_left (hb_coord j) (NNReal.coe_nonneg _)
    _ = ((n : ℝ) / (n + 1)) * d := by
        rw [← Finset.sum_mul, ht, one_mul]

/-! ### Diameter Shrinking of `barySubdivVertices` and `subdivIter` -/

private lemma ratio_mono (n : ℕ) :
    ((n : ℝ) / (n + 1)) ≤ ((n + 1 : ℝ) / (n + 2)) := by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (0 : ℝ) < n + 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

theorem barySubdivVertices_diam_shrink :
    ∀ (n m : ℕ) (w : Fin (n + 1) → StdSimplex m) {d : ℝ}, 0 ≤ d →
      (∀ a b : Fin (n + 1), dist (w a) (w b) ≤ d) →
      ∀ v ∈ (barySubdivVertices n).support,
        ∀ a b : Fin (n + 1),
          dist (affineSimplex w (v a)) (affineSimplex w (v b)) ≤ ((n : ℝ) / (n + 1)) * d
  | 0, m, w, d, hd, hw, v, _, a, b => by
      have hab : a = b := Fin.ext (by omega)
      subst hab
      simp
  | n + 1, m, w, d, hd, hw, v, hv, a, b => by
      have hv' : ∃ i : Fin (n + 2), v ∈ (Finsupp.mapDomain
          (fun u : Fin (n + 1) → StdSimplex n =>
            Fin.cons (α := fun _ => StdSimplex (n + 1)) (barycenter (n + 1)) (fun j => faceMap i (u j)))
          (barySubdivVertices n)).support := by
        have hmem : v ∈ (∑ i : Fin (n + 2),
            Finsupp.mapDomain
              (fun u : Fin (n + 1) → StdSimplex n =>
                Fin.cons (α := fun _ => StdSimplex (n + 1)) (barycenter (n + 1)) (fun j => faceMap i (u j)))
              (barySubdivVertices n)).support := hv
        have hsub := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hmem)
        rcases hsub with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      rcases hv' with ⟨i, hi⟩
      have hdom := Finsupp.mapDomain_support hi
      rcases Finset.mem_image.mp hdom with ⟨u, hu, rfl⟩
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ b
        · simp; positivity
        · intro jb
          simpa using dist_barycenter_affineSimplex_le w hd hw (faceMap i (u jb))
      · intro ja
        refine Fin.cases ?_ ?_ b
        · rw [dist_comm]
          simpa using dist_barycenter_affineSimplex_le w hd hw (faceMap i (u ja))
        · intro jb
          have hface : ∀ j : Fin (n + 1),
              affineSimplex w (faceMap i (u j)) =
                affineSimplex (fun k => w ((SimplexCategory.δ i).toOrderHom k)) (u j) := by
            intro j
            exact congrFun (congrArg DFunLike.coe (affineSimplex_comp_faceMap w i)) (u j)
          simp only [Fin.cons_succ]
          rw [hface ja, hface jb]
          have hih := barySubdivVertices_diam_shrink n m
            (fun k => w ((SimplexCategory.δ i).toOrderHom k)) hd
            (fun x y => hw _ _) u hu ja jb
          have hmon : ((n : ℝ) / (n + 1)) * d ≤ ((n + 1 : ℝ) / (n + 2)) * d :=
            mul_le_mul_of_nonneg_right (ratio_mono n) hd
          have hcast : ((↑(n + 1) : ℝ) / (↑(n + 1) + 1)) = ((n + 1 : ℝ) / (n + 2)) := by
            push_cast; ring
          rw [hcast]
          exact le_trans hih hmon

private lemma dist_stdVertex_le_one (n : ℕ) (a b : Fin (n + 1)) :
    dist (stdVertex n a) (stdVertex n b) ≤ 1 := by
  rw [dist_le_iff_coord zero_le_one]
  intro l
  simp only [stdVertex]
  split_ifs <;> norm_num

open Classical in
theorem subdivIter_support_affine (n : ℕ) :
    ∀ (k : ℕ) (τ : SingSimplex (StdSimplex n) n),
      τ ∈ (subdivIter barySubdiv n k).support →
      ∃ w : Fin (n + 1) → StdSimplex n,
        τ = affineSimplex w ∧
        ∀ a b : Fin (n + 1), dist (w a) (w b) ≤ ((n : ℝ) / (n + 1)) ^ k
  | 0, τ, hτ => by
      have hmem : τ ∈ (Finsupp.single (ContinuousMap.id (StdSimplex n)) (1 : ZMod 2)).support := hτ
      have heq : τ = ContinuousMap.id (StdSimplex n) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
      refine ⟨stdVertex n, ?_, ?_⟩
      · rw [heq, affineSimplex_stdVertex]
      · intro a b; simpa using dist_stdVertex_le_one n a b
  | k + 1, τ, hτ => by
      have hdef : subdivIter barySubdiv n (k + 1) =
          (subdivIter barySubdiv n k).sum
            (fun σ r => r • mapChain σ n (barySubdiv n)) := by
        simp [subdivIter, subdivOp, Finsupp.linearCombination_apply]
      rw [hdef] at hτ
      have hsub := Finset.mem_biUnion.mp (Finsupp.support_sum hτ)
      rcases hsub with ⟨σ, hσ, hτ'⟩
      have hτ'' : τ ∈ (mapChain σ n (barySubdiv n)).support :=
        Finsupp.support_smul hτ'
      have hdom1 := Finsupp.mapDomain_support hτ''
      rcases Finset.mem_image.mp hdom1 with ⟨ρ, hρ, rfl⟩
      have hdom2 := Finsupp.mapDomain_support hρ
      rcases Finset.mem_image.mp hdom2 with ⟨v, hv, rfl⟩
      rcases subdivIter_support_affine n k σ hσ with ⟨w, rfl, hw⟩
      refine ⟨fun j => affineSimplex w (v j), ?_, ?_⟩
      · exact affineSimplex_comp_affineSimplex w v
      · intro a b
        have hdk : 0 ≤ ((n : ℝ) / (n + 1)) ^ k := by positivity
        have hshrink := barySubdivVertices_diam_shrink n n w hdk hw v hv a b
        simpa [pow_succ'] using hshrink

/-! ### Compactness of `StdSimplex n` and Lebesgue Cover Lemma -/

theorem isCompact_stdSimplex (n : ℕ) : CompactSpace (StdSimplex n) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hclosed : IsClosed (SimplexCategory.toTopObj (SimplexCategory.mk n)) := by
    change IsClosed { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 }
    exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hsub : SimplexCategory.toTopObj (SimplexCategory.mk n) ⊆
      Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : NNReal) 1) := by
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    have hsum : ∑ j : Fin (n + 1), f j = 1 := hf
    calc f i ≤ ∑ j : Fin (n + 1), f j :=
          Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i)
      _ = 1 := hsum
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : NNReal) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset hclosed hsub

theorem barySubdiv_small_cover (n : ℕ) (V₁ V₂ : Set (StdSimplex n))
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hcov : V₁ ∪ V₂ = Set.univ) :
    ∃ k : ℕ, ∀ τ ∈ (subdivIter barySubdiv n k).support,
      Set.range τ ⊆ V₁ ∨ Set.range τ ⊆ V₂ := by
  cases n with
  | zero =>
      refine ⟨0, fun τ _ => ?_⟩
      have h0 : τ (stdVertex 0 0) ∈ V₁ ∪ V₂ := by rw [hcov]; trivial
      have huniq : ∀ t : StdSimplex 0, t = stdVertex 0 0 := by
        intro t
        apply Subtype.ext; funext i
        let i' : Fin 1 := i
        have hi : i' = 0 := Fin.ext (by omega)
        change t.1 i' = (stdVertex 0 0).1 i'
        rw [hi]
        have h1' : ∑ j : Fin 1, t.1 j = 1 := t.2
        have h2' : ∑ j : Fin 1, (stdVertex 0 0).1 j = 1 := (stdVertex 0 0).2
        simpa using h1'.trans h2'.symm
      rcases h0 with h1 | h2
      · left
        rintro _ ⟨t, rfl⟩
        rwa [huniq t]
      · right
        rintro _ ⟨t, rfl⟩
        rwa [huniq t]
  | succ m =>
      haveI : CompactSpace (StdSimplex (m + 1)) := isCompact_stdSimplex (m + 1)
      let c : Bool → Set (StdSimplex (m + 1)) := fun b => bif b then V₁ else V₂
      have hc_open : ∀ b : Bool, IsOpen (c b) := fun b => by cases b <;> assumption
      have hc_cov : (Set.univ : Set (StdSimplex (m + 1))) ⊆ ⋃ b : Bool, c b := by
        intro x _
        have hx : x ∈ V₁ ∪ V₂ := by rw [hcov]; trivial
        rcases hx with h1 | h2
        · exact Set.mem_iUnion.mpr ⟨true, h1⟩
        · exact Set.mem_iUnion.mpr ⟨false, h2⟩
      obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cov
      have hr_lt : ((m + 1 : ℝ) / (m + 2)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hr_nn : (0 : ℝ) ≤ ((m + 1 : ℝ) / (m + 2)) := by positivity
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend δ hδpos
      have hpow_lt : ((↑(m + 1) : ℝ) / (↑(m + 1) + 1)) ^ k < δ := by
        have hcast : ((↑(m + 1) : ℝ) / (↑(m + 1) + 1)) = ((m + 1 : ℝ) / (m + 2)) := by
          push_cast; ring
        rw [hcast]
        have habs := hk k le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn k)] at habs
        exact habs
      refine ⟨k, fun τ hτ => ?_⟩
      rcases subdivIter_support_affine (m + 1) k τ hτ with ⟨w, rfl, hw⟩
      let x₀ : StdSimplex (m + 1) := affineSimplex w (stdVertex (m + 1) 0)
      obtain ⟨b, hb⟩ := hleb x₀ (Set.mem_univ x₀)
      have hrange : Set.range (affineSimplex w) ⊆ Metric.ball x₀ δ := by
        rintro _ ⟨t, rfl⟩
        rw [Metric.mem_ball]
        have hd_nn : 0 ≤ ((↑(m + 1) : ℝ) / (↑(m + 1) + 1)) ^ k := by positivity
        exact lt_of_le_of_lt (dist_affineSimplex_le w hd_nn hw t (stdVertex (m + 1) 0)) hpow_lt
      cases b with
      | true => exact Or.inl (hrange.trans hb)
      | false => exact Or.inr (hrange.trans hb)

end HopfInvariantOne.Impl.Cohomology.Excision
