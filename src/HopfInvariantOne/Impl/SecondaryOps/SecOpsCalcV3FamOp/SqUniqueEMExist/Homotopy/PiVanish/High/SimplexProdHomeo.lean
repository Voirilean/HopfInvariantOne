import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd

/-!
# Simplicial Product Homeomorphism `StdSimplex k × |S| ≃ₜ |S × Δ^k|`

Proves the left-inverse and two projection identities for `geomRealSimpProd`,
assembling the homeomorphism `geomRealSimpProdHomeo k S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd

/-- Left inverse: `geomRealSimpProd k S` reconstructs every point of `|S × Δ^k|`. -/
lemma geomRealSimpProd_left_inv : ∀ (k : ℕ) (S : SimpSet) {q : ℕ} (x : S.obj q)
    (β : (stdSimpSet k).obj q) (w : StdSimplex q),
    geomRealSimpProd k S (SimplexCategory.toTop.map β w, Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, w⟩) =
      Quot.mk (GeomRealRel (simpProd S (stdSimpSet k))) ⟨⟨q, (x, β)⟩, w⟩
  | 0, S, q, x, β, w => by
      have hβ : β = SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩ := by
        apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val (Fin.eq_zero (β.toOrderHom i))
      rw [hβ]; simp only [geomRealSimpProd, geomRealMap, ContinuousMap.coe_mk]
  | k + 1, S, q, x, β, w => by
      let β' : (stdSimpSet k).obj q := β ≫ SimplexCategory.σ (Fin.last k)
      let u : stdSimpSet1.obj q := SimplexCategory.mkHom
        ⟨fun i => if (β.toOrderHom i).1 = k + 1 then (1 : Fin 2) else 0, fun a b hab => by
          dsimp only
          have hle : (β.toOrderHom a).1 ≤ (β.toOrderHom b).1 := β.toOrderHom.monotone hab
          have hb : (β.toOrderHom b).1 < k + 2 := (β.toOrderHom b).2
          by_cases ha : (β.toOrderHom a).1 = k + 1
          · rw [if_pos ha, if_pos (by omega)]
          · rw [if_neg ha]; exact Fin.zero_le _⟩
      have hmerge : SimplexCategory.toTop.map (SimplexCategory.σ (Fin.last k))
          (SimplexCategory.toTop.map β w) = SimplexCategory.toTop.map β' w := by
        change (SimplexCategory.toTop.map β ≫ SimplexCategory.toTop.map (SimplexCategory.σ (Fin.last k))) w = _
        rw [← SimplexCategory.toTop.map_comp]
      have hlast : ((SimplexCategory.toTop.map β w).1 (Fin.last (k + 1)) : ℝ) =
          ((SimplexCategory.toTop.map u w).1 (1 : Fin 2) : ℝ) := by
        rw [toTopMap_apply_coe, toTopMap_apply_coe]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, SimplexCategory.mkHom,
          OrderHom.coe_mk]
        constructor
        · intro h
          change (if (β.toOrderHom i).1 = k + 1 then (1 : Fin 2) else 0) = 1
          rw [if_pos (by simpa using congrArg Fin.val h)]
        · intro h
          change (if (β.toOrderHom i).1 = k + 1 then (1 : Fin 2) else 0) = 1 at h
          by_cases heq : (β.toOrderHom i).1 = k + 1
          · exact Fin.ext heq
          · rw [if_neg heq] at h; exact False.elim (zero_ne_one h)
      have hretract : (stepRetract k).toFun q (β', u) = β := by
        apply SimplexCategory.Hom.ext; ext i
        change (((Fin.last k).predAbove (β.toOrderHom i)).1 +
          (if (β.toOrderHom i).1 = k + 1 then (1 : Fin 2) else 0).1) = (β.toOrderHom i).1
        have hlt : (β.toOrderHom i).1 < k + 2 := (β.toOrderHom i).2
        by_cases heq : (β.toOrderHom i).1 = k + 1
        · rw [if_pos heq]
          have hgt : (Fin.last k).castSucc < β.toOrderHom i := by show k < (β.toOrderHom i).1; omega
          rw [Fin.predAbove_of_castSucc_lt _ _ hgt]; simp; omega
        · rw [if_neg heq]
          have hle : β.toOrderHom i ≤ (Fin.last k).castSucc := by show (β.toOrderHom i).1 ≤ k; omega
          rw [Fin.predAbove_of_le_castSucc _ _ hle]; simp
      change geomRealMap _ (geomRealCyl (simpProd S (stdSimpSet k))
        (_, geomRealSimpProd k S (SimplexCategory.toTop.map (SimplexCategory.σ (Fin.last k))
          (SimplexCategory.toTop.map β w), Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, w⟩))) = _
      rw [hmerge, geomRealSimpProd_left_inv k S x β' w]
      have hcyl : ∀ hmem, geomRealCyl (simpProd S (stdSimpSet k))
          (⟨((SimplexCategory.toTop.map β w).1 (Fin.last (k + 1)) : ℝ), hmem⟩,
           Quot.mk (GeomRealRel (simpProd S (stdSimpSet k))) ⟨⟨q, (x, β')⟩, w⟩) =
          Quot.mk (GeomRealRel (simpProd (simpProd S (stdSimpSet k)) stdSimpSet1))
            ⟨⟨q, ((x, β'), u)⟩, w⟩ := fun hmem => by
        have hsub : (⟨((SimplexCategory.toTop.map β w).1 (Fin.last (k + 1)) : ℝ), hmem⟩ : unitInterval) =
            ⟨((SimplexCategory.toTop.map u w).1 (1 : Fin 2) : ℝ),
             ⟨NNReal.coe_nonneg _, by
               have hsum := stdSimplex1_sum (SimplexCategory.toTop.map u w)
               linarith [NNReal.coe_nonneg ((SimplexCategory.toTop.map u w).1 (0 : Fin 2))]⟩⟩ :=
          Subtype.ext hlast
        rw [hsub]
        exact geomRealCyl_left_inv (simpProd S (stdSimpSet k)) (x, β') u w
      dsimp only [ContinuousMap.coe_mk]
      rw [hcyl]
      change Quot.mk (GeomRealRel (simpProd S (stdSimpSet (k + 1))))
        ⟨⟨q, (x, (stepRetract k).toFun q (β', u))⟩, w⟩ = _
      rw [hretract]

/-- First projection of `geomRealSimpProd k S (t, y)` is `y`. -/
lemma geomRealSimpProd_proj1 : ∀ (k : ℕ) (S : SimpSet) (t : StdSimplex k) (y : GeomReal S),
    geomRealMap (simpProj1 S (stdSimpSet k)) (geomRealSimpProd k S (t, y)) = y
  | 0, S, _, y => by
      refine Quot.inductionOn y fun _ => ?_
      simp only [geomRealMap, geomRealSimpProd, simpProj1, ContinuousMap.coe_mk]
  | k + 1, S, t, y => by
      change geomRealMap (simpProj1 S (stdSimpSet (k + 1))) (geomRealMap _
        (geomRealCyl (simpProd S (stdSimpSet k)) (_, geomRealSimpProd k S (_, y)))) = y
      rw [geomRealMap_comp]
      have hcomp : simpMapComp (simpProj1 S (stdSimpSet (k + 1)))
          (simpMapComp (simpProdMap ⟨fun _ x => x, fun _ _ => rfl⟩ (stepRetract k))
            (simpProdAssoc S (stdSimpSet k) stdSimpSet1)) =
          simpMapComp (simpProj1 S (stdSimpSet k))
            (simpProj1 (simpProd S (stdSimpSet k)) stdSimpSet1) := rfl
      rw [hcomp, ← geomRealMap_comp, geomRealCyl_proj1, geomRealSimpProd_proj1]

/-- Second projection of `geomRealSimpProd k S (t, y)` is `t`. -/
lemma geomRealSimpProd_proj2 : ∀ (k : ℕ) (S : SimpSet) (t : StdSimplex k) (y : GeomReal S),
    stdSimpReal k (geomRealMap (simpProj2 S (stdSimpSet k)) (geomRealSimpProd k S (t, y))) = t
  | 0, S, t, y => by
      apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
      have h1 : ∑ j : Fin 1, ((stdSimpReal 0 (geomRealMap (simpProj2 S (stdSimpSet 0))
          (geomRealSimpProd 0 S (t, y)))).1 j) = 1 :=
        (stdSimpReal 0 _).2
      have h2 : ∑ j : Fin 1, (t.1 j) = 1 := t.2
      rw [Fin.sum_univ_one] at h1 h2; exact h1.trans h2.symm
  | k + 1, S, t, y => by
      let merge : StdSimplex k := SimplexCategory.toTop.map (SimplexCategory.σ (Fin.last k)) t
      let s : unitInterval := ⟨(t.1 (Fin.last (k + 1)) : ℝ),
        ⟨NNReal.coe_nonneg _, by
          have hle : (t.1 (Fin.last (k + 1)) : ℝ) ≤ ∑ i : Fin (k + 2), (t.1 i : ℝ) :=
            Finset.single_le_sum (fun i _ => NNReal.coe_nonneg (t.1 i)) (Finset.mem_univ _)
          have hsum : ∑ i : Fin (k + 2), (t.1 i : ℝ) = 1 := by
            simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
          linarith⟩⟩
      change stdSimpReal (k + 1) (geomRealMap (simpProj2 S (stdSimpSet (k + 1)))
        (geomRealMap _ (geomRealCyl (simpProd S (stdSimpSet k))
          (s, geomRealSimpProd k S (merge, y))))) = t
      have hih : stdSimpReal k (geomRealMap (simpProj2 S (stdSimpSet k))
          (geomRealSimpProd k S (merge, y))) = merge :=
        geomRealSimpProd_proj2 k S merge y
      generalize hz : geomRealSimpProd k S (merge, y) = z at hih ⊢
      refine Quot.inductionOn z (fun p hp => ?_) hih
      rcases p with ⟨⟨q, ⟨x, β⟩⟩, w⟩
      dsimp only at w hp ⊢
      have hβw : SimplexCategory.toTop.map β w = merge := by
        simpa only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] using hp
      let s' : ℝ := ((unitInterval.symm s : unitInterval) : ℝ)
      obtain ⟨r, hlo, hhi⟩ := exists_prism_index s' (unitInterval.symm s).2.1
        (unitInterval.symm s).2.2 w
      have hcyl : geomRealCyl (simpProd S (stdSimpSet k))
          (s, Quot.mk (GeomRealRel (simpProd S (stdSimpSet k))) ⟨⟨q, (x, β)⟩, w⟩) =
          prismPiece (simpProd S (stdSimpSet k)) (x, β) r s' w hlo hhi :=
        cellCylRaw_eq_prismPiece (simpProd S (stdSimpSet k)) (x, β) (unitInterval.symm s, w) r hlo hhi
      rw [hcyl]
      let γ : SimplexCategory.mk (q + 1) ⟶ SimplexCategory.mk (k + 1) :=
        (stepRetract k).toFun (q + 1) (SimplexCategory.σ r ≫ β, shufI q r)
      let pw : StdSimplex (q + 1) := ⟨prismCoord r s' w, prismCoord_sum r s' w hlo hhi⟩
      dsimp only [prismPiece, stdSimpReal, geomRealMap, simpProj2, simpMapComp, simpProdMap,
        simpProdAssoc, ContinuousMap.coe_mk]
      change SimplexCategory.toTop.map γ pw = t
      have hlt_mass : ∀ a : Fin k, (merge.1 a.castSucc : ℝ) = (t.1 a.castSucc.castSucc : ℝ) := by
        intro a; change ((SimplexCategory.toTop.map (SimplexCategory.σ (Fin.last k)) t).1 a.castSucc : ℝ) = _
        rw [toTopMap_apply_coe]
        have hfilt : Finset.univ.filter (fun i : Fin (k + 2) =>
            (SimplexCategory.σ (Fin.last k)).toOrderHom i = a.castSucc) = {a.castSucc.castSucc} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have hv := congrArg Fin.val h; change ((Fin.last k).predAbove i).1 = a.1 at hv
            by_cases hik : i.1 ≤ k
            · have h1 : ((Fin.last k).predAbove i).1 = i.1 := by
                rw [Fin.predAbove_of_le_castSucc _ _ (show i ≤ (Fin.last k).castSucc from hik)]; rfl
              exact Fin.ext (by simp; omega)
            · have h1 : ((Fin.last k).predAbove i).1 = i.1 - 1 := by
                rw [Fin.predAbove_of_castSucc_lt _ _ (show (Fin.last k).castSucc < i by
                  change k < i.1; omega)]; rfl
              have hi2 : i.1 < k + 2 := i.2; omega
          · rintro rfl; apply Fin.ext
            change ((Fin.last k).predAbove a.castSucc.castSucc).1 = a.1
            rw [Fin.predAbove_of_le_castSucc _ _ (show a.castSucc.castSucc ≤ (Fin.last k).castSucc by
              change a.1 ≤ k; omega)]; rfl
        rw [hfilt, Finset.sum_singleton]
      have hsmall_cum : ∀ i : Fin (q + 1), (β.toOrderHom i).1 < k → cumSum w i.succ ≤ s' := by
        intro i hi
        have hsum_t : ∑ a : Fin (k + 2), (t.1 a : ℝ) = 1 := by
          simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
        have hlt_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => (β.toOrderHom j).1 < k),
            (w.1 j : ℝ)) ≤ s' := by
          have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => (β.toOrderHom j).1 < k),
              (w.1 j : ℝ)) = ∑ a : Fin k, (merge.1 a.castSucc : ℝ) := by
            rw [← hβw]; simp_rw [toTopMap_apply_coe]; rw [← Finset.sum_biUnion]
            · congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
              constructor
              · intro hj; exact ⟨⟨(β.toOrderHom j).1, hj⟩, Fin.ext rfl⟩
              · rintro ⟨a, ha⟩; rw [ha]; exact a.2
            · intro a _ b _ hab
              exact Finset.disjoint_filter.mpr fun j _ h1 h2 =>
                hab (Fin.ext (by simpa using congrArg Fin.val (h1.symm.trans h2)))
          rw [h1]
          have h2 : ∑ a : Fin k, (merge.1 a.castSucc : ℝ) = ∑ a : Fin k, (t.1 a.castSucc.castSucc : ℝ) :=
            Finset.sum_congr rfl fun a _ => hlt_mass a
          rw [h2]
          have h3 : (∑ a : Fin k, (t.1 a.castSucc.castSucc : ℝ)) + (t.1 (Fin.last (k + 1)) : ℝ) ≤
              ∑ a : Fin (k + 2), (t.1 a : ℝ) := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            linarith [NNReal.coe_nonneg (t.1 (Fin.last k).castSucc)]
          change _ ≤ 1 - (t.1 (Fin.last (k + 1)) : ℝ); linarith
        refine le_trans ?_ hlt_sum
        unfold cumSum; rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j.1 < i.succ.1
        · have hjle : j ≤ i := by show j.1 ≤ i.1; simp at hj; omega
          have hβj : (β.toOrderHom j).1 < k := lt_of_le_of_lt (β.toOrderHom.monotone hjle) hi
          rw [if_pos hj, if_pos hβj]
        · rw [if_neg hj]
          split_ifs
          · exact NNReal.coe_nonneg _
          · exact le_rfl
      have hgt_eq_k : ∀ j : Fin (q + 2), r.1 < j.1 → (pw.1 j : ℝ) ≠ 0 →
          (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 = k := by
        intro j hj hnz
        have hle_k : (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 ≤ k :=
          Nat.le_of_lt_succ (β.toOrderHom _).2
        by_contra hne
        have hlt_k : (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 < k := lt_of_le_of_ne hle_k hne
        apply hnz
        change (prismCoord r s' w j : ℝ) = 0
        have hidx : ((SimplexCategory.σ r).toOrderHom j).1 = j.1 - 1 := by
          change (r.predAbove j).1 = j.1 - 1
          rw [Fin.predAbove_of_castSucc_lt _ _ (show r.castSucc < j by change r.1 < j.1; omega)]; rfl
        have hcum := hsmall_cum ((SimplexCategory.σ r).toOrderHom j) hlt_k
        by_cases hj1 : j.1 = r.1 + 1
        · have heq_r : (SimplexCategory.σ r).toOrderHom j = r := Fin.ext (by omega)
          rw [heq_r] at hcum
          unfold prismCoord; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hj1]
          have : cumSum w r.succ - s' = 0 := le_antisymm (sub_nonpos.mpr hcum) (sub_nonneg.mpr hhi)
          rw [this]; simp
        · have hjgt : r.1 + 1 < j.1 := by omega
          have hle_cum : cumSum w r.succ ≤ cumSum w ((SimplexCategory.σ r).toOrderHom j).castSucc :=
            cumSum_mono w (by show r.1 + 1 ≤ ((SimplexCategory.σ r).toOrderHom j).1; omega)
          have hstep := cumSum_succ w ((SimplexCategory.σ r).toOrderHom j)
          have hw0 : (w.1 ((SimplexCategory.σ r).toOrderHom j) : ℝ) = 0 := by
            linarith [NNReal.coe_nonneg (w.1 ((SimplexCategory.σ r).toOrderHom j))]
          unfold prismCoord; rw [dif_neg (by omega), dif_neg (by omega), dif_neg hj1]
          exact (congrArg (fun idx : Fin (q + 1) => (w.1 idx : ℝ)) (Fin.ext hidx.symm)).trans hw0
      have hcoord_last : ((SimplexCategory.toTop.map γ pw).1 (Fin.last (k + 1)) : ℝ) =
          (t.1 (Fin.last (k + 1)) : ℝ) := by
        rw [toTopMap_apply_coe]
        have hsum_gt : (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => r.1 < j.1), (pw.1 j : ℝ)) =
            (t.1 (Fin.last (k + 1)) : ℝ) := by
          have htot : (∑ j : Fin (q + 2), (pw.1 j : ℝ)) = 1 := by
            simpa [NNReal.coe_sum] using congrArg NNReal.toReal pw.2
          have hle_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => ¬ r.1 < j.1), (pw.1 j : ℝ)) = s' := by
            have hmem : r.castSucc ∈ Finset.univ.filter (fun j : Fin (q + 2) => ¬ r.1 < j.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
            rw [← Finset.add_sum_erase _ _ hmem]
            have hrval : (pw.1 r.castSucc : ℝ) = s' - cumSum w r.castSucc := by
              change (prismCoord r s' w r.castSucc : ℝ) = _
              unfold prismCoord; rw [dif_neg (by simp), dif_pos (by simp),
                Real.coe_toNNReal _ (sub_nonneg.mpr hlo)]
            have herase : (∑ j ∈ (Finset.univ.filter (fun j : Fin (q + 2) => ¬ r.1 < j.1)).erase r.castSucc,
                (pw.1 j : ℝ)) = cumSum w r.castSucc := by
              unfold cumSum; rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun j hj => (⟨j.1, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
                have h2 := (Finset.mem_erase.mp hj).1
                have hne : j.1 ≠ r.1 := fun h => h2 (Fin.ext h)
                have hr := r.2; omega⟩ : Fin (q + 1))) ?_ ?_ ?_ ?_
              · intro j hj
                have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
                have h2 := (Finset.mem_erase.mp hj).1
                have hne : j.1 ≠ r.1 := fun h => h2 (Fin.ext h)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j.1 < r.1; omega⟩
              · intro j₁ _ j₂ _ heq
                exact Fin.ext (congrArg (Fin.val : Fin (q + 1) → ℕ) heq)
              · intro i hi
                have hilt : i.1 < r.1 := (Finset.mem_filter.mp hi).2
                exact ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hilt),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩, Fin.ext rfl⟩
              · intro j hj
                have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
                have h2 := (Finset.mem_erase.mp hj).1
                have hne : j.1 ≠ r.1 := fun h => h2 (Fin.ext h)
                change (prismCoord r s' w j : ℝ) = _
                unfold prismCoord; rw [dif_pos (by omega)]
            rw [hrval, herase]; ring
          have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (q + 2)))
            (fun j : Fin (q + 2) => r.1 < j.1) (fun j => (pw.1 j : ℝ))
          have hs' : s' = 1 - (t.1 (Fin.last (k + 1)) : ℝ) := rfl
          linarith
        rw [← hsum_gt, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hnz : (pw.1 j : ℝ) = 0
        · simp [hnz]
        · by_cases hj : r.1 < j.1
          · have hk := hgt_eq_k j hj hnz
            have hγ : γ.toOrderHom j = Fin.last (k + 1) := by
              apply Fin.ext
              change (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 +
                ((if j.1 ≤ r.1 then (0 : Fin 2) else 1) : Fin 2).1 = k + 1
              rw [hk, if_neg (not_le.mpr hj)]; rfl
            rw [if_pos hγ, if_pos hj]
          · have hγ : γ.toOrderHom j ≠ Fin.last (k + 1) := by
              intro heq
              have hv := congrArg Fin.val heq
              change (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 +
                ((if j.1 ≤ r.1 then (0 : Fin 2) else 1) : Fin 2).1 = k + 1 at hv
              rw [if_pos (not_lt.mp hj)] at hv
              have hlt := (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).2
              change _ < k + 1 at hlt; simp at hv; omega
            rw [if_neg hγ, if_neg hj]
      have hcoord_lt : ∀ a : Fin k, ((SimplexCategory.toTop.map γ pw).1 a.castSucc.castSucc : ℝ) =
          (t.1 a.castSucc.castSucc : ℝ) := by
        intro a
        rw [← hlt_mass a, ← hβw, toTopMap_apply_coe, toTopMap_apply_coe]
        have hσw : (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => β.toOrderHom i = a.castSucc),
            (w.1 i : ℝ)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) =>
              β.toOrderHom ((SimplexCategory.σ r).toOrderHom j) = a.castSucc), (pw.1 j : ℝ) := by
          have hcomp : SimplexCategory.toTop.map (SimplexCategory.σ r ≫ β) pw =
              SimplexCategory.toTop.map β w := by
            rw [SimplexCategory.toTop.map_comp]
            change SimplexCategory.toTop.map β (SimplexCategory.toTop.map (SimplexCategory.σ r) pw) = _
            rw [prismCoord_sigma r s' w hlo hhi]
          have hc := congrArg (fun x : StdSimplex k => (x.1 a.castSucc : ℝ)) hcomp.symm
          simpa only [toTopMap_apply_coe] using hc
        rw [hσw, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hnz : (pw.1 j : ℝ) = 0
        · simp [hnz]
        · by_cases hj : r.1 < j.1
          · have hk := hgt_eq_k j hj hnz
            have hne1 : γ.toOrderHom j ≠ a.castSucc.castSucc := by
              intro h; have hv := congrArg Fin.val h
              change (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 +
                ((if j.1 ≤ r.1 then (0 : Fin 2) else 1) : Fin 2).1 = a.1 at hv
              have ha := a.2; omega
            have hne2 : β.toOrderHom ((SimplexCategory.σ r).toOrderHom j) ≠ a.castSucc := by
              intro h; have hv : (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 = a.1 := by
                simpa using congrArg Fin.val h
              have ha := a.2; omega
            rw [if_neg hne1, if_neg hne2]
          · have hiff : (γ.toOrderHom j = a.castSucc.castSucc) ↔
                (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j) = a.castSucc) := by
              constructor <;> intro h <;> apply Fin.ext
              · have hv := congrArg Fin.val h
                change (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 +
                  ((if j.1 ≤ r.1 then (0 : Fin 2) else 1) : Fin 2).1 = a.1 at hv
                rw [if_pos (not_lt.mp hj)] at hv; simp at hv; exact hv
              · have hv := congrArg Fin.val h
                change (β.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).1 +
                  ((if j.1 ≤ r.1 then (0 : Fin 2) else 1) : Fin 2).1 = a.1
                rw [if_pos (not_lt.mp hj)]; simp; exact hv
            by_cases h' : β.toOrderHom ((SimplexCategory.σ r).toOrderHom j) = a.castSucc
            · rw [if_pos (hiff.mpr h'), if_pos h']
            · rw [if_neg (mt hiff.mp h'), if_neg h']
      apply Subtype.ext; funext i'; apply NNReal.coe_injective
      let i : Fin (k + 2) := i'
      change ((SimplexCategory.toTop.map γ pw).1 i : ℝ) = (t.1 i : ℝ)
      by_cases hi1 : i = Fin.last (k + 1)
      · subst hi1; exact hcoord_last
      · by_cases hi2 : i.1 < k
        · have heq : i = (⟨i.1, hi2⟩ : Fin k).castSucc.castSucc := Fin.ext rfl
          rw [heq]; exact hcoord_lt ⟨i.1, hi2⟩
        · have hi_k : i = (Fin.last k).castSucc := by
            apply Fin.ext; have hlt := i.2
            have hne : i.1 ≠ k + 1 := fun h => hi1 (Fin.ext h)
            change i.1 = k; omega
          subst hi_k
          have hsum1 : ∑ a : Fin (k + 2), ((SimplexCategory.toTop.map γ pw).1 a : ℝ) = 1 := by
            simpa [NNReal.coe_sum] using congrArg NNReal.toReal (SimplexCategory.toTop.map γ pw).2
          have hsum2 : ∑ a : Fin (k + 2), (t.1 a : ℝ) = 1 := by
            simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum1 hsum2
          have hlt_eq : ∑ a : Fin k, ((SimplexCategory.toTop.map γ pw).1 a.castSucc.castSucc : ℝ) =
              ∑ a : Fin k, (t.1 a.castSucc.castSucc : ℝ) :=
            Finset.sum_congr rfl fun a _ => hcoord_lt a
          linarith

/-- Canonical inverse `|S × Δ^k| → StdSimplex k × |S|`. -/
noncomputable def geomRealSimpProdInv (k : ℕ) (S : SimpSet) :
    C(GeomReal (simpProd S (stdSimpSet k)), StdSimplex k × GeomReal S) :=
  ((stdSimpReal k).comp (geomRealMap (simpProj2 S (stdSimpSet k)))).prodMk
    (geomRealMap (simpProj1 S (stdSimpSet k)))

/-- `geomRealSimpProd` and `geomRealSimpProdInv` form a homeomorphism
`StdSimplex k × |S| ≃ₜ |S × Δ^k|`. -/
noncomputable def geomRealSimpProdHomeo (k : ℕ) (S : SimpSet) :
    StdSimplex k × GeomReal S ≃ₜ GeomReal (simpProd S (stdSimpSet k)) where
  toFun := geomRealSimpProd k S
  invFun := geomRealSimpProdInv k S
  left_inv q := Prod.ext (geomRealSimpProd_proj2 k S q.1 q.2) (geomRealSimpProd_proj1 k S q.1 q.2)
  right_inv z := Quot.inductionOn z fun r => by
    rcases r with ⟨⟨q, ⟨x, β⟩⟩, w⟩
    dsimp only [geomRealSimpProdInv, ContinuousMap.prodMk, ContinuousMap.comp_apply,
      stdSimpReal, geomRealMap, simpProj1, simpProj2, ContinuousMap.coe_mk]
    exact geomRealSimpProd_left_inv k S x β w
  continuous_toFun := (geomRealSimpProd k S).continuous
  continuous_invFun := (geomRealSimpProdInv k S).continuous

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
