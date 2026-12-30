import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl

/-!
# Naturality of the Prism Map `cellCylRaw_natural`

Proves that `cellCylRaw S` respects the simplicial gluing relation `GeomRealRel S`:
`cellCylRaw S (S.map α x) (s, t) = cellCylRaw S x (s, SimplexCategory.toTop.map α t)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismNat

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl

private lemma prismLift_val_of_le {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) (j : Fin (q + 2)) (hjk : j.1 ≤ k.1) :
    ((prismLift α k).toOrderHom j).1 = (α.toOrderHom (⟨j.1, by omega⟩ : Fin (q + 1))).1 := by
  change (if h : j.1 ≤ k.1 then (α.toOrderHom (⟨j.1, by omega⟩ : Fin (q + 1))).castSucc
    else (α.toOrderHom (⟨j.1 - 1, by omega⟩ : Fin (q + 1))).succ).1 = _
  rw [dif_pos hjk]; rfl

private lemma prismLift_val_of_gt {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) (j : Fin (q + 2)) (hjk : ¬ j.1 ≤ k.1) :
    ((prismLift α k).toOrderHom j).1 = (α.toOrderHom (⟨j.1 - 1, by omega⟩ : Fin (q + 1))).1 + 1 := by
  change (if h : j.1 ≤ k.1 then (α.toOrderHom (⟨j.1, by omega⟩ : Fin (q + 1))).castSucc
    else (α.toOrderHom (⟨j.1 - 1, by omega⟩ : Fin (q + 1))).succ).1 = _
  rw [dif_neg hjk]; rfl

private lemma prismLift_toTop_lt {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) (s : ℝ) (t : StdSimplex q) (r : Fin (p + 2))
    (hr1 : r.1 < (α.toOrderHom k).1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r),
      (prismCoord k s t j : ℝ)) =
      ((SimplexCategory.toTop.map α t).1 (⟨r.1, by have := (α.toOrderHom k).2; change _ < p + 1 at this; omega⟩ : Fin (p + 1)) : ℝ) := by
  let l : Fin (p + 1) := α.toOrderHom k
  have hl_lt : l.1 < p + 1 := l.2
  let r' : Fin (p + 1) := ⟨r.1, by omega⟩
  rw [toTopMap_apply_coe]
  have hfilt : ∀ j : Fin (q + 2),
      (prismLift α k).toOrderHom j = r ↔
      ∃ (hj : j.1 < k.1), α.toOrderHom (⟨j.1, by omega⟩ : Fin (q + 1)) = r' := by
    intro j
    constructor
    · intro heq
      by_cases hjk : j.1 ≤ k.1
      · let i : Fin (q + 1) := ⟨j.1, by omega⟩
        have hval : (α.toOrderHom i).1 = r.1 :=
          (prismLift_val_of_le α k j hjk).symm.trans (congrArg Fin.val heq)
        have hjlt : j.1 < k.1 := by
          by_contra hge
          have : i = k := Fin.ext (by show j.1 = k.1; omega)
          rw [this] at hval; omega
        exact ⟨hjlt, Fin.ext hval⟩
      · exfalso
        let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
        have hval : (α.toOrderHom i).1 + 1 = r.1 :=
          (prismLift_val_of_gt α k j hjk).symm.trans (congrArg Fin.val heq)
        have hge : l.1 ≤ (α.toOrderHom i).1 := α.toOrderHom.monotone (show k ≤ i by show k.1 ≤ j.1 - 1; omega)
        omega
    · rintro ⟨hjlt, hα⟩
      apply Fin.ext
      rw [prismLift_val_of_le α k j (le_of_lt hjlt)]
      exact congrArg Fin.val hα
  have hj_lt : ∀ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r),
      j.1 < k.1 := fun j hj => ((hfilt j).mp (Finset.mem_filter.mp hj).2).1
  refine Finset.sum_bij (fun (j : Fin (q + 2)) (hj) =>
      (⟨j.1, by have := hj_lt j hj; omega⟩ : Fin (q + 1))) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, hα⟩ := (hfilt j).mp (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
  · intro j₁ _ j₂ _ heq
    have hv : j₁.1 = j₂.1 := congrArg (Fin.val : Fin (q + 1) → ℕ) heq
    exact Fin.ext hv
  · intro i hi
    have hα : α.toOrderHom i = r' := (Finset.mem_filter.mp hi).2
    have hilt : i.1 < k.1 := by
      by_contra hge
      have hle : l.1 ≤ (α.toOrderHom i).1 := α.toOrderHom.monotone (not_lt.mp hge)
      rw [hα] at hle; exact not_lt_of_ge hle hr1
    refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilt i.castSucc).mpr ⟨hilt, hα⟩⟩,
      Fin.ext rfl⟩
  · intro j hj
    have hjlt := hj_lt j hj
    simp only [prismCoord, dif_pos hjlt]

private lemma prismLift_toTop_gt {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) (s : ℝ) (t : StdSimplex q) (r : Fin (p + 2))
    (hr1 : ¬ r.1 < (α.toOrderHom k).1) (hr2 : r.1 ≠ (α.toOrderHom k).1)
    (hr3 : r.1 ≠ (α.toOrderHom k).1 + 1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r),
      (prismCoord k s t j : ℝ)) =
      ((SimplexCategory.toTop.map α t).1 (⟨r.1 - 1, by omega⟩ : Fin (p + 1)) : ℝ) := by
  let l : Fin (p + 1) := α.toOrderHom k
  let r' : Fin (p + 1) := ⟨r.1 - 1, by omega⟩
  rw [toTopMap_apply_coe]
  have hfilt : ∀ j : Fin (q + 2),
      (prismLift α k).toOrderHom j = r ↔
      ∃ (hj : k.1 + 1 < j.1), α.toOrderHom (⟨j.1 - 1, by omega⟩ : Fin (q + 1)) = r' := by
    intro j
    constructor
    · intro heq
      by_cases hjk : j.1 ≤ k.1
      · exfalso
        let i : Fin (q + 1) := ⟨j.1, by omega⟩
        have hval : (α.toOrderHom i).1 = r.1 :=
          (prismLift_val_of_le α k j hjk).symm.trans (congrArg Fin.val heq)
        have hle : (α.toOrderHom i).1 ≤ l.1 := α.toOrderHom.monotone (show i ≤ k from hjk)
        omega
      · let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
        have hval : (α.toOrderHom i).1 + 1 = r.1 :=
          (prismLift_val_of_gt α k j hjk).symm.trans (congrArg Fin.val heq)
        have hjgt : k.1 + 1 < j.1 := by
          by_contra hle
          have : i = k := Fin.ext (by show j.1 - 1 = k.1; omega)
          rw [this] at hval; omega
        exact ⟨hjgt, Fin.ext (by show (α.toOrderHom i).1 = r.1 - 1; omega)⟩
    · rintro ⟨hjgt, hα⟩
      have hnot : ¬ j.1 ≤ k.1 := by omega
      apply Fin.ext
      rw [prismLift_val_of_gt α k j hnot]
      have hv : (α.toOrderHom (⟨j.1 - 1, by omega⟩ : Fin (q + 1))).1 = r.1 - 1 := congrArg Fin.val hα
      omega
  refine Finset.sum_bij (fun (j : Fin (q + 2)) _ => (⟨j.1 - 1, by omega⟩ : Fin (q + 1))) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, hα⟩ := (hfilt j).mp (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨h1, _⟩ := (hfilt j₁).mp (Finset.mem_filter.mp hj₁).2
    obtain ⟨h2, _⟩ := (hfilt j₂).mp (Finset.mem_filter.mp hj₂).2
    have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg (Fin.val : Fin (q + 1) → ℕ) heq
    exact Fin.ext (by omega)
  · intro i hi
    have hα : α.toOrderHom i = r' := (Finset.mem_filter.mp hi).2
    have higt : k.1 < i.1 := by
      by_contra hle
      have : (α.toOrderHom i).1 ≤ l.1 := α.toOrderHom.monotone (not_lt.mp hle)
      rw [hα] at this; simp [r'] at this; omega
    refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilt i.succ).mpr ⟨by simp; omega, hα⟩⟩,
      Fin.ext (by simp)⟩
  · intro j hj
    obtain ⟨hjgt, _⟩ := (hfilt j).mp (Finset.mem_filter.mp hj).2
    unfold prismCoord
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

private lemma prismLift_toTop_eq {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) (s : ℝ) (t : StdSimplex q) (hlo : cumSum t k.castSucc ≤ s)
    (r : Fin (p + 2)) (hr2 : r.1 = (α.toOrderHom k).1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r),
      (prismCoord k s t j : ℝ)) = s - cumSum (SimplexCategory.toTop.map α t) (α.toOrderHom k).castSucc := by
  let l : Fin (p + 1) := α.toOrderHom k
  rw [cumSum_toTopMap]
  have hk_mem : k.castSucc ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    rw [prismLift_val_of_le α k k.castSucc (le_refl _)]
    exact hr2.symm
  rw [← Finset.add_sum_erase _ _ hk_mem]
  have hk_val : (prismCoord k s t k.castSucc : ℝ) = s - cumSum t k.castSucc := by
    unfold prismCoord
    rw [dif_neg (by simp), dif_pos (by simp), Real.coe_toNNReal _ (sub_nonneg.mpr hlo)]
  rw [hk_val]
  have hdiff :
      cumSum t k.castSucc - (∑ i : Fin (q + 1), if (α.toOrderHom i).1 < l.castSucc.1 then (t.1 i : ℝ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => i.1 < k.1 ∧ α.toOrderHom i = l), (t.1 i : ℝ) := by
    unfold cumSum
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if i.1 < k.1 then (t.1 i : ℝ) else 0) -
        (if (α.toOrderHom i).1 < l.1 then (t.1 i : ℝ) else 0) =
      if i.1 < k.1 ∧ α.toOrderHom i = l then (t.1 i : ℝ) else 0
    by_cases hi : i.1 < k.1
    · have hle : (α.toOrderHom i).1 ≤ l.1 := α.toOrderHom.monotone (le_of_lt hi)
      by_cases hlt : (α.toOrderHom i).1 < l.1
      · have hne : α.toOrderHom i ≠ l := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        rw [if_pos hi, if_pos hlt, if_neg (fun h => hne h.2), sub_self]
      · have heq : α.toOrderHom i = l := Fin.ext (by omega)
        rw [if_pos hi, if_neg hlt, if_pos ⟨hi, heq⟩, sub_zero]
    · have hge : l.1 ≤ (α.toOrderHom i).1 := α.toOrderHom.monotone (not_lt.mp hi)
      have hnot : ¬ (α.toOrderHom i).1 < l.1 := not_lt.mpr hge
      rw [if_neg hi, if_neg hnot, if_neg (fun h => hi h.1), sub_self]
  have herase :
      (∑ j ∈ (Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r)).erase k.castSucc,
        (prismCoord k s t j : ℝ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => i.1 < k.1 ∧ α.toOrderHom i = l), (t.1 i : ℝ) := by
    have hj_lt : ∀ j ∈ (Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r)).erase k.castSucc,
        j.1 < k.1 := by
      intro j hj
      have hmem := Finset.mem_erase.mp hj
      have hpr := (Finset.mem_filter.mp hmem.2).2
      have hjk : j.1 ≤ k.1 := by
        by_contra hgt
        let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
        have hval : (α.toOrderHom i).1 + 1 = r.1 :=
          (prismLift_val_of_gt α k j hgt).symm.trans (congrArg Fin.val hpr)
        have : l.1 ≤ (α.toOrderHom i).1 := α.toOrderHom.monotone (show k ≤ i by show k.1 ≤ j.1 - 1; omega)
        omega
      exact lt_of_le_of_ne hjk (fun h => hmem.1 (Fin.ext h))
    refine Finset.sum_bij (fun j hj => (⟨j.1, by have := hj_lt j hj; omega⟩ : Fin (q + 1))) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt := hj_lt j hj
      have hpr := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      let i : Fin (q + 1) := ⟨j.1, by omega⟩
      have hval : (α.toOrderHom i).1 = r.1 :=
        (prismLift_val_of_le α k j (le_of_lt hjlt)).symm.trans (congrArg Fin.val hpr)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hjlt, Fin.ext (hval.trans hr2)⟩⟩
    · intro j₁ _ j₂ _ heq
      have hv : j₁.1 = j₂.1 := congrArg (Fin.val : Fin (q + 1) → ℕ) heq
      exact Fin.ext hv
    · intro i hi
      obtain ⟨hilt, hα⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hilt),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          rw [prismLift_val_of_le α k i.castSucc (le_of_lt hilt)]
          exact (congrArg Fin.val hα).trans hr2.symm)⟩⟩,
        Fin.ext rfl⟩
    · intro j hj
      have hjlt := hj_lt j hj
      unfold prismCoord; rw [dif_pos hjlt]
  rw [herase, ← hdiff]; ring

private lemma prismLift_toTop_succ {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) (s : ℝ) (t : StdSimplex q) (hhi : s ≤ cumSum t k.succ)
    (r : Fin (p + 2)) (hr3 : r.1 = (α.toOrderHom k).1 + 1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r),
      (prismCoord k s t j : ℝ)) = cumSum (SimplexCategory.toTop.map α t) (α.toOrderHom k).succ - s := by
  let l : Fin (p + 1) := α.toOrderHom k
  rw [cumSum_toTopMap]
  have hk_mem : k.succ ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    have hnot : ¬ k.succ.1 ≤ k.1 := by simp
    rw [prismLift_val_of_gt α k k.succ hnot]
    have hsub : (⟨k.succ.1 - 1, by omega⟩ : Fin (q + 1)) = k := Fin.ext (by simp)
    rw [hsub]; exact hr3.symm
  rw [← Finset.add_sum_erase _ _ hk_mem]
  have hk_val : (prismCoord k s t k.succ : ℝ) = cumSum t k.succ - s := by
    unfold prismCoord
    rw [dif_neg (by simp), dif_neg (by simp), dif_pos (by simp), Real.coe_toNNReal _ (sub_nonneg.mpr hhi)]
  rw [hk_val]
  have hdiff :
      (∑ i : Fin (q + 1), if (α.toOrderHom i).1 < l.succ.1 then (t.1 i : ℝ) else 0) - cumSum t k.succ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => k.1 < i.1 ∧ α.toOrderHom i = l), (t.1 i : ℝ) := by
    unfold cumSum
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : k.1 < i.1
    · have hnot : ¬ i.1 < k.succ.1 := by simp; omega
      have hge : l.1 ≤ (α.toOrderHom i).1 := α.toOrderHom.monotone (le_of_lt hi)
      by_cases heq : α.toOrderHom i = l
      · have hlt : (α.toOrderHom i).1 < l.succ.1 := by rw [heq]; simp
        rw [if_pos hlt, if_neg hnot, if_pos ⟨hi, heq⟩, sub_zero]
      · have hgt : ¬ (α.toOrderHom i).1 < l.succ.1 := by
          intro h; apply heq; apply Fin.ext; simp at h; omega
        rw [if_neg hgt, if_neg hnot, if_neg (fun h => heq h.2), sub_zero]
    · have hlt_i : i.1 < k.succ.1 := by simp; omega
      have hlt_l : (α.toOrderHom i).1 < l.succ.1 := by
        have : (α.toOrderHom i).1 ≤ l.1 := α.toOrderHom.monotone (not_lt.mp hi)
        simp; omega
      rw [if_pos hlt_l, if_pos hlt_i, if_neg (fun h => hi h.1), sub_self]
  have herase :
      (∑ j ∈ (Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r)).erase k.succ,
        (prismCoord k s t j : ℝ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => k.1 < i.1 ∧ α.toOrderHom i = l), (t.1 i : ℝ) := by
    have hj_gt : ∀ j ∈ (Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r)).erase k.succ,
        k.1 + 1 < j.1 := by
      intro j hj
      have hmem := Finset.mem_erase.mp hj
      have hpr := (Finset.mem_filter.mp hmem.2).2
      have hjgt : ¬ j.1 ≤ k.1 := by
        intro hle
        let i : Fin (q + 1) := ⟨j.1, by omega⟩
        have hval : (α.toOrderHom i).1 = r.1 :=
          (prismLift_val_of_le α k j hle).symm.trans (congrArg Fin.val hpr)
        have : (α.toOrderHom i).1 ≤ l.1 := α.toOrderHom.monotone (show i ≤ k from hle)
        omega
      have hjne : j.1 ≠ k.1 + 1 := fun h => hmem.1 (Fin.ext (by simp [h]))
      omega
    refine Finset.sum_bij (fun j _ => (⟨j.1 - 1, by omega⟩ : Fin (q + 1))) ?_ ?_ ?_ ?_
    · intro j hj
      have hgt := hj_gt j hj
      have hpr := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
      have hval : (α.toOrderHom i).1 + 1 = r.1 :=
        (prismLift_val_of_gt α k j (by omega)).symm.trans (congrArg Fin.val hpr)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨show k.1 < j.1 - 1 by omega,
        Fin.ext (show (α.toOrderHom i).1 = l.1 by omega)⟩⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := hj_gt j₁ hj₁; have h2 := hj_gt j₂ hj₂
      have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg (Fin.val : Fin (q + 1) → ℕ) heq
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hgt, hα⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          have hnot : ¬ i.succ.1 ≤ k.1 := by simp; omega
          rw [prismLift_val_of_gt α k i.succ hnot]
          have hsub : (⟨i.succ.1 - 1, by omega⟩ : Fin (q + 1)) = i := Fin.ext (by simp)
          rw [hsub, congrArg Fin.val hα, ← hr3])⟩⟩, Fin.ext (by simp)⟩
    · intro j hj
      have hgt := hj_gt j hj
      unfold prismCoord
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  rw [herase, ← hdiff]; ring

lemma cellCylRaw_natural (S : SimpSet) {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (x : S.obj p) (s : unitInterval) (t : StdSimplex q) :
    cellCylRaw S (S.map α x) (s, t) = cellCylRaw S x (s, SimplexCategory.toTop.map α t) := by
  obtain ⟨k, hlo, hhi⟩ := exists_prism_index (s : ℝ) s.2.1 s.2.2 t
  let l : Fin (p + 1) := α.toOrderHom k
  have hlo' : cumSum (SimplexCategory.toTop.map α t) l.castSucc ≤ (s : ℝ) := by
    refine le_trans ?_ hlo
    rw [cumSum_toTopMap]; unfold cumSum
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : (α.toOrderHom i).1 < l.castSucc.1
    · have h2 : i.1 < k.castSucc.1 := by
        by_contra hge
        have : l.1 ≤ (α.toOrderHom i).1 := α.toOrderHom.monotone (not_lt.mp hge)
        simp at h1; omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; split_ifs <;> [exact NNReal.coe_nonneg _; exact le_rfl]
  have hhi' : (s : ℝ) ≤ cumSum (SimplexCategory.toTop.map α t) l.succ := by
    refine le_trans hhi ?_
    rw [cumSum_toTopMap]; unfold cumSum
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i.1 < k.succ.1
    · have h2 : (α.toOrderHom i).1 < l.succ.1 := by
        have : (α.toOrderHom i).1 ≤ l.1 := α.toOrderHom.monotone (by simp [Fin.succ] at h1; omega)
        simp [Fin.succ]; omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; split_ifs <;> [exact NNReal.coe_nonneg _; exact le_rfl]
  rw [cellCylRaw_eq_prismPiece S (S.map α x) (s, t) k hlo hhi,
      cellCylRaw_eq_prismPiece S x (s, SimplexCategory.toTop.map α t) l hlo' hhi']
  have hcoord :
      SimplexCategory.toTop.map (prismLift α k)
        ⟨prismCoord k (s : ℝ) t, prismCoord_sum k (s : ℝ) t hlo hhi⟩ =
      ⟨prismCoord l (s : ℝ) (SimplexCategory.toTop.map α t),
        prismCoord_sum l (s : ℝ) (SimplexCategory.toTop.map α t) hlo' hhi'⟩ := by
    apply Subtype.ext; funext r; apply NNReal.coe_injective
    rw [toTopMap_apply_coe]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 2) => (prismLift α k).toOrderHom j = r),
      (prismCoord k (s : ℝ) t j : ℝ)) = (prismCoord l (s : ℝ) (SimplexCategory.toTop.map α t) r : ℝ)
    by_cases hr1 : r.1 < l.1
    · rw [prismLift_toTop_lt α k (s : ℝ) t r hr1]; unfold prismCoord; rw [dif_pos hr1]
    · by_cases hr2 : r.1 = l.1
      · rw [prismLift_toTop_eq α k (s : ℝ) t hlo r hr2]; unfold prismCoord
        rw [dif_neg hr1, dif_pos hr2, Real.coe_toNNReal _ (sub_nonneg.mpr hlo')]
      · by_cases hr3 : r.1 = l.1 + 1
        · rw [prismLift_toTop_succ α k (s : ℝ) t hhi r hr3]; unfold prismCoord
          rw [dif_neg hr1, dif_neg hr2, dif_pos hr3, Real.coe_toNNReal _ (sub_nonneg.mpr hhi')]
        · rw [prismLift_toTop_gt α k (s : ℝ) t r hr1 hr2 hr3]; unfold prismCoord
          rw [dif_neg hr1, dif_neg hr2, dif_neg hr3]
  have hmap : (simpProd S stdSimpSet1).map (prismLift α k)
      (S.map (SimplexCategory.σ l) x, shufI p l) =
      (S.map (SimplexCategory.σ k) (S.map α x), shufI q k) := by
    apply Prod.ext
    · change S.map (prismLift α k) (S.map (SimplexCategory.σ l) x) = _
      rw [← S.map_comp, ← S.map_comp, prismLift_comp_sigma]
    · exact prismLift_comp_shufI α k
  unfold prismPiece
  rw [← hcoord, ← hmap]
  exact Quot.sound (GeomRealRel.glue (S := simpProd S stdSimpSet1) (prismLift α k)
    (S.map (SimplexCategory.σ l) x, shufI p l)
    ⟨prismCoord k (s : ℝ) t, prismCoord_sum k (s : ℝ) t hlo hhi⟩)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismNat
