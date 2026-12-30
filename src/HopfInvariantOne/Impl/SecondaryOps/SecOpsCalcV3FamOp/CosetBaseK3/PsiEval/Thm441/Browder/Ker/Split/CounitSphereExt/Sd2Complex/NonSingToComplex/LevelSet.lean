import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber

/-!
# Canonical Superlevel Chain & Barycentric Weights on Standard Simplices

Defines the canonical superlevel chain `levelSet u` and weights `levelWeights u` for
any `u : StdSimplex d`, proves `toTop.map (levelIdxHom u) (levelWeights u) = chamberWeights π u hu`
on every antitone chamber containing `u`, and proves naturality under injective face maps.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber

/-- Distinct strictly positive coordinate values of `u : StdSimplex d`. -/
noncomputable def posVals {d : ℕ} (u : StdSimplex d) : Finset NNReal :=
  (Finset.univ.image u.1).filter (fun c => 0 < c)

lemma posVals_nonempty {d : ℕ} (u : StdSimplex d) : (posVals u).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hz : ∀ i : Fin (d + 1), u.1 i = 0 := by
    intro i
    by_contra hnz
    have hmem : u.1 i ∈ posVals u :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), pos_iff_ne_zero.mpr hnz⟩
    rw [hemp] at hmem
    exact Finset.not_mem_empty _ hmem
  have hsum : ∑ i : Fin (d + 1), u.1 i = 1 := u.2
  simp [hz] at hsum

/-- Number of distinct positive coordinate values minus 1. -/
noncomputable def levelDim {d : ℕ} (u : StdSimplex d) : ℕ :=
  (posVals u).card - 1

lemma posVals_card_eq {d : ℕ} (u : StdSimplex d) :
    (posVals u).card = levelDim u + 1 :=
  (Nat.sub_add_cancel (Finset.Nonempty.card_pos (posVals_nonempty u))).symm

/-- Strictly decreasing enumeration of `posVals u`. -/
noncomputable def levelVal {d : ℕ} (u : StdSimplex d) (m : Fin (levelDim u + 1)) : NNReal :=
  ((posVals u).orderIsoOfFin (posVals_card_eq u) m.rev).1

lemma levelVal_mem {d : ℕ} (u : StdSimplex d) (m : Fin (levelDim u + 1)) :
    levelVal u m ∈ posVals u :=
  ((posVals u).orderIsoOfFin (posVals_card_eq u) m.rev).2

lemma levelVal_pos {d : ℕ} (u : StdSimplex d) (m : Fin (levelDim u + 1)) :
    0 < levelVal u m :=
  (Finset.mem_filter.mp (levelVal_mem u m)).2

lemma levelVal_strictAnti {d : ℕ} (u : StdSimplex d) :
    StrictAnti (levelVal u) := by
  intro a b hab
  have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
  exact ((posVals u).orderIsoOfFin (posVals_card_eq u)).strictMono hrev

lemma levelVal_surj {d : ℕ} (u : StdSimplex d) {c : NNReal} (hc : c ∈ posVals u) :
    ∃ m : Fin (levelDim u + 1), levelVal u m = c := by
  let e := (posVals u).orderIsoOfFin (posVals_card_eq u)
  refine ⟨(e.symm ⟨c, hc⟩).rev, ?_⟩
  simp [levelVal, e]

/-- Canonical superlevel set `{ a | levelVal u m ≤ u.1 a }`. -/
noncomputable def levelSet {d : ℕ} (u : StdSimplex d) (m : Fin (levelDim u + 1)) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter (fun a => levelVal u m ≤ u.1 a)

lemma levelSet_nonempty {d : ℕ} (u : StdSimplex d) (m : Fin (levelDim u + 1)) :
    (levelSet u m).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (levelVal_mem u m)).1
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha ▸ le_rfl⟩⟩

lemma levelSet_strictMono {d : ℕ} (u : StdSimplex d) :
    StrictMono (levelSet u) := by
  intro m₁ m₂ hm
  have hlt : levelVal u m₂ < levelVal u m₁ := levelVal_strictAnti u hm
  rw [Finset.lt_iff_ssubset, Finset.ssubset_iff_subset_ne]
  refine ⟨fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_univ a, le_trans (le_of_lt hlt) (Finset.mem_filter.mp ha).2⟩, ?_⟩
  intro heq
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (levelVal_mem u m₂)).1
  have hmem : a ∈ levelSet u m₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha ▸ le_rfl⟩
  rw [← heq] at hmem
  have hge := (Finset.mem_filter.mp hmem).2
  rw [ha] at hge
  exact not_lt_of_ge hge hlt

/-- Canonical weight of the `m`-th superlevel set. -/
noncomputable def levelWeightFun {d : ℕ} (u : StdSimplex d) (m : Fin (levelDim u + 1)) : NNReal :=
  ((levelSet u m).card : NNReal) *
    (levelVal u m - if hm : m.1 < levelDim u then levelVal u ⟨m.1 + 1, by omega⟩ else 0)

/-- The canonical index map `ι : [levelDim u] ↪ [d]` sending `m ↦ |levelSet u m| - 1`. -/
noncomputable def levelIdxHom {d : ℕ} (u : StdSimplex d) :
    SimplexCategory.mk (levelDim u) ⟶ SimplexCategory.mk d :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨(levelSet u m).card - 1, by
        have hle : (levelSet u m).card ≤ d + 1 := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (levelSet u m)
        have hpos : 0 < (levelSet u m).card := Finset.Nonempty.card_pos (levelSet_nonempty u m)
        omega⟩,
     fun m₁ m₂ hm => by
       show (levelSet u m₁).card - 1 ≤ (levelSet u m₂).card - 1
       exact Nat.sub_le_sub_right (Finset.card_le_card ((levelSet_strictMono u).monotone hm)) 1⟩

lemma levelIdxHom_inj {d : ℕ} (u : StdSimplex d) :
    Function.Injective (levelIdxHom u).toOrderHom := by
  have hstrict : StrictMono (levelIdxHom u).toOrderHom := by
    intro m₁ m₂ hm
    show (levelSet u m₁).card - 1 < (levelSet u m₂).card - 1
    have hlt := Finset.card_lt_card (levelSet_strictMono u hm)
    have hpos := Finset.Nonempty.card_pos (levelSet_nonempty u m₁)
    omega
  exact hstrict.injective

/-- On any antitone chamber containing `u`, `chamberSet π (levelIdxHom u m) = levelSet u m`. -/
lemma chamberSet_levelIdxHom {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (hu : u ∈ chamber π) (m : Fin (levelDim u + 1)) :
    chamberSet π ((levelIdxHom u).toOrderHom m) = levelSet u m := by
  have hcard : (chamberSet π ((levelIdxHom u).toOrderHom m)).card = (levelSet u m).card := by
    rw [chamberSet_card]
    have hpos : 0 < (levelSet u m).card := Finset.Nonempty.card_pos (levelSet_nonempty u m)
    change (levelSet u m).card - 1 + 1 = (levelSet u m).card
    omega
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard.symm)
  intro a ha
  by_contra hnot
  rw [mem_chamberSet] at ha
  have hlt : u.1 a < levelVal u m :=
    not_le.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
  have hsub : levelSet u m ⊂ chamberSet π ((levelIdxHom u).toOrderHom m) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun b hb => ?_, fun heq => hnot (heq ▸ (mem_chamberSet π _ a).mpr ha)⟩
    rw [mem_chamberSet]
    by_contra hgt
    have hle_idx : (π.symm a).1 ≤ (π.symm b).1 := by omega
    have hba : u.1 b ≤ u.1 a := by
      have := hu (π.symm a) (π.symm b) hle_idx
      simpa using this
    exact not_lt_of_ge (le_trans (Finset.mem_filter.mp hb).2 hba) hlt
  exact (not_lt_of_ge (le_of_eq hcard)) (Finset.card_lt_card hsub)

lemma chamberWeightFun_eq_levelWeightFun {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (hu : u ∈ chamber π) (m : Fin (levelDim u + 1)) :
    chamberWeightFun π u ((levelIdxHom u).toOrderHom m) = levelWeightFun u m := by
  generalize hk_def : (levelIdxHom u).toOrderHom m = k
  have hset : chamberSet π k = levelSet u m := hk_def ▸ chamberSet_levelIdxHom π u hu m
  have hpos_card : 0 < (levelSet u m).card := Finset.Nonempty.card_pos (levelSet_nonempty u m)
  have hk_val : k.1 = (levelSet u m).card - 1 := by
    rw [← hk_def]; rfl
  have hk_card : k.1 + 1 = (levelSet u m).card := by omega
  have huk : u.1 (π k) = levelVal u m := by
    have hmem : π k ∈ levelSet u m := by
      rw [← hset, mem_chamberSet]; simp
    have hge : levelVal u m ≤ u.1 (π k) := (Finset.mem_filter.mp hmem).2
    refine le_antisymm ?_ hge
    by_contra hgt
    have hlt : levelVal u m < u.1 (π k) := not_le.mp hgt
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (levelVal_mem u m)).1
    have ha_mem : a ∈ chamberSet π k := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha ▸ le_rfl⟩
    have ha_le : (π.symm a).1 ≤ k.1 := (mem_chamberSet π k a).mp ha_mem
    have hle' : u.1 (π k) ≤ u.1 a := by
      have := hu (π.symm a) k ha_le
      simpa using this
    rw [ha] at hle'
    exact not_lt_of_ge hle' hlt
  unfold chamberWeightFun levelWeightFun
  by_cases hm : m.1 < levelDim u
  · let m1 : Fin (levelDim u + 1) := ⟨m.1 + 1, by omega⟩
    have hm_lt : m < m1 := by show m.1 < m.1 + 1; omega
    have hcard_lt : (levelSet u m).card < (levelSet u m1).card :=
      Finset.card_lt_card (levelSet_strictMono u hm_lt)
    have hcard_le : (levelSet u m1).card ≤ d + 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (levelSet u m1)
    have hk_lt : k.1 < d := by omega
    rw [dif_pos hk_lt, dif_pos hm]
    congr 1
    · exact congrArg (fun n : ℕ => (n : NNReal)) hk_card
    · rw [huk]
      congr 1
      let k1 : Fin (d + 1) := ⟨k.1 + 1, by omega⟩
      change u.1 (π k1) = levelVal u m1
      have hk1_not : π k1 ∉ levelSet u m := by
        rw [← hset, mem_chamberSet]; simp [k1]
      have hk1_lt : u.1 (π k1) < levelVal u m :=
        not_le.mp (fun h => hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hk1_mem : π k1 ∈ levelSet u m1 := by
        have hset1 := chamberSet_levelIdxHom π u hu m1
        rw [← hset1]
        have hval : ((levelIdxHom u).toOrderHom m1).1 = (levelSet u m1).card - 1 := rfl
        have hle1 : (π.symm (π k1)).1 ≤ ((levelIdxHom u).toOrderHom m1).1 := by
          rw [Equiv.symm_apply_apply, hval]
          change k.1 + 1 ≤ (levelSet u m1).card - 1
          omega
        exact (mem_chamberSet π ((levelIdxHom u).toOrderHom m1) (π k1)).mpr hle1
      have hk1_ge : levelVal u m1 ≤ u.1 (π k1) := (Finset.mem_filter.mp hk1_mem).2
      refine le_antisymm ?_ hk1_ge
      by_contra hgt
      have hgt' : levelVal u m1 < u.1 (π k1) := not_le.mp hgt
      have hpos_val : 0 < u.1 (π k1) := lt_trans (levelVal_pos u _) hgt'
      obtain ⟨m', hm'⟩ := levelVal_surj u
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hpos_val⟩)
      have hlt1 : m.1 < m'.1 := by
        by_contra hle
        have hge1 : levelVal u m ≤ levelVal u m' := (levelVal_strictAnti u).antitone (by omega)
        rw [hm'] at hge1
        exact not_lt_of_ge hge1 hk1_lt
      have hlt2 : m'.1 < m.1 + 1 := by
        by_contra hge
        have hm1_le : m1 ≤ m' := by show m.1 + 1 ≤ m'.1; omega
        have hle2 : levelVal u m' ≤ levelVal u m1 := (levelVal_strictAnti u).antitone hm1_le
        rw [hm'] at hle2
        exact not_lt_of_ge hle2 hgt'
      omega
  · rw [dif_neg hm]
    by_cases hk_lt : k.1 < d
    · rw [dif_pos hk_lt]
      have hk1_zero : u.1 (π ⟨k.1 + 1, by omega⟩) = 0 := by
        by_contra hnz
        have hpos_val : 0 < u.1 (π ⟨k.1 + 1, by omega⟩) := pos_iff_ne_zero.mpr hnz
        obtain ⟨m', hm'⟩ := levelVal_surj u
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hpos_val⟩)
        have hnot : π ⟨k.1 + 1, Nat.succ_lt_succ hk_lt⟩ ∉ levelSet u m := by
          intro hmem
          rw [← hset, mem_chamberSet] at hmem
          simp only [Equiv.symm_apply_apply] at hmem
          omega
        have hlt : levelVal u m' < levelVal u m := by
          rw [hm']
          exact not_le.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hm_eq : m.1 = levelDim u := by omega
        have hm'_le : m' ≤ m := by show m'.1 ≤ m.1; omega
        exact not_lt_of_ge ((levelVal_strictAnti u).antitone hm'_le) hlt
      rw [huk, hk1_zero, tsub_zero]
      congr 1
      exact congrArg (fun n : ℕ => (n : NNReal)) hk_card
    · rw [dif_neg hk_lt, huk, tsub_zero]
      have hk_le_d : k.1 < d + 1 := k.2
      have hd_eq : d + 1 = (levelSet u m).card := by omega
      congr 1
      exact congrArg (fun n : ℕ => (n : NNReal)) hd_eq

lemma chamberWeightFun_eq_zero_of_not_mem_range {d : ℕ} (π : Equiv.Perm (Fin (d + 1)))
    (u : StdSimplex d) (hu : u ∈ chamber π) (k : Fin (d + 1))
    (hk : k ∉ Set.range (levelIdxHom u).toOrderHom) :
    chamberWeightFun π u k = 0 := by
  by_cases hpos : 0 < u.1 (π k)
  · obtain ⟨m, hm⟩ := levelVal_surj u
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hpos⟩)
    have hmem : π k ∈ chamberSet π ((levelIdxHom u).toOrderHom m) := by
      rw [chamberSet_levelIdxHom π u hu m]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm ▸ le_rfl⟩
    have hkle : k.1 ≤ ((levelIdxHom u).toOrderHom m).1 := by
      have := (mem_chamberSet π _ (π k)).mp hmem
      simpa using this
    have hkne : k ≠ (levelIdxHom u).toOrderHom m := fun h => hk ⟨m, h.symm⟩
    have hklt_idx : k.1 < ((levelIdxHom u).toOrderHom m).1 :=
      lt_of_le_of_ne hkle (fun h => hkne (Fin.ext h))
    have hm_lt : ((levelIdxHom u).toOrderHom m).1 < d + 1 := ((levelIdxHom u).toOrderHom m).2
    have hk_lt : k.1 < d := by omega
    have hk1_mem : π ⟨k.1 + 1, by omega⟩ ∈ levelSet u m := by
      rw [← chamberSet_levelIdxHom π u hu m, mem_chamberSet]
      simp only [Equiv.symm_apply_apply]
      omega
    have hk1_ge : u.1 (π k) ≤ u.1 (π ⟨k.1 + 1, by omega⟩) := by
      rw [← hm]; exact (Finset.mem_filter.mp hk1_mem).2
    unfold chamberWeightFun
    rw [dif_pos hk_lt, tsub_eq_zero_of_le hk1_ge, mul_zero]
  · have hz : u.1 (π k) = 0 := le_antisymm (not_lt.mp hpos) (zero_le _)
    unfold chamberWeightFun
    split_ifs with hk_lt
    · rw [hz, zero_tsub, mul_zero]
    · rw [hz, mul_zero]

/-- Canonical weights on the superlevel chain, summing to 1. -/
noncomputable def levelWeights {d : ℕ} (u : StdSimplex d) : StdSimplex (levelDim u) :=
  ⟨levelWeightFun u, by
    change ∑ m : Fin (levelDim u + 1), levelWeightFun u m = 1
    obtain ⟨π, hu⟩ := exists_chamber u
    have hsum := chamberWeightFun_sum π u hu
    rw [← hsum]
    symm
    calc
      ∑ k : Fin (d + 1), chamberWeightFun π u k
          = ∑ k ∈ Finset.univ.image (levelIdxHom u).toOrderHom, chamberWeightFun π u k := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              apply chamberWeightFun_eq_zero_of_not_mem_range π u hu k
              rintro ⟨m, rfl⟩
              exact hk (Finset.mem_image_of_mem _ (Finset.mem_univ m))
      _ = ∑ m : Fin (levelDim u + 1), chamberWeightFun π u ((levelIdxHom u).toOrderHom m) := by
            rw [Finset.sum_image (fun a _ b _ h => levelIdxHom_inj u h)]
            rfl
      _ = ∑ m : Fin (levelDim u + 1), levelWeightFun u m := by
            refine Finset.sum_congr rfl fun m _ => chamberWeightFun_eq_levelWeightFun π u hu m⟩

/-- The canonical level weights push forward along `levelIdxHom u` to `chamberWeights π u hu`. -/
lemma toTopMap_levelWeights {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (hu : u ∈ chamber π) :
    SimplexCategory.toTop.map (levelIdxHom u) (levelWeights u) = chamberWeights π u hu := by
  apply Subtype.ext
  funext k
  rw [toTopMap_apply]
  by_cases hmem : ∃ m : Fin (levelDim u + 1), (levelIdxHom u).toOrderHom m = k
  · rcases hmem with ⟨m, rfl⟩
    have hsing : Finset.univ.filter (fun m' : Fin (levelDim u + 1) =>
        (levelIdxHom u).toOrderHom m' = (levelIdxHom u).toOrderHom m) = {m} := by
      ext m'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => levelIdxHom_inj u h, fun h => h ▸ rfl⟩
    rw [hsing, Finset.sum_singleton]
    exact (chamberWeightFun_eq_levelWeightFun π u hu m).symm
  · have hemp : Finset.univ.filter (fun m' : Fin (levelDim u + 1) =>
        (levelIdxHom u).toOrderHom m' = k) = ∅ := by
      ext m'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      intro h
      exact hmem ⟨m', h⟩
    rw [hemp, Finset.sum_empty]
    exact (chamberWeightFun_eq_zero_of_not_mem_range π u hu k (by simpa [Set.mem_range] using hmem)).symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LevelSet
