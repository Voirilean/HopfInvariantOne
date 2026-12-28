import HopfInvariantOne.Specs.ReversePrism

/-!
# Higher-degree reverse-prism cochain homotopy (Hatcher §3.2, Theorem 3.11)

Proves `HopfInvariantOne.Specs.ReversePrism.HigherReverseHomotopy`:
on mod 2 singular cochains of degree `n + 2`, the dual reverse-prism operator
`H = reversePrismOp` satisfies
```
  ρ* φ + φ = δ (H φ) + H (δ φ),
```
which is the mod 2 specialization of Hatcher's prism identity
`∂P + P∂ = ρ − 1` in dimensions `≥ 1` (all orientation signs equal `1` in `ℤ/2`).

The proof computes the vertex action of the reverse-prism affine maps
`revPrismMap k : Δ^{n+1} → Δ^n`, shows that the relevant composite maps are
affine (hence determined by their values on the vertices of `StdSimplex`), and
cancels the double sum of face/prism composites against the prism/face
composites following Hatcher's pairing.  The two unpaired terms are the vertex
reversal `ρ` and the identity.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm.PrismHigher

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupCommAux
open HopfInvariantOne.Specs.ReversePrism

/-! ### Vertices of the standard simplex -/

private noncomputable def vtx (m : ℕ) (j : Fin (m + 1)) : StdSimplex m :=
  ⟨fun i : Fin (m + 1) => if i = j then (1 : NNReal) else 0, by
    change (∑ i : Fin (m + 1), (if i = j then (1 : NNReal) else 0)) = 1
    rw [Finset.sum_ite_eq']
    simp⟩

private lemma vtx_apply (m : ℕ) (j i : Fin (m + 1)) :
    (vtx m j).1 i = if i = j then 1 else 0 := by
  simp [vtx]

private lemma faceMap_coord_val {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex n) (j : Fin (n + 2)) :
    (faceMap i t).1 j =
      ∑ a : Fin (n + 1), if i.succAbove a = j then t.1 a else 0 := by
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

private lemma faceMap_vtx {n : ℕ} (i : Fin (n + 2)) (r : Fin (n + 1)) :
    faceMap i (vtx n r) = vtx (n + 1) (i.succAbove r) := by
  apply Subtype.ext
  funext j
  change (faceMap i (vtx n r)).1 j = (vtx (n + 1) (i.succAbove r)).1 j
  rw [faceMap_coord_val]
  simp only [vtx_apply]
  by_cases h : i.succAbove r = j
  · rw [if_pos h.symm]
    rw [Finset.sum_eq_single r]
    · simp [h]
    · intro a _ har
      have hne : i.succAbove a ≠ j := fun he =>
        har (Fin.succAbove_right_injective (he.trans h.symm))
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · rw [if_neg (fun hh => h hh.symm)]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases har : a = r
    · subst har; simp [h]
    · simp [har]

/-! ### Vertex map of the reverse prism -/

private def revVtxVal (n k r : ℕ) : ℕ :=
  if r < k then r else if r = k then k else if r ≤ n then n + k + 1 - r else k

private lemma revVtxVal_lt (n : ℕ) (k : Fin (n + 1)) (r : Fin (n + 2)) :
    revVtxVal n k.1 r.1 < n + 1 := by
  unfold revVtxVal
  split_ifs <;> omega

private def revVtx (n : ℕ) (k : Fin (n + 1)) (r : Fin (n + 2)) : Fin (n + 1) :=
  ⟨revVtxVal n k.1 r.1, revVtxVal_lt n k r⟩

@[simp] private lemma revVtx_val (n : ℕ) (k : Fin (n + 1)) (r : Fin (n + 2)) :
    (revVtx n k r).1 = revVtxVal n k.1 r.1 := rfl

private lemma succAbove_val {n : ℕ} (i : Fin (n + 2)) (r : Fin (n + 1)) :
    (i.succAbove r).1 = if r.1 < i.1 then r.1 else r.1 + 1 := by
  by_cases h : r.1 < i.1
  · have h' : r.castSucc < i := by
      show r.1 < i.1
      exact h
    rw [Fin.succAbove_of_castSucc_lt i r h', if_pos h]
    simp
  · have h' : i ≤ r.castSucc := by
      show i.1 ≤ r.1
      omega
    rw [Fin.succAbove_of_le_castSucc i r h', if_neg h]
    simp

private lemma eq_revVtxVal_iff (n : ℕ) (k : Fin (n + 1)) (r : Fin (n + 2))
    (m : Fin (n + 1)) :
    (m.1 = revVtxVal n k.1 r.1) ↔
      (m.1 < k.1 ∧ r.1 = m.1) ∨
      (m.1 = k.1 ∧ (r.1 = k.1 ∨ r.1 = n + 1)) ∨
      (k.1 < m.1 ∧ r.1 = n + k.1 + 1 - m.1) := by
  have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
  have hm : m.1 ≤ n := Nat.le_of_lt_succ m.2
  have hr : r.1 ≤ n + 1 := Nat.le_of_lt_succ r.2
  unfold revVtxVal
  by_cases h1 : r.1 < k.1
  · rw [if_pos h1]
    constructor
    · intro h; exact Or.inl ⟨by omega, h.symm⟩
    · rintro (⟨hmk, hrm⟩ | ⟨hmeq, _⟩ | ⟨hkm, _⟩)
      · exact hrm.symm
      · omega
      · omega
  · rw [if_neg h1]
    by_cases h2 : r.1 = k.1
    · rw [if_pos h2]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h, Or.inl h2⟩)
      · rintro (⟨hmk, hrm⟩ | ⟨hmeq, hk' | hlast⟩ | ⟨hkm, hre⟩)
        · omega
        · exact hmeq
        · omega
        · omega
    · rw [if_neg h2]
      by_cases h3 : r.1 ≤ n
      · rw [if_pos h3]
        constructor
        · intro h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · rintro (⟨hmk, hrm⟩ | ⟨hmeq, hk' | hlast⟩ | ⟨hkm, hre⟩)
          · omega
          · omega
          · omega
          · omega
      · rw [if_neg h3]
        have hrlast : r.1 = n + 1 := by omega
        constructor
        · intro h; exact Or.inr (Or.inl ⟨h, Or.inr hrlast⟩)
        · rintro (⟨hmk, hrm⟩ | ⟨hmeq, hk' | hlast⟩ | ⟨hkm, hre⟩)
          · omega
          · exact hmeq
          · omega
          · omega

private lemma revPrismCoord_vtx {n : ℕ} (k : Fin (n + 1)) (r : Fin (n + 2))
    (m : Fin (n + 1)) :
    revPrismCoord k (vtx (n + 1) r) m =
      if m.1 = revVtxVal n k.1 r.1 then 1 else 0 := by
  have hiff := eq_revVtxVal_iff n k r m
  have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
  have hm_lt : m.1 ≤ n := Nat.le_of_lt_succ m.2
  by_cases hm : m.1 < k.1
  · rw [revPrismCoord_of_lt hm]
    change (vtx (n + 1) r).1 ⟨m.1, Nat.lt_succ_of_lt m.2⟩ = _
    rw [vtx_apply]
    have hcond : (⟨m.1, Nat.lt_succ_of_lt m.2⟩ : Fin (n + 2)) = r ↔
        m.1 = revVtxVal n k.1 r.1 := by
      rw [hiff]
      constructor
      · intro h
        exact Or.inl ⟨hm, (congrArg Fin.val h).symm⟩
      · rintro (⟨_, hrm⟩ | ⟨hmeq, _⟩ | ⟨hkm, _⟩)
        · exact Fin.ext (by simpa using hrm.symm)
        · omega
        · omega
    by_cases h : (⟨m.1, Nat.lt_succ_of_lt m.2⟩ : Fin (n + 2)) = r
    · rw [if_pos h, if_pos (hcond.mp h)]
    · rw [if_neg h, if_neg (fun hh => h (hcond.mpr hh))]
  · by_cases hm2 : m.1 = k.1
    · have hmk : m = k := Fin.ext hm2
      rw [hmk] at hiff ⊢
      rw [revPrismCoord_of_eq rfl]
      change (vtx (n + 1) r).1 ⟨k.1, Nat.lt_succ_of_lt k.2⟩ +
        (vtx (n + 1) r).1 (Fin.last (n + 1)) = _
      rw [vtx_apply, vtx_apply]
      have hiffk : (k.1 = revVtxVal n k.1 r.1) ↔
          (r = ⟨k.1, Nat.lt_succ_of_lt k.2⟩ ∨ r = Fin.last (n + 1)) := by
        rw [hiff]
        constructor
        · rintro (⟨hlt, _⟩ | ⟨_, hrk | hrn⟩ | ⟨hgt, _⟩)
          · omega
          · left; exact Fin.ext (by simpa using hrk)
          · right; exact Fin.ext (by simpa using hrn)
          · omega
        · rintro (hr | hr)
          · exact Or.inr (Or.inl ⟨rfl, Or.inl (by simpa using congrArg Fin.val hr)⟩)
          · exact Or.inr (Or.inl ⟨rfl, Or.inr (by simpa using congrArg Fin.val hr)⟩)
      let kf : Fin (n + 2) := ⟨k.1, Nat.lt_succ_of_lt k.2⟩
      let lf : Fin (n + 2) := Fin.last (n + 1)
      have hkl_ne : kf ≠ lf := by
        intro hh
        have hv := congrArg Fin.val hh
        simp [kf, lf] at hv
        omega
      by_cases h1 : r = kf
      · have hlast_ne : r ≠ lf := fun hh => hkl_ne (h1.symm.trans hh)
        have hcond : k.1 = revVtxVal n k.1 r.1 := hiffk.mpr (Or.inl h1)
        have hA : kf = r := h1.symm
        have hB : ¬ (lf = r) := fun hh => hlast_ne hh.symm
        rw [if_pos hA, if_neg hB, if_pos hcond]
        norm_num
      · by_cases h2 : r = lf
        · have hcond : k.1 = revVtxVal n k.1 r.1 := hiffk.mpr (Or.inr h2)
          have hA : ¬ (kf = r) := fun hh => h1 hh.symm
          have hB : lf = r := h2.symm
          rw [if_neg hA, if_pos hB, if_pos hcond]
          norm_num
        · have hcond : ¬ (k.1 = revVtxVal n k.1 r.1) :=
            fun hh => (hiffk.mp hh).elim h1 h2
          have hA : ¬ (kf = r) := fun hh => h1 hh.symm
          have hB : ¬ (lf = r) := fun hh => h2 hh.symm
          rw [if_neg hA, if_neg hB, if_neg hcond]
          norm_num
    · have hgt : k.1 < m.1 := by omega
      rw [revPrismCoord_of_gt hgt]
      change (vtx (n + 1) r).1 ⟨n + k.1 + 1 - m.1, by
          have _ : m.1 ≤ n := Nat.le_of_lt_succ m.2
          have _ : k.1 ≤ n := Nat.le_of_lt_succ k.2
          have hlen : (SimplexCategory.mk (n + 1)).len = n + 1 := rfl
          omega⟩ = _
      rw [vtx_apply]
      have hcond : (⟨n + k.1 + 1 - m.1, by
          have _ : m.1 ≤ n := Nat.le_of_lt_succ m.2
          have _ : k.1 ≤ n := Nat.le_of_lt_succ k.2
          have hlen : (SimplexCategory.mk (n + 1)).len = n + 1 := rfl
          omega⟩ : Fin (n + 2)) = r ↔
          m.1 = revVtxVal n k.1 r.1 := by
        rw [hiff]
        constructor
        · intro h
          exact Or.inr (Or.inr ⟨hgt, (congrArg Fin.val h).symm⟩)
        · rintro (⟨hlt, _⟩ | ⟨hmeq, _⟩ | ⟨_, hre⟩)
          · omega
          · omega
          · exact Fin.ext (by simpa using hre.symm)
      by_cases h : (⟨n + k.1 + 1 - m.1, by
          have _ : m.1 ≤ n := Nat.le_of_lt_succ m.2
          have _ : k.1 ≤ n := Nat.le_of_lt_succ k.2
          have hlen : (SimplexCategory.mk (n + 1)).len = n + 1 := rfl
          omega⟩ : Fin (n + 2)) = r
      · rw [if_pos h, if_pos (hcond.mp h)]
      · rw [if_neg h, if_neg (fun hh => h (hcond.mpr hh))]

private lemma revPrismMap_vtx {n : ℕ} (k : Fin (n + 1)) (r : Fin (n + 2)) :
    revPrismMap k (vtx (n + 1) r) = vtx n (revVtx n k r) := by
  apply Subtype.ext
  funext m
  change revPrismCoord k (vtx (n + 1) r) m = (vtx n (revVtx n k r)).1 m
  rw [revPrismCoord_vtx, vtx_apply]
  by_cases h : m = revVtx n k r
  · have hval : m.1 = revVtxVal n k.1 r.1 := by
      rw [h]
      exact revVtx_val n k r
    rw [if_pos hval, if_pos h]
  · rw [if_neg h, if_neg (by intro hh; apply h; exact Fin.ext hh)]

/-! ### Affineness -/

private def Aff {m k : ℕ} (f : C(StdSimplex m, StdSimplex k)) : Prop :=
  ∀ (t : StdSimplex m) (j : Fin (k + 1)),
    (f t).1 j = ∑ r : Fin (m + 1), t.1 r * (f (vtx m r)).1 j

private lemma affine_faceMap {n : ℕ} (i : Fin (n + 2)) : Aff (faceMap i) := by
  intro t j
  rw [faceMap_coord_val]
  simp only [faceMap_vtx, vtx_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : i.succAbove a = j
  · have h' : j = i.succAbove a := h.symm
    rw [if_pos h, if_pos h']
    simp
  · have h' : j ≠ i.succAbove a := fun hh => h hh.symm
    rw [if_neg h, if_neg h']
    simp

private lemma affine_revPrismMap {n : ℕ} (k : Fin (n + 1)) : Aff (revPrismMap k) := by
  intro t j
  change revPrismCoord k t j =
    ∑ r : Fin (n + 2), t.1 r * revPrismCoord k (vtx (n + 1) r) j
  have hsum : (∑ r : Fin (n + 2), t.1 r * revPrismCoord k (vtx (n + 1) r) j) =
      ∑ r : Fin (n + 2), t.1 r * (if j.1 = revVtxVal n k.1 r.1 then 1 else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [revPrismCoord_vtx]
  rw [hsum]
  have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
  have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
  by_cases hjk : j.1 < k.1
  · rw [revPrismCoord_of_lt hjk]
    change t.1 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = _
    have hinv : ∀ r : Fin (n + 2),
        (j.1 = revVtxVal n k.1 r.1) ↔ (r = ⟨j.1, by omega⟩) := by
      intro r
      rw [eq_revVtxVal_iff n k r j]
      constructor
      · rintro (⟨_, hrm⟩ | ⟨hmeq, _⟩ | ⟨hkm, _⟩)
        · exact Fin.ext hrm
        · omega
        · omega
      · intro hr
        subst hr
        exact Or.inl ⟨hjk, rfl⟩
    simp_rw [hinv]
    rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hcontra
      exact absurd (Finset.mem_univ _) hcontra
  · by_cases hjeq : j.1 = k.1
    · rw [revPrismCoord_of_eq hjeq]
      change t.1 ⟨k.1, Nat.lt_succ_of_lt k.2⟩ + t.1 (Fin.last (n + 1)) = _
      have hiff : ∀ r : Fin (n + 2),
          (j.1 = revVtxVal n k.1 r.1) ↔
            (r = (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (n + 2)) ∨ r = Fin.last (n + 1)) := by
        intro r
        rw [eq_revVtxVal_iff n k r j]
        rw [hjeq]
        constructor
        · rintro (⟨hlt, _⟩ | ⟨_, hrk | hrn⟩ | ⟨hgt, _⟩)
          · omega
          · left; exact Fin.ext (by simpa using hrk)
          · right; exact Fin.ext (by simpa using hrn)
          · omega
        · rintro (hr | hr)
          · exact Or.inr (Or.inl ⟨rfl, Or.inl (by simpa using congrArg Fin.val hr)⟩)
          · exact Or.inr (Or.inl ⟨rfl, Or.inr (by simpa using congrArg Fin.val hr)⟩)
      simp_rw [hiff]
      -- rewrite indicator into sum over filter
      rw [show (∑ r : Fin (n + 2), t.1 r *
            (if (r = (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (n + 2)) ∨
                  r = Fin.last (n + 1)) then (1 : NNReal) else 0)) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 2) =>
            r = (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (n + 2)) ∨ r = Fin.last (n + 1)),
            t.1 r * 1 from by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : r = (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (n + 2)) ∨ r = Fin.last (n + 1)
        · simp [h]
        · simp [h]]
      have hset : (Finset.univ.filter (fun r : Fin (n + 2) =>
          r = (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (n + 2)) ∨ r = Fin.last (n + 1))) =
          ({⟨k.1, Nat.lt_succ_of_lt k.2⟩, Fin.last (n + 1)} : Finset (Fin (n + 2))) := by
        ext r; simp
      rw [hset, Finset.sum_pair]
      · simp [add_comm]
      · intro hh
        have hv := congrArg Fin.val hh
        simp at hv
        omega
    · have hjgt : k.1 < j.1 := by omega
      rw [revPrismCoord_of_gt hjgt]
      change t.1 ⟨n + k.1 + 1 - j.1, by
          have _ : j.1 ≤ n := Nat.le_of_lt_succ j.2
          have _ : k.1 ≤ n := Nat.le_of_lt_succ k.2
          have hlen : (SimplexCategory.mk (n + 1)).len = n + 1 := rfl
          omega⟩ = _
      have hinv : ∀ r : Fin (n + 2),
          (j.1 = revVtxVal n k.1 r.1) ↔
            (r = ⟨n + k.1 + 1 - j.1, by
              have _ : j.1 ≤ n := Nat.le_of_lt_succ j.2
              have _ : k.1 ≤ n := Nat.le_of_lt_succ k.2
              have hlen : (SimplexCategory.mk (n + 1)).len = n + 1 := rfl
              omega⟩) := by
        intro r
        rw [eq_revVtxVal_iff n k r j]
        constructor
        · rintro (⟨hlt, _⟩ | ⟨hmeq, _⟩ | ⟨_, hre⟩)
          · omega
          · omega
          · exact Fin.ext hre
        · intro hr
          subst hr
          exact Or.inr (Or.inr ⟨hjgt, rfl⟩)
      simp_rw [hinv]
      rw [Finset.sum_eq_single ⟨n + k.1 + 1 - j.1, by
              have _ : j.1 ≤ n := Nat.le_of_lt_succ j.2
              have _ : k.1 ≤ n := Nat.le_of_lt_succ k.2
              have hlen : (SimplexCategory.mk (n + 1)).len = n + 1 := rfl
              omega⟩]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hcontra
        exact absurd (Finset.mem_univ _) hcontra

private lemma Aff.comp {a b c : ℕ} {f : C(StdSimplex a, StdSimplex b)}
    {g : C(StdSimplex b, StdSimplex c)} (hf : Aff f) (hg : Aff g) : Aff (g.comp f) := by
  intro t j
  change (g (f t)).1 j = ∑ r : Fin (a + 1), t.1 r * (g (f (vtx a r))).1 j
  rw [hg (f t) j]
  calc
    (∑ s : Fin (b + 1), (f t).1 s * (g (vtx b s)).1 j)
        = ∑ s : Fin (b + 1), (∑ r : Fin (a + 1), t.1 r * (f (vtx a r)).1 s) *
            (g (vtx b s)).1 j := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hf t s]
    _ = ∑ s : Fin (b + 1), ∑ r : Fin (a + 1),
          t.1 r * ((f (vtx a r)).1 s * (g (vtx b s)).1 j) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
    _ = ∑ r : Fin (a + 1), ∑ s : Fin (b + 1),
          t.1 r * ((f (vtx a r)).1 s * (g (vtx b s)).1 j) := Finset.sum_comm
    _ = ∑ r : Fin (a + 1), t.1 r *
          (∑ s : Fin (b + 1), (f (vtx a r)).1 s * (g (vtx b s)).1 j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ r : Fin (a + 1), t.1 r * (g (f (vtx a r))).1 j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          rw [hg (f (vtx a r)) j]

private lemma eq_of_vtx_eq {m k : ℕ} {f g : C(StdSimplex m, StdSimplex k)}
    (hf : Aff f) (hg : Aff g) (h : ∀ r, f (vtx m r) = g (vtx m r)) : f = g := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext j
  change (f t).1 j = (g t).1 j
  rw [hf t j, hg t j]
  exact Finset.sum_congr rfl fun r _ => by rw [h r]


/-! ### Vertex action of reversal and identity -/

private lemma reverseMap_vtx (m : ℕ) (r : Fin (m + 1)) :
    reverseMap m (vtx m r) = vtx m r.rev := by
  apply Subtype.ext
  funext j
  change (reverseFun m (vtx m r)).1 j = (vtx m r.rev).1 j
  simp only [reverseFun, vtx_apply]
  have hiff : (j.rev = r) ↔ (j = r.rev) := by
    constructor
    · intro h; rw [← h, Fin.rev_rev]
    · intro h; rw [h, Fin.rev_rev]
  by_cases h : j.rev = r
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh))]

private lemma affine_id (m : ℕ) : Aff (ContinuousMap.id (StdSimplex m)) := by
  intro t j
  change t.1 j = ∑ r : Fin (m + 1), t.1 r * (vtx m r).1 j
  simp only [vtx_apply]
  have hsum : (∑ r : Fin (m + 1), t.1 r * (if j = r then (1 : NNReal) else 0)) =
      ∑ r : Fin (m + 1), (if r = j then t.1 r else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r = j
    · subst h; simp
    · have h' : j ≠ r := fun hh => h hh.symm
      simp [h, h']
  rw [hsum]
  rw [Finset.sum_ite_eq']
  simp

private lemma affine_reverseMap (m : ℕ) : Aff (reverseMap m) := by
  intro t j
  change (reverseFun m t).1 j =
    ∑ r : Fin (m + 1), t.1 r * (reverseMap m (vtx m r)).1 j
  simp only [reverseFun, reverseMap_vtx, vtx_apply]
  have hsum : (∑ r : Fin (m + 1), t.1 r * (if j = r.rev then (1 : NNReal) else 0)) =
      ∑ r : Fin (m + 1), (if r = j.rev then t.1 r else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : (j = r.rev) ↔ (r = j.rev) := by
      constructor
      · intro h; rw [h, Fin.rev_rev]
      · intro h; rw [h, Fin.rev_rev]
    by_cases h : j = r.rev
    · rw [if_pos h, if_pos (hiff.mp h)]
      simp
    · have h' : r ≠ j.rev := fun hh => h (hiff.mpr hh)
      rw [if_neg h, if_neg h']
      simp
  rw [hsum]
  rw [Finset.sum_ite_eq']
  simp

/-! ### Composite maps and their vertex identities -/

private noncomputable def cA {n : ℕ} (i : Fin (n + 3)) (k : Fin (n + 2)) :
    C(StdSimplex (n + 2), StdSimplex (n + 2)) :=
  (faceMap (n := n + 1) i).comp (revPrismMap (n := n + 1) k)

private noncomputable def cB {n : ℕ} (j : Fin (n + 3)) (a : Fin (n + 4)) :
    C(StdSimplex (n + 2), StdSimplex (n + 2)) :=
  (revPrismMap (n := n + 2) j).comp (faceMap (n := n + 2) a)

private lemma aff_cA {n : ℕ} (i : Fin (n + 3)) (k : Fin (n + 2)) : Aff (cA i k) :=
  Aff.comp (affine_revPrismMap k) (affine_faceMap i)

private lemma aff_cB {n : ℕ} (j : Fin (n + 3)) (a : Fin (n + 4)) : Aff (cB j a) :=
  Aff.comp (affine_faceMap a) (affine_revPrismMap j)

private lemma cA_vtx {n : ℕ} (i : Fin (n + 3)) (k : Fin (n + 2)) (r : Fin (n + 3)) :
    cA i k (vtx (n + 2) r) = vtx (n + 2) (i.succAbove (revVtx (n + 1) k r)) := by
  change faceMap (n := n + 1) i (revPrismMap (n := n + 1) k (vtx (n + 2) r)) = _
  rw [revPrismMap_vtx, faceMap_vtx]

private lemma cB_vtx {n : ℕ} (j : Fin (n + 3)) (a : Fin (n + 4)) (r : Fin (n + 3)) :
    cB j a (vtx (n + 2) r) = vtx (n + 2) (revVtx (n + 2) j (a.succAbove r)) := by
  change revPrismMap (n := n + 2) j (faceMap (n := n + 2) a (vtx (n + 2) r)) = _
  rw [faceMap_vtx, revPrismMap_vtx]

private lemma cA_eq_cB_of_le {n : ℕ} (i : Fin (n + 3)) (k : Fin (n + 2))
    (h : i.1 ≤ k.1) :
    cA i k = cB (n := n) ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
  apply eq_of_vtx_eq (aff_cA i k) (aff_cB _ _)
  intro r
  rw [cA_vtx, cB_vtx]
  apply congrArg (vtx (n + 2))
  apply Fin.ext
  simp only [succAbove_val, revVtx_val, revVtxVal]
  split_ifs <;> omega

private lemma cA_eq_cB_of_gt {n : ℕ} (i : Fin (n + 3)) (k : Fin (n + 2))
    (h : k.1 < i.1) :
    cA i k = cB (n := n) ⟨k.1, by omega⟩ ⟨n + 3 + k.1 - i.1, by omega⟩ := by
  apply eq_of_vtx_eq (aff_cA i k) (aff_cB _ _)
  intro r
  rw [cA_vtx, cB_vtx]
  apply congrArg (vtx (n + 2))
  apply Fin.ext
  simp only [succAbove_val, revVtx_val, revVtxVal]
  split_ifs <;> omega

private lemma cB_diag_eq {n : ℕ} (j : Fin (n + 3)) (hj : 1 ≤ j.1) :
    cB (n := n) j ⟨j.1, by omega⟩ =
      cB (n := n) ⟨j.1 - 1, by omega⟩ ⟨n + 3, by omega⟩ := by
  apply eq_of_vtx_eq (aff_cB _ _) (aff_cB _ _)
  intro r
  rw [cB_vtx, cB_vtx]
  apply congrArg (vtx (n + 2))
  apply Fin.ext
  simp only [succAbove_val, revVtx_val, revVtxVal]
  split_ifs <;> omega

private lemma cB_zero_zero {n : ℕ} :
    cB (n := n) (0 : Fin (n + 3)) (0 : Fin (n + 4)) = reverseMap (n + 2) := by
  apply eq_of_vtx_eq (aff_cB _ _) (affine_reverseMap (n + 2))
  intro r
  rw [cB_vtx, reverseMap_vtx]
  apply congrArg (vtx (n + 2))
  apply Fin.ext
  rw [revVtx_val]
  have hs : (Fin.succAbove (0 : Fin (n + 4)) r).1 = r.1 + 1 := by
    rw [succAbove_val]
    simp
  rw [hs]
  rw [Fin.val_rev]
  have hz : ((0 : Fin (n + 3)) : ℕ) = 0 := by simp
  rw [hz]
  have hval : revVtxVal (n + 2) 0 (r.1 + 1) = n + 2 - r.1 := by
    unfold revVtxVal
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hr : r.1 = n + 2
    · rw [if_neg (by omega)]
      omega
    · rw [if_pos (by omega)]
      omega
  rw [hval]
  omega

private lemma cB_last_last {n : ℕ} :
    cB (n := n) ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ =
      ContinuousMap.id (StdSimplex (n + 2)) := by
  apply eq_of_vtx_eq (aff_cB _ _) (affine_id (n + 2))
  intro r
  rw [cB_vtx]
  change vtx (n + 2) (revVtx (n + 2) ⟨n + 2, by omega⟩
      ((⟨n + 3, by omega⟩ : Fin (n + 4)).succAbove r)) = vtx (n + 2) r
  apply congrArg (vtx (n + 2))
  apply Fin.ext
  simp only [succAbove_val, revVtx_val, revVtxVal]
  split_ifs <;> omega


/-! ### Combinatorial sum identity -/

private noncomputable def revAIdx {n : ℕ} (k : Fin (n + 2)) (i : Fin (n + 3)) : Fin (n + 4) :=
  if h : k.1 < i.1 then ⟨n + 3 + k.1 - i.1, by omega⟩ else 0

private lemma revAIdx_of_lt {n : ℕ} {k : Fin (n + 2)} {i : Fin (n + 3)}
    (h : k.1 < i.1) :
    revAIdx k i = ⟨n + 3 + k.1 - i.1, by omega⟩ := by
  unfold revAIdx
  rw [dif_pos h]

private lemma prism_sum_identity {n : ℕ}
    (A : Fin (n + 3) → Fin (n + 2) → ZMod 2)
    (B : Fin (n + 3) → Fin (n + 4) → ZMod 2)
    (hA1 : ∀ (i : Fin (n + 3)) (k : Fin (n + 2)), i.1 ≤ k.1 →
      A i k = B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
    (hA2 : ∀ (i : Fin (n + 3)) (k : Fin (n + 2)), k.1 < i.1 →
      A i k = B ⟨k.1, by omega⟩ (revAIdx k i))
    (hB3 : ∀ (j : Fin (n + 3)), 1 ≤ j.1 →
      B j ⟨j.1, by omega⟩ = B ⟨j.1 - 1, by omega⟩ ⟨n + 3, by omega⟩) :
    (∑ i : Fin (n + 3), ∑ k : Fin (n + 2), A i k) +
        (∑ j : Fin (n + 3), ∑ a : Fin (n + 4), B j a)
      = B (0 : Fin (n + 3)) (0 : Fin (n + 4)) +
        B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := by
  classical
  let A1 : ZMod 2 := ∑ i : Fin (n + 3),
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => i.1 ≤ k.1), A i k
  let A2 : ZMod 2 := ∑ i : Fin (n + 3),
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => k.1 < i.1), A i k
  let B1 : ZMod 2 := ∑ j : Fin (n + 3),
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => a.1 < j.1), B j a
  let B2 : ZMod 2 := ∑ j : Fin (n + 3),
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => j.1 < a.1 ∧ a.1 < n + 3), B j a
  let B3 : ZMod 2 := ∑ j : Fin (n + 3), B j ⟨j.1, by omega⟩
  let B4 : ZMod 2 := ∑ j : Fin (n + 3), B j ⟨n + 3, by omega⟩
  -- Split the A-sum
  have hA_split : (∑ i : Fin (n + 3), ∑ k : Fin (n + 2), A i k) = A1 + A2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (n + 2) => i.1 ≤ k.1) (fun k => A i k)
    rw [← hsplit]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  -- Split the B-sum
  have hB_term : ∀ (j : Fin (n + 3)) (a : Fin (n + 4)),
      (if a.1 < j.1 then B j a else 0) +
      (if j.1 < a.1 ∧ a.1 < n + 3 then B j a else 0) +
      (if a = (⟨j.1, by omega⟩ : Fin (n + 4)) then B j a else 0) +
      (if a = (⟨n + 3, by omega⟩ : Fin (n + 4)) then B j a else 0)
      = B j a := by
    intro j a
    have ha : a.1 ≤ n + 3 := Nat.le_of_lt_succ a.2
    have hj : j.1 ≤ n + 2 := Nat.le_of_lt_succ j.2
    by_cases h1 : a.1 < j.1
    · have h2 : ¬ (j.1 < a.1 ∧ a.1 < n + 3) := by omega
      have h3 : a ≠ (⟨j.1, by omega⟩ : Fin (n + 4)) := by
        intro h
        have hv : a.1 = j.1 := congrArg Fin.val h
        omega
      have h4 : a ≠ (⟨n + 3, by omega⟩ : Fin (n + 4)) := by
        intro h
        have hv : a.1 = n + 3 := congrArg Fin.val h
        omega
      rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4]
      ring
    · by_cases h2 : a.1 = j.1
      · have haeq : a = (⟨j.1, by omega⟩ : Fin (n + 4)) := Fin.ext h2
        have h3 : ¬ (j.1 < a.1 ∧ a.1 < n + 3) := by omega
        have h4 : a ≠ (⟨n + 3, by omega⟩ : Fin (n + 4)) := by
          intro h
          have hv : a.1 = n + 3 := congrArg Fin.val h
          omega
        rw [if_neg h1, if_neg h3, if_pos haeq, if_neg h4]
        ring
      · by_cases h3 : a.1 < n + 3
        · have hlt : j.1 < a.1 := by omega
          have h4 : a ≠ (⟨j.1, by omega⟩ : Fin (n + 4)) := by
            intro h
            have hv : a.1 = j.1 := congrArg Fin.val h
            omega
          have h5 : a ≠ (⟨n + 3, by omega⟩ : Fin (n + 4)) := by
            intro h
            have hv : a.1 = n + 3 := congrArg Fin.val h
            omega
          rw [if_neg h1, if_pos ⟨hlt, h3⟩, if_neg h4, if_neg h5]
          ring
        · have hlast : a.1 = n + 3 := by omega
          have haeq : a = (⟨n + 3, by omega⟩ : Fin (n + 4)) := Fin.ext hlast
          have h4 : a ≠ (⟨j.1, by omega⟩ : Fin (n + 4)) := by
            intro h
            have hv : a.1 = j.1 := congrArg Fin.val h
            omega
          have hlt : ¬ (j.1 < a.1 ∧ a.1 < n + 3) := by omega
          rw [if_neg h1, if_neg hlt, if_neg h4, if_pos haeq]
          ring
  have hB_split : (∑ j : Fin (n + 3), ∑ a : Fin (n + 4), B j a) = B1 + B2 + B3 + B4 := by
    have hstep : ∀ j : Fin (n + 3), (∑ a : Fin (n + 4), B j a) =
        (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => a.1 < j.1), B j a) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => j.1 < a.1 ∧ a.1 < n + 3), B j a) +
        B j ⟨j.1, by omega⟩ + B j ⟨n + 3, by omega⟩ := by
      intro j
      have hsingle1 : B j (⟨j.1, by omega⟩ : Fin (n + 4)) =
          ∑ a : Fin (n + 4),
            if a = (⟨j.1, by omega⟩ : Fin (n + 4)) then B j a else 0 := by
        rw [Finset.sum_ite_eq']
        simp
      have hsingle2 : B j (⟨n + 3, by omega⟩ : Fin (n + 4)) =
          ∑ a : Fin (n + 4),
            if a = (⟨n + 3, by omega⟩ : Fin (n + 4)) then B j a else 0 := by
        rw [Finset.sum_ite_eq']
        simp
      rw [Finset.sum_filter, Finset.sum_filter, hsingle1, hsingle2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (hB_term j a).symm
    calc
      (∑ j : Fin (n + 3), ∑ a : Fin (n + 4), B j a)
          = ∑ j : Fin (n + 3),
              ((∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => a.1 < j.1), B j a) +
               (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => j.1 < a.1 ∧ a.1 < n + 3), B j a) +
               B j ⟨j.1, by omega⟩ + B j ⟨n + 3, by omega⟩) := by
            exact Finset.sum_congr rfl fun j _ => hstep j
      _ = B1 + B2 + B3 + B4 := by
            simp only [Finset.sum_add_distrib, B1, B2, B3, B4]
  -- A1 = B1
  have hA1_eq : A1 = B1 := by
    have h1 : A1 =
        ∑ i : Fin (n + 3), ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => i.1 ≤ k.1),
          B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hA1 i k (Finset.mem_filter.mp hk).2
    have h2 : (∑ i : Fin (n + 3),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => i.1 ≤ k.1),
          B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩) =
        ∑ k : Fin (n + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => i.1 ≤ k.1),
          B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
      refine Finset.sum_comm' (s := Finset.univ)
        (t := fun i : Fin (n + 3) =>
          Finset.univ.filter (fun k : Fin (n + 2) => i.1 ≤ k.1))
        (t' := Finset.univ)
        (s' := fun k : Fin (n + 2) =>
          Finset.univ.filter (fun i : Fin (n + 3) => i.1 ≤ k.1)) ?_
      intro x y
      simp
    have h3 : (∑ k : Fin (n + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => i.1 ≤ k.1),
          B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩) = B1 := by
      let F : Fin (n + 3) → ZMod 2 := fun j =>
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => a.1 < j.1), B j a
      change (∑ k : Fin (n + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => i.1 ≤ k.1),
          B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩) = ∑ j : Fin (n + 3), F j
      have hF0 : F 0 = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hlt := (Finset.mem_filter.mp ha).2
        have h0 : ((0 : Fin (n + 3)) : ℕ) = 0 := by simp
        rw [h0] at hlt
        omega
      have hkey := Fin.sum_univ_succAbove F (0 : Fin (n + 3))
      rw [hF0, zero_add] at hkey
      change (∑ k : Fin (n + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => i.1 ≤ k.1),
          B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩) = ∑ j : Fin (n + 3), F j
      rw [hkey]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.succAbove_zero_apply]
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => i.1 ≤ k.1),
          B (Fin.succ k) ⟨i.1, by omega⟩) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => a.1 < (Fin.succ k).1),
          B (Fin.succ k) a
      refine Finset.sum_nbij (fun i : Fin (n + 3) => (⟨i.1, by omega⟩ : Fin (n + 4))) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [Fin.val_succ]
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro a ha
        simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha
        refine ⟨⟨a.1, by omega⟩, ?_, ?_⟩
        · simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          simp only [Fin.val_succ] at ha
          omega
        · apply Fin.ext
          simp
      · intro i _
        rfl
    rw [h1, h2, h3]
  -- A2 = B2
  have hA2_eq : A2 = B2 := by
    have h1 : A2 =
        ∑ i : Fin (n + 3), ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => k.1 < i.1),
          B ⟨k.1, by omega⟩ (revAIdx k i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hA2 i k (Finset.mem_filter.mp hk).2
    have h2 : (∑ i : Fin (n + 3),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => k.1 < i.1),
          B ⟨k.1, by omega⟩ (revAIdx k i)) =
        ∑ k : Fin (n + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => k.1 < i.1),
          B ⟨k.1, by omega⟩ (revAIdx k i) := by
      refine Finset.sum_comm' (s := Finset.univ)
        (t := fun i : Fin (n + 3) =>
          Finset.univ.filter (fun k : Fin (n + 2) => k.1 < i.1))
        (t' := Finset.univ)
        (s' := fun k : Fin (n + 2) =>
          Finset.univ.filter (fun i : Fin (n + 3) => k.1 < i.1)) ?_
      intro x y
      simp
    have h3 : (∑ k : Fin (n + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => k.1 < i.1),
          B ⟨k.1, by omega⟩ (revAIdx k i)) = B2 := by
      change _ = ∑ j : Fin (n + 3),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => j.1 < a.1 ∧ a.1 < n + 3), B j a
      have hlast : (∑ a ∈ Finset.univ.filter
          (fun a : Fin (n + 4) => (Fin.last (n + 2)).1 < a.1 ∧ a.1 < n + 3),
          B (Fin.last (n + 2)) a) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have h := (Finset.mem_filter.mp ha).2
        simp only [Fin.val_last] at h
        omega
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => k.1 < i.1),
          B ⟨k.1, by omega⟩ (revAIdx k i)) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 4) => k.1 < a.1 ∧ a.1 < n + 3),
          B k.castSucc a
      refine Finset.sum_nbij (fun i : Fin (n + 3) => revAIdx k i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [revAIdx_of_lt hi]
        simp only [Fin.val_mk]
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi₁ hi₂
        change revAIdx k i₁ = revAIdx k i₂ at h
        rw [revAIdx_of_lt hi₁, revAIdx_of_lt hi₂] at h
        apply Fin.ext
        have hv : n + 3 + k.1 - i₁.1 = n + 3 + k.1 - i₂.1 := by
          simpa only [Fin.val_mk] using congrArg Fin.val h
        omega
      · intro a ha
        simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha
        have hki : k.1 < n + 3 + k.1 - a.1 := by omega
        have hbound : n + 3 + k.1 - a.1 < n + 3 := by omega
        refine ⟨⟨n + 3 + k.1 - a.1, hbound⟩, ?_, ?_⟩
        · simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact hki
        · change revAIdx k ⟨n + 3 + k.1 - a.1, hbound⟩ = a
          rw [revAIdx_of_lt hki]
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
      · intro i _
        rfl
    rw [h1, h2, h3]
  -- B3 + B4 = endpoints
  have hB34 : B3 + B4 =
      B (0 : Fin (n + 3)) (0 : Fin (n + 4)) +
        B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := by
    -- express B3 with succAbove decomposition
    let D : Fin (n + 3) → ZMod 2 := fun j => B j ⟨j.1, by omega⟩
    let E : Fin (n + 2) → ZMod 2 := fun k => B k.castSucc ⟨n + 3, by omega⟩
    have hB3_decomp : B3 = B (0 : Fin (n + 3)) (0 : Fin (n + 4)) +
        ∑ k : Fin (n + 2), E k := by
      change (∑ j : Fin (n + 3), D j) = _
      rw [Fin.sum_univ_succAbove D (0 : Fin (n + 3))]
      have hD0 : D 0 = B (0 : Fin (n + 3)) (0 : Fin (n + 4)) := rfl
      rw [hD0]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.succAbove_zero_apply]
      change B (Fin.succ k) ⟨(Fin.succ k).1, by omega⟩ = E k
      have hstep := hB3 (Fin.succ k) (by simp)
      rw [hstep]
      have hidx : (⟨(Fin.succ k).1 - 1, by omega⟩ : Fin (n + 3)) = k.castSucc := by
        apply Fin.ext
        simp
      rw [hidx]
    have hB4_decomp : B4 = (∑ k : Fin (n + 2), E k) +
        B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := by
      change (∑ j : Fin (n + 3), B j ⟨n + 3, by omega⟩) = _
      conv_lhs => rw [Fin.sum_univ_castSucc]
      have hlastE : B (Fin.last (n + 2)) ⟨n + 3, by omega⟩ =
          B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := rfl
      rw [hlastE]
    rw [hB3_decomp, hB4_decomp]
    have hcancel : (∑ k : Fin (n + 2), E k) + (∑ k : Fin (n + 2), E k) = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      (B (0 : Fin (n + 3)) (0 : Fin (n + 4)) + ∑ k : Fin (n + 2), E k) +
          ((∑ k : Fin (n + 2), E k) +
            B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩)
        = B (0 : Fin (n + 3)) (0 : Fin (n + 4)) +
          ((∑ k : Fin (n + 2), E k) + (∑ k : Fin (n + 2), E k)) +
          B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := by ring
      _ = B (0 : Fin (n + 3)) (0 : Fin (n + 4)) +
          B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := by
            rw [hcancel]
            ring
  -- Final assembly
  rw [hA_split, hB_split]
  calc
    (A1 + A2) + (B1 + B2 + B3 + B4)
        = (B1 + B1) + (B2 + B2) + (B3 + B4) := by
          rw [hA1_eq, hA2_eq]
          ring
    _ = B3 + B4 := by
          rw [CharTwo.add_self_eq_zero B1, CharTwo.add_self_eq_zero B2]
          ring
    _ = B (0 : Fin (n + 3)) (0 : Fin (n + 4)) +
          B ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := hB34


/-! ### Higher-degree reverse-prism cochain homotopy -/

theorem identity : HigherReverseHomotopy := by
  intro X _ n φ
  ext σ
  change φ (σ.comp (reverseMap (n + 2))) + φ σ =
    (∑ i : Fin (n + 3), ∑ k : Fin (n + 2),
        φ (σ.comp (cA (n := n) i k))) +
      (∑ j : Fin (n + 3), ∑ a : Fin (n + 4),
        φ (σ.comp (cB (n := n) j a)))
  let A : Fin (n + 3) → Fin (n + 2) → ZMod 2 :=
    fun i k => φ (σ.comp (cA (n := n) i k))
  let B : Fin (n + 3) → Fin (n + 4) → ZMod 2 :=
    fun j a => φ (σ.comp (cB (n := n) j a))
  have hA1 : ∀ (i : Fin (n + 3)) (k : Fin (n + 2)), i.1 ≤ k.1 →
      A i k = B ⟨k.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
    intro i k h
    simp only [A, B]
    rw [cA_eq_cB_of_le i k h]
  have hA2 : ∀ (i : Fin (n + 3)) (k : Fin (n + 2)) (h : k.1 < i.1),
      A i k = B ⟨k.1, by omega⟩ (revAIdx k i) := by
    intro i k h
    simp only [A, B]
    rw [cA_eq_cB_of_gt i k h, revAIdx_of_lt h]
  have hB3 : ∀ (j : Fin (n + 3)), 1 ≤ j.1 →
      B j ⟨j.1, by omega⟩ = B ⟨j.1 - 1, by omega⟩ ⟨n + 3, by omega⟩ := by
    intro j hj
    simp only [B]
    rw [cB_diag_eq j hj]
  have hmain := prism_sum_identity A B hA1 hA2 hB3
  rw [hmain]
  simp only [B, cB_zero_zero, cB_last_last, ContinuousMap.comp_id]

end HopfInvariantOne.Impl.Cohomology.CupComm.PrismHigher
