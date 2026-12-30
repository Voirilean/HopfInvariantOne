import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit

/-!
# Simplex Category Factorization and Support Decomposition

Provides:
- `StdSimplexInt k` and `NonDeg S k x`
- `toTopMap_apply`
- Monotone sections of surjective morphisms (`exists_section_at`, `exists_section`)
- Canonical epi-mono factorization (`epi_mono_factor`)
- Endomorphism rigidity (`eq_id_of_injective`, `eq_id_of_surjective`)
- Support decomposition (`support_decomp`) and interior preservation (`toTopIntMap`)
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Interior of the standard `k`-simplex (all barycentric coordinates strictly positive). -/
abbrev StdSimplexInt (k : ℕ) : Type :=
  { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }

/-- Non-degeneracy predicate for a `k`-simplex `x` of `S`. -/
def NonDeg (S : SimpSet) (k : ℕ) (x : S.obj k) : Prop :=
  ¬ (∃ (d : ℕ) (σ : SimplexCategory.mk k ⟶ SimplexCategory.mk d) (y : S.obj d),
      d < k ∧ S.map σ y = x)

/-- Coordinate formula for `SimplexCategory.toTop.map`. -/
lemma toTopMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

/-- Every surjective morphism `σ : [m] ↠ [d]` admits a monotone section `s : [d] → [m]`
taking any prescribed value `i₀` at `σ i₀`. -/
lemma exists_section_at {m d : ℕ} (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective σ.toOrderHom) (i₀ : Fin (m + 1)) :
    ∃ s : SimplexCategory.mk d ⟶ SimplexCategory.mk m,
      s ≫ σ = 𝟙 (SimplexCategory.mk d) ∧ s.toOrderHom (σ.toOrderHom i₀) = i₀ := by
  classical
  have hne : ∀ j : Fin (d + 1),
      (Finset.univ.filter (fun i : Fin (m + 1) => σ.toOrderHom i = j)).Nonempty :=
    fun j => by
      obtain ⟨i, hi⟩ := hsurj j
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let f : Fin (d + 1) → Fin (m + 1) := fun j =>
    if j = σ.toOrderHom i₀ then i₀
    else (Finset.univ.filter (fun i : Fin (m + 1) => σ.toOrderHom i = j)).min' (hne j)
  have hf_val : ∀ j : Fin (d + 1), σ.toOrderHom (f j) = j := by
    intro j
    dsimp only [f]
    split_ifs with h
    · exact h.symm
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne j))).2
  have hf_mono : Monotone f := by
    intro a b hab
    by_cases h : a = b
    · subst h; exact le_rfl
    · have hlt : a < b := lt_of_le_of_ne hab h
      by_contra hnot
      have hgt : f b ≤ f a := le_of_not_ge hnot
      have hle : σ.toOrderHom (f b) ≤ σ.toOrderHom (f a) := σ.toOrderHom.monotone hgt
      rw [hf_val, hf_val] at hle
      exact not_lt_of_ge hle hlt
  refine ⟨SimplexCategory.mkHom ⟨f, hf_mono⟩, ?_, ?_⟩
  · apply SimplexCategory.Hom.ext; ext j
    exact congrArg Fin.val (hf_val j)
  · change f (σ.toOrderHom i₀) = i₀
    simp [f]

/-- Every surjective morphism `σ : [m] ↠ [d]` admits a monotone section `s : [d] → [m]`. -/
lemma exists_section {m d : ℕ} (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective σ.toOrderHom) :
    ∃ s : SimplexCategory.mk d ⟶ SimplexCategory.mk m,
      s ≫ σ = 𝟙 (SimplexCategory.mk d) := by
  obtain ⟨s, hs, _⟩ := exists_section_at σ hsurj 0
  exact ⟨s, hs⟩

/-- Epi-mono factorization of any morphism `α : [m] → [n]` in `SimplexCategory`. -/
lemma epi_mono_factor {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    ∃ (r : ℕ) (e : SimplexCategory.mk m ⟶ SimplexCategory.mk r)
      (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n),
      Function.Surjective e.toOrderHom ∧
      Function.Injective ι.toOrderHom ∧
      e ≫ ι = α := by
  classical
  let s : Finset (Fin (n + 1)) := Finset.univ.image α.toOrderHom
  have hs_ne : s.Nonempty := ⟨α.toOrderHom 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
  let r : ℕ := s.card - 1
  have hr : s.card = r + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let iso : Fin (r + 1) ≃o s := s.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n :=
    SimplexCategory.mkHom ⟨fun i => (iso i).1, fun a b hab => iso.monotone hab⟩
  let e : SimplexCategory.mk m ⟶ SimplexCategory.mk r :=
    SimplexCategory.mkHom
      ⟨fun i => iso.symm ⟨α.toOrderHom i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩,
       fun a b hab => iso.symm.monotone (α.toOrderHom.monotone hab)⟩
  refine ⟨r, e, ι, ?_, ?_, ?_⟩
  · intro j
    have hj : (iso j).1 ∈ s := (iso j).2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    refine ⟨i, ?_⟩
    change iso.symm ⟨α.toOrderHom i, _⟩ = j
    have hsub : (⟨α.toOrderHom i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : s) = iso j :=
      Subtype.ext hi
    rw [hsub, OrderIso.symm_apply_apply]
  · intro a b hab
    exact iso.injective (Subtype.ext hab)
  · apply SimplexCategory.Hom.ext; ext i
    change ((iso (iso.symm ⟨α.toOrderHom i, _⟩)).1).1 = (α.toOrderHom i).1
    rw [OrderIso.apply_symm_apply]

/-- An injective endomorphism of `SimplexCategory.mk d` is the identity. -/
lemma eq_id_of_injective {d : ℕ} (f : SimplexCategory.mk d ⟶ SimplexCategory.mk d)
    (hinj : Function.Injective f.toOrderHom) :
    f = 𝟙 (SimplexCategory.mk d) := by
  have hstrict : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective hinj
  apply SimplexCategory.Hom.ext; ext i
  change (f.toOrderHom i).1 = i.1
  have hge : ∀ k : Fin (d + 1), k.1 ≤ (f.toOrderHom k).1 := by
    intro k
    induction k using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (f.toOrderHom j.castSucc).1 < (f.toOrderHom j.succ).1 :=
        hstrict (Fin.castSucc_lt_succ j)
      have hih : j.1 ≤ (f.toOrderHom j.castSucc).1 := ih
      change j.1 + 1 ≤ (f.toOrderHom j.succ).1
      omega
  have hle : ∀ k : Fin (d + 1), (f.toOrderHom k).1 ≤ k.1 := by
    intro k
    by_contra hgt
    push_neg at hgt
    have hlt_rev : ∀ j : Fin (d + 1), k ≤ j → j.1 < (f.toOrderHom j).1 := by
      intro j hj
      induction j using Fin.induction with
      | zero =>
        have hk0 : k = 0 := Fin.le_zero_iff.mp hj
        subst hk0; exact hgt
      | succ j' ih =>
        by_cases hkj : k = j'.succ
        · subst hkj; exact hgt
        · have hk_le : k ≤ j'.castSucc := by
            change k.1 ≤ j'.1
            have h1 : k.1 ≤ j'.1 + 1 := hj
            have h2 : k.1 ≠ j'.1 + 1 := fun heq => hkj (Fin.ext heq)
            omega
          have h1 : j'.1 < (f.toOrderHom j'.castSucc).1 := ih hk_le
          have h2 : (f.toOrderHom j'.castSucc).1 < (f.toOrderHom j'.succ).1 :=
            hstrict (Fin.castSucc_lt_succ j')
          change j'.1 + 1 < (f.toOrderHom j'.succ).1
          omega
    have hlast := hlt_rev (Fin.last d) (Fin.le_last k)
    have hlt_d := (f.toOrderHom (Fin.last d)).isLt
    simp only [Fin.val_last, SimplexCategory.len_mk] at hlast hlt_d
    omega
  exact le_antisymm (hle i) (hge i)

/-- A surjective endomorphism of `SimplexCategory.mk d` is the identity. -/
lemma eq_id_of_surjective {d : ℕ} (f : SimplexCategory.mk d ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective f.toOrderHom) :
    f = 𝟙 (SimplexCategory.mk d) :=
  eq_id_of_injective f (Finite.injective_iff_surjective.mpr hsurj)

/-- Surjective simplicial maps preserve the interior of standard simplices. -/
noncomputable def toTopIntMap {m d : ℕ} (σ : SimplexCategory.mk m ⟶ SimplexCategory.mk d)
    (hsurj : Function.Surjective σ.toOrderHom) (t : StdSimplexInt m) : StdSimplexInt d :=
  ⟨SimplexCategory.toTop.map σ t.1, fun j => by
    rw [toTopMap_apply]
    obtain ⟨i, hi⟩ := hsurj j
    have hmem : i ∈ Finset.univ.filter (fun i : Fin (m + 1) => σ.toOrderHom i = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact lt_of_lt_of_le (t.2 i) (Finset.single_le_sum (fun _ _ => zero_le _) hmem)⟩

/-- Support decomposition of any `t : StdSimplex m`. -/
lemma support_decomp {m : ℕ} (t : StdSimplex m) :
    ∃ (r : ℕ) (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m) (t₀ : StdSimplexInt r),
      Function.Injective ι.toOrderHom ∧ SimplexCategory.toTop.map ι t₀.1 = t := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) => 0 < t.1 i)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ i : Fin (m + 1), t.1 i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < t.1 i := pos_iff_ne_zero.mpr hne
      have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      rw [h] at hmem
      exact Finset.not_mem_empty _ hmem
    have hsum : ∑ i : Fin (m + 1), t.1 i = 1 := t.2
    simp [hzero] at hsum
  have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
  let r : ℕ := s.card - 1
  have hr : s.card = r + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let iso : Fin (r + 1) ≃o s := s.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk m :=
    SimplexCategory.mkHom ⟨fun i => (iso i).1, fun a b hab => iso.monotone hab⟩
  have hι_inj : Function.Injective ι.toOrderHom := fun a b hab => iso.injective (Subtype.ext hab)
  have hsum_t0 : ∑ i : Fin (r + 1), t.1 (ι.toOrderHom i) = 1 := by
    have h1 : ∑ i : Fin (r + 1), t.1 (iso i).1 = ∑ x ∈ s, t.1 x := by
      rw [← Finset.sum_coe_sort s (fun x => t.1 x)]
      exact Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
    have h2 : ∑ x ∈ s, t.1 x = ∑ x : Fin (m + 1), t.1 x := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_iff_ne_zero.mpr hne⟩)
    exact h1.trans (h2.trans t.2)
  let t₀ : StdSimplexInt r :=
    ⟨⟨fun i => t.1 (ι.toOrderHom i), hsum_t0⟩,
     fun i => (Finset.mem_filter.mp (iso i).2).2⟩
  refine ⟨r, ι, t₀, hι_inj, ?_⟩
  apply Subtype.ext; funext j
  rw [toTopMap_apply]
  by_cases hj : 0 < t.1 j
  · have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let i₀ : Fin (r + 1) := iso.symm ⟨j, hmem⟩
    have hi₀ : ι.toOrderHom i₀ = j := congrArg Subtype.val (OrderIso.apply_symm_apply iso ⟨j, hmem⟩)
    have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hι_inj (h.trans hi₀.symm), fun h => h ▸ hi₀⟩
    rw [hfilt, Finset.sum_singleton]
    change t.1 (ι.toOrderHom i₀) = t.1 j
    rw [hi₀]
  · have hj0 : t.1 j = 0 := le_antisymm (not_lt.mp hj) (zero_le _)
    have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      intro hi
      have hpos : 0 < t.1 (ι.toOrderHom i) := t₀.2 i
      rw [hi, hj0] at hpos
      exact lt_irrefl _ hpos
    rw [hfilt, Finset.sum_empty, hj0]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
