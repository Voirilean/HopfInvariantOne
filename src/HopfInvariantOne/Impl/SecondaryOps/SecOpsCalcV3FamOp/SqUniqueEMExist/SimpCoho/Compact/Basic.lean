import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.SingletonClosed

/-!
# Compact Support of Singular Simplices in Finite Skeletons of `|S|`

Proves `SkelCompactSupportStatement`:
1. `StdSimplex m` is compact.
2. Any subset `A ⊆ GeomReal S` with finite intersection with every finite skeleton `skel S (n + 1)`
   is closed in `GeomReal S`.
3. Any compact subset `K ⊆ GeomReal S` (in particular, the image of a singular simplex `σ : Δ^m → |S|`)
   is contained in `skel S k` for some `k : ℕ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

/-- Standard `n`-simplex is compact. -/
private lemma compactSpace_stdSimplex (n : ℕ) : CompactSpace (StdSimplex n) := by
  have hsub : { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 } ⊆
      Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : NNReal) 1) := by
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    calc f i ≤ ∑ j : Fin (n + 1), f j :=
          Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)
      _ = 1 := hf
  have hclosed : IsClosed { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 } :=
    isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
  have hcomp : IsCompact { f : Fin (n + 1) → NNReal | ∑ i : Fin (n + 1), f i = 1 } :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

/-- Any finite subset of `GeomReal S` is closed. -/
private lemma isClosed_of_finite_geomReal (S : SimpSet) {F : Set (GeomReal S)} (hF : F.Finite) :
    IsClosed F := by
  have h1 : F = ⋃ p ∈ F, ({p} : Set (GeomReal S)) := by
    ext x; simp
  rw [h1]
  exact hF.isClosed_biUnion (fun p _ => isClosed_singleton_geomReal S p)

/-- If `A ⊆ |S|` meets every finite skeleton in a finite set, then `A` is closed in `|S|`. -/
private lemma isClosed_of_finite_skel_inter (S : SimpSet) (A : Set (GeomReal S))
    (hfin : ∀ n : ℕ, (A ∩ skel S (n + 1)).Finite) : IsClosed A := by
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro ⟨n, x⟩
  let f : C(StdSimplex n, GeomReal S) := geomRealUnit S |>.toFun n x
  have hclosed_fin : IsClosed (A ∩ skel S (n + 1)) :=
    isClosed_of_finite_geomReal S (hfin n)
  have heq : Sigma.mk ⟨n, x⟩ ⁻¹' (Quot.mk (GeomRealRel S) ⁻¹' A) =
      f ⁻¹' (A ∩ skel S (n + 1)) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    refine ⟨fun ht => ⟨ht, ⟨n, Nat.lt_succ_self n, x, t, rfl⟩⟩, fun ht => ht.1⟩
  rw [heq]
  exact hclosed_fin.preimage f.continuous

/-- Every point of `|S|` lies in some finite skeleton. -/
private lemma exists_mem_skel (S : SimpSet) (p : GeomReal S) : ∃ k : ℕ, p ∈ skel S k := by
  induction p using Quot.ind with
  | _ q =>
    rcases q with ⟨⟨n, x⟩, t⟩
    exact ⟨n + 1, n, Nat.lt_succ_self n, x, t, rfl⟩

/-- Skeletons are monotone in dimension. -/
private lemma skel_mono (S : SimpSet) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : skel S k₁ ⊆ skel S k₂ := by
  rintro p ⟨m, hm, x, t, rfl⟩
  exact ⟨m, lt_of_lt_of_le hm h, x, t, rfl⟩

/-- Every singular simplex in `|S|` has image contained in some finite skeleton `skel S k`. -/
theorem skelCompactSupport : SkelCompactSupportStatement := by
  classical
  intro S m σ
  haveI : CompactSpace (StdSimplex m) := compactSpace_stdSimplex m
  have hK : IsCompact (Set.range σ) := isCompact_range σ.continuous
  by_contra hall
  push_neg at hall
  have hex : ∀ k : ℕ, ∃ p ∈ Set.range σ, p ∉ skel S k := by
    intro k
    have hnot := hall k
    rw [Set.not_subset] at hnot
    exact hnot
  let step : ℕ → ℕ × GeomReal S := fun j =>
    Nat.recOn j
      (0, (hex 0).choose)
      (fun _ prev =>
        let Nnext := max (prev.1 + 1) ((exists_mem_skel S prev.2).choose + 1)
        (Nnext, (hex Nnext).choose))
  let N : ℕ → ℕ := fun j => (step j).1
  let d : ℕ → GeomReal S := fun j => (step j).2
  have hd_mem : ∀ j, d j ∈ Set.range σ := by
    intro j
    cases j with
    | zero => exact (hex 0).choose_spec.1
    | succ j => exact (hex _).choose_spec.1
  have hd_not_skel : ∀ j, d j ∉ skel S (N j) := by
    intro j
    cases j with
    | zero => exact (hex 0).choose_spec.2
    | succ j => exact (hex _).choose_spec.2
  have hN_ge : ∀ j, j ≤ N j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h1 : N j + 1 ≤ N (j + 1) := le_max_left _ _
      omega
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ (fun j => ?_)
    have h1 : N j + 1 ≤ N (j + 1) := le_max_left _ _
    omega
  have hd_in_next : ∀ j, d j ∈ skel S (N (j + 1)) := by
    intro j
    have hmem := (exists_mem_skel S (d j)).choose_spec
    have hle : (exists_mem_skel S (d j)).choose ≤ N (j + 1) :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact skel_mono S hle hmem
  have hd_inj : Function.Injective d := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : d i ∈ skel S (N j) :=
        skel_mono S (hN_strict.monotone (Nat.succ_le_of_lt hlt)) (hd_in_next i)
      rw [hij] at h1
      exact hd_not_skel j h1
    · have h1 : d j ∈ skel S (N i) :=
        skel_mono S (hN_strict.monotone (Nat.succ_le_of_lt hgt)) (hd_in_next j)
      rw [← hij] at h1
      exact hd_not_skel i h1
  let D : Set (GeomReal S) := Set.range d
  have hD_skel_fin : ∀ (A : Set (GeomReal S)), A ⊆ D → ∀ n : ℕ, (A ∩ skel S (n + 1)).Finite := by
    intro A hAD n
    have hsub : A ∩ skel S (n + 1) ⊆ d '' (Finset.range (n + 1) : Set ℕ) := by
      rintro p ⟨hpA, hpskel⟩
      rcases hAD hpA with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      have hle : n + 1 ≤ N j := le_trans (not_lt.mp hge) (hN_ge j)
      exact hd_not_skel j (skel_mono S hle hpskel)
    exact ((Finset.finite_toSet (Finset.range (n + 1))).image d).subset hsub
  have hA_closed : ∀ A : Set (GeomReal S), A ⊆ D → IsClosed A :=
    fun A hAD => isClosed_of_finite_skel_inter S A (hD_skel_fin A hAD)
  have hD_comp : IsCompact D :=
    hK.of_isClosed_subset (hA_closed D Set.Subset.rfl) (by rintro _ ⟨j, rfl⟩; exact hd_mem j)
  let U : ℕ → Set (GeomReal S) := fun j => (D \ {d j})ᶜ
  have hU_open : ∀ j, IsOpen (U j) := fun j =>
    (hA_closed (D \ {d j}) Set.diff_subset).isOpen_compl
  have hU_cover : D ⊆ ⋃ j : ℕ, U j := by
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.mpr ⟨j, fun h => h.2 rfl⟩
  rcases hD_comp.elim_finite_subcover U hU_open hU_cover with ⟨t, ht⟩
  let m0 : ℕ := t.sup id + 1
  have hm0_not : m0 ∉ t := by
    intro hmem
    have hle : m0 ≤ t.sup id := Finset.le_sup (f := id) hmem
    omega
  have hdm0 : d m0 ∈ ⋃ j ∈ t, U j := ht ⟨m0, rfl⟩
  simp only [Set.mem_iUnion, U, Set.mem_compl_iff, Set.mem_diff, Set.mem_singleton_iff] at hdm0
  rcases hdm0 with ⟨j, hj, hnot⟩
  have heq : d m0 = d j := by
    by_contra hne
    exact hnot ⟨⟨m0, rfl⟩, hne⟩
  have hm0j : m0 = j := hd_inj heq
  rw [hm0j] at hm0_not
  exact hm0_not hj

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.Basic
