import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Antitone Chamber Decomposition of Standard Simplices

Constructs the closed antitone chamber cover `chamber π` of `StdSimplex d`,
the prefix subsets `chamberSet π k`, and the continuous barycentric weights
`chamberWeights π u hu`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

/-- Closed chamber of `StdSimplex d` where `u ∘ π` is antitone. -/
def chamber {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) : Set (StdSimplex d) :=
  { u | ∀ i j : Fin (d + 1), i ≤ j → u.1 (π j) ≤ u.1 (π i) }

lemma isClosed_chamber {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) :
    IsClosed (chamber π) := by
  have h : chamber π =
      ⋂ (p : Fin (d + 1) × Fin (d + 1)) (_ : p.1 ≤ p.2),
        { u : StdSimplex d | u.1 (π p.2) ≤ u.1 (π p.1) } := by
    ext u
    simp [chamber]
  rw [h]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  exact isClosed_le
    ((continuous_apply (π p.2)).comp continuous_subtype_val)
    ((continuous_apply (π p.1)).comp continuous_subtype_val)

lemma exists_chamber {d : ℕ} (u : StdSimplex d) :
    ∃ π : Equiv.Perm (Fin (d + 1)), u ∈ chamber π := by
  let f : Fin (d + 1) → OrderDual NNReal := fun i => OrderDual.toDual (u.1 i)
  refine ⟨Tuple.sort f, fun i j hij => ?_⟩
  exact Tuple.monotone_sort f hij

/-- The `k`-th prefix subset `{π(0), ..., π(k)}` of `Fin (d + 1)`. -/
def chamberSet {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    Finset (Fin (d + 1)) :=
  Finset.univ.image (fun j : Fin (k.1 + 1) => π ⟨j.1, by omega⟩)

lemma mem_chamberSet {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (k a : Fin (d + 1)) :
    a ∈ chamberSet π k ↔ (π.symm a).1 ≤ k.1 := by
  simp only [chamberSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro hle
    refine ⟨⟨(π.symm a).1, by omega⟩, ?_⟩
    simp

lemma chamberSet_nonempty {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    (chamberSet π k).Nonempty :=
  ⟨π 0, (mem_chamberSet π k (π 0)).mpr (by simp)⟩

lemma chamberSet_card {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    (chamberSet π k).card = k.1 + 1 := by
  unfold chamberSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h := π.injective hab
    exact Fin.ext (Fin.mk.inj h)

lemma chamberSet_mono {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) {k₁ k₂ : Fin (d + 1)}
    (h : k₁ ≤ k₂) : chamberSet π k₁ ⊆ chamberSet π k₂ := by
  intro a ha
  rw [mem_chamberSet] at ha ⊢
  exact le_trans ha h

/-- Barycentric weight function on chamber `π`. -/
def chamberWeightFun {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (k : Fin (d + 1)) : NNReal :=
  if hk : k.1 < d then
    ((k.1 + 1 : ℕ) : NNReal) * (u.1 (π k) - u.1 (π ⟨k.1 + 1, by omega⟩))
  else
    ((d + 1 : ℕ) : NNReal) * u.1 (π k)

lemma continuous_chamberWeightFun {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    Continuous (fun u : StdSimplex d => chamberWeightFun π u k) := by
  unfold chamberWeightFun
  split_ifs with hk
  · exact continuous_const.mul
      (((continuous_apply (π k)).comp continuous_subtype_val).sub
        ((continuous_apply (π ⟨k.1 + 1, by omega⟩)).comp continuous_subtype_val))
  · exact continuous_const.mul ((continuous_apply (π k)).comp continuous_subtype_val)

private lemma antitone_weight_sum_real : ∀ (d : ℕ) (a : Fin (d + 1) → ℝ),
    (∑ k : Fin (d + 1),
      if hk : k.1 < d then ((k.1 + 1 : ℕ) : ℝ) * (a k - a ⟨k.1 + 1, by omega⟩)
      else ((d + 1 : ℕ) : ℝ) * a k) = ∑ k : Fin (d + 1), a k
  | 0, a => by simp
  | d + 1, a => by
    rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last (d + 1)).1 < d + 1 := by simp
    rw [dif_neg hlast]
    let a' : Fin (d + 1) → ℝ := fun k => a k.castSucc
    have ih := antitone_weight_sum_real d a'
    have hsplit :
        (∑ k : Fin (d + 1),
          if hk : (k.castSucc : Fin (d + 2)).1 < d + 1 then
            (((k.castSucc : Fin (d + 2)).1 + 1 : ℕ) : ℝ) *
              (a k.castSucc - a ⟨(k.castSucc : Fin (d + 2)).1 + 1, by omega⟩)
          else (((d + 1 : ℕ) + 1 : ℕ) : ℝ) * a k.castSucc) =
        (∑ k : Fin (d + 1),
          if hk : k.1 < d then ((k.1 + 1 : ℕ) : ℝ) * (a' k - a' ⟨k.1 + 1, by omega⟩)
          else ((d + 1 : ℕ) : ℝ) * a' k) -
        ((d + 1 : ℕ) : ℝ) * a (Fin.last (d + 1)) := by
      rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hsub :
          (∑ k : Fin d,
            if hk : (k.castSucc.castSucc : Fin (d + 2)).1 < d + 1 then
              (((k.castSucc.castSucc : Fin (d + 2)).1 + 1 : ℕ) : ℝ) *
                (a k.castSucc.castSucc - a ⟨(k.castSucc.castSucc : Fin (d + 2)).1 + 1, by omega⟩)
            else (((d + 1 : ℕ) + 1 : ℕ) : ℝ) * a k.castSucc.castSucc) =
          ∑ k : Fin d,
            if hk : (k.castSucc : Fin (d + 1)).1 < d then
              (((k.castSucc : Fin (d + 1)).1 + 1 : ℕ) : ℝ) *
                (a' k.castSucc - a' ⟨(k.castSucc : Fin (d + 1)).1 + 1, by omega⟩)
            else ((d + 1 : ℕ) : ℝ) * a' k.castSucc := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (k.castSucc.castSucc : Fin (d + 2)).1 < d + 1 := by simp; omega
        have h2 : (k.castSucc : Fin (d + 1)).1 < d := by simp
        rw [dif_pos h1, dif_pos h2]
        rfl
      rw [hsub]
      have hlast1 : ((Fin.last d).castSucc : Fin (d + 2)).1 < d + 1 := by simp
      have hlast2 : ¬ (Fin.last d).1 < d := by simp
      rw [dif_pos hlast1, dif_neg hlast2]
      have hidx : (⟨((Fin.last d).castSucc : Fin (d + 2)).1 + 1, by omega⟩ : Fin (d + 2)) =
          Fin.last (d + 1) := by ext; simp
      rw [hidx]
      simp only [Fin.coe_castSucc, Fin.val_last, a']
      ring
    rw [hsplit, ih]
    simp only [a', Nat.cast_add, Nat.cast_one]
    ring

lemma chamberWeightFun_sum {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (hu : u ∈ chamber π) : ∑ k : Fin (d + 1), chamberWeightFun π u k = 1 := by
  apply NNReal.coe_injective
  push_cast
  have h1 : (∑ k : Fin (d + 1), (chamberWeightFun π u k : ℝ)) =
      ∑ k : Fin (d + 1),
        if hk : k.1 < d then
          ((k.1 + 1 : ℕ) : ℝ) * ((u.1 (π k) : ℝ) - (u.1 (π ⟨k.1 + 1, by omega⟩) : ℝ))
        else ((d + 1 : ℕ) : ℝ) * (u.1 (π k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold chamberWeightFun
    split_ifs with hk
    · have hle : u.1 (π ⟨k.1 + 1, by omega⟩) ≤ u.1 (π k) :=
        hu k ⟨k.1 + 1, by omega⟩ (by show k.1 ≤ k.1 + 1; omega)
      push_cast [NNReal.coe_sub hle]
      rfl
    · push_cast; rfl
  rw [h1, antitone_weight_sum_real d (fun k => (u.1 (π k) : ℝ))]
  have hperm : (∑ k : Fin (d + 1), (u.1 (π k) : ℝ)) = ∑ i : Fin (d + 1), (u.1 i : ℝ) :=
    Equiv.sum_comp π (fun i => (u.1 i : ℝ))
  rw [hperm]
  have hu2 : ∑ i : Fin (d + 1), u.1 i = 1 := u.2
  have hu1 : (∑ i : Fin (d + 1), (u.1 i : ℝ)) = ((∑ i : Fin (d + 1), u.1 i : NNReal) : ℝ) := by
    push_cast; rfl
  rw [hu1, hu2]
  simp

/-- Barycentric weights on chamber `π` as a point in `StdSimplex d`. -/
def chamberWeights {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (u : StdSimplex d)
    (hu : u ∈ chamber π) : StdSimplex d :=
  ⟨chamberWeightFun π u, chamberWeightFun_sum π u hu⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Chamber
