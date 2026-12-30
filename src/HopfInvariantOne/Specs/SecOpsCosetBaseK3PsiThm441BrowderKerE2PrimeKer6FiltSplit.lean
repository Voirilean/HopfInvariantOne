import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-!
# Split Contracts for `M10M_BROWDER_KER_E2PRIME_KER6_SERRE_FILT`

Decomposes `PsiLoopE2PrimeFilteredDGA` into three flat, mutually independent `PROOF` obligations
via the simplicial path-pullback model `emPathPullbackSimp φ` and its skeletal filtered cochain DGA
`emPathPullbackDGA φ`:
1. `PsiLoopE2PrimeSimpModel` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL`):
   Constructs `φ : SimpMap (emSimpSet 2) (emSimpSet 3)` and multiplicative mod 2 cohomology
   isomorphisms identifying `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` with
   `|emSimpSet 2| → |emPathPullbackSimp φ| → |emSimpSet 2|`.
2. `EMPathPullbackE2Witness` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_E2`):
   Constructs the canonical `FibrationE2Witness` for `emPathPullbackDGA φ` satisfying
   `IsCanonicalPullbackE2Witness φ hφ0 W`.
3. `EMPathPullbackTransgressions` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_TRANSG`):
   Explicit simplicial cochain witnesses for `FiltD2Zero` on `Sq¹ ι₂`,
   `FiltTransgresses` for `ι₂ ↦ φ*(ι₃)`, and `FiltTransgresses` for `ι₂² ↦ φ*(Sq² ι₃)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit

/-! ## Section 1: Simplicial Cup Product and Skeletal Filtered DGA -/

/-- Front-face inclusion `[m] ⟶ [m + k]` sending `j ↦ j`. -/
def frontSimplexHom (m k : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk (m + k) :=
  SimplexCategory.Hom.mk
    { toFun := fun j => ⟨j.1, by have := j.2; dsimp at this ⊢; omega⟩
      monotone' := fun _ _ h => h }

/-- Back-face inclusion `[k] ⟶ [m + k]` sending `j ↦ m + j`. -/
def backSimplexHom (m k : ℕ) : SimplexCategory.mk k ⟶ SimplexCategory.mk (m + k) :=
  SimplexCategory.Hom.mk
    { toFun := fun j => ⟨m + j.1, by have := j.2; dsimp at this ⊢; omega⟩
      monotone' := fun _ _ h => Nat.add_le_add_left h m }

@[simp] private lemma frontSimplexHom_apply (m k : ℕ) (j : Fin (m + 1)) :
    ((frontSimplexHom m k).toOrderHom j).1 = j.1 := rfl

@[simp] private lemma backSimplexHom_apply (m k : ℕ) (j : Fin (k + 1)) :
    ((backSimplexHom m k).toOrderHom j).1 = m + j.1 := rfl

private lemma eqToHom_apply_val {a b : ℕ} (h : a = b) (j : Fin (a + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom j).1 = j.1 := by
  subst h; rfl

private lemma map_eqToHom_eq_cast (S : SimpSet) {a b : ℕ} (h : a = b) (σ : S.obj b) :
    S.map (eqToHom (congrArg SimplexCategory.mk h)) σ = h.symm ▸ σ := by
  subst h; exact S.map_id σ

private lemma cochain_cast_apply (S : SimpSet) {a b : ℕ} (h : a = b)
    (c : SimpCochain S a) (σ : S.obj b) :
    ((h ▸ c) : SimpCochain S b) σ = c (h.symm ▸ σ) := by
  subst h; rfl

private lemma delta_apply_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom j).1 = if j.1 < i.1 then j.1 else j.1 + 1 := by
  change (i.succAbove j).1 = _
  by_cases h : j.1 < i.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr h)]; rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (by simp; omega))]; rfl

/-- Alexander–Whitney mod 2 simplicial cup product `C^m(S; ℤ₂) ⊗ C^k(S; ℤ₂) → C^{m+k}(S; ℤ₂)`. -/
def simpCup (S : SimpSet) (m k : ℕ) :
    SimpCochain S m →ₗ[ZMod 2] SimpCochain S k →ₗ[ZMod 2] SimpCochain S (m + k) :=
  LinearMap.mk₂ (ZMod 2)
    (fun c₁ c₂ σ => c₁ (S.map (frontSimplexHom m k) σ) * c₂ (S.map (backSimplexHom m k) σ))
    (fun _ _ _ => by ext σ; simp [add_mul])
    (fun _ _ _ => by ext σ; simp [mul_assoc])
    (fun _ _ _ => by ext σ; simp [mul_add])
    (fun _ _ _ => by ext σ; simp [mul_left_comm])

private lemma simpCup_one_mul (S : SimpSet) (k : ℕ) (x : SimpCochain S k) :
    simpCup S 0 k (fun _ => 1) x = (Nat.zero_add k).symm ▸ x := by
  have hz : k = 0 + k := (Nat.zero_add k).symm
  have h : backSimplexHom 0 k = eqToHom (congrArg SimplexCategory.mk hz) := by
    apply SimplexCategory.Hom.ext; ext j
    change ((backSimplexHom 0 k).toOrderHom j).1 =
      ((eqToHom (congrArg SimplexCategory.mk hz)).toOrderHom j).1
    rw [backSimplexHom_apply, eqToHom_apply_val hz, Nat.zero_add]
  ext σ
  change (1 : ZMod 2) * x (S.map (backSimplexHom 0 k) σ) = (hz ▸ x) σ
  rw [one_mul, h, map_eqToHom_eq_cast S hz, cochain_cast_apply S hz]

private lemma simpCup_mul_one (S : SimpSet) (m : ℕ) (x : SimpCochain S m) :
    simpCup S m 0 x (fun _ => 1) = x := by
  have h : frontSimplexHom m 0 = 𝟙 (SimplexCategory.mk m) := by
    apply SimplexCategory.Hom.ext; ext j; rfl
  ext σ
  change x (S.map (frontSimplexHom m 0) σ) * 1 = x σ
  rw [mul_one, h, S.map_id]

private lemma simpCup_assoc (S : SimpSet) (m k l : ℕ)
    (x : SimpCochain S m) (y : SimpCochain S k) (z : SimpCochain S l) :
    simpCup S (m + k) l (simpCup S m k x y) z =
      (Nat.add_assoc m k l).symm ▸ simpCup S m (k + l) x (simpCup S k l y z) := by
  have ha : m + (k + l) = (m + k) + l := (Nat.add_assoc m k l).symm
  have h1 : frontSimplexHom m k ≫ frontSimplexHom (m + k) l =
      frontSimplexHom m (k + l) ≫ eqToHom (congrArg SimplexCategory.mk ha) := by
    apply SimplexCategory.Hom.ext; ext j
    change ((frontSimplexHom (m + k) l).toOrderHom ((frontSimplexHom m k).toOrderHom j)).1 =
      ((eqToHom (congrArg SimplexCategory.mk ha)).toOrderHom
        ((frontSimplexHom m (k + l)).toOrderHom j)).1
    rw [eqToHom_apply_val ha]; simp only [frontSimplexHom_apply]
  have h2 : backSimplexHom m k ≫ frontSimplexHom (m + k) l =
      frontSimplexHom k l ≫ backSimplexHom m (k + l) ≫
        eqToHom (congrArg SimplexCategory.mk ha) := by
    apply SimplexCategory.Hom.ext; ext j
    change ((frontSimplexHom (m + k) l).toOrderHom ((backSimplexHom m k).toOrderHom j)).1 =
      ((eqToHom (congrArg SimplexCategory.mk ha)).toOrderHom
        ((backSimplexHom m (k + l)).toOrderHom ((frontSimplexHom k l).toOrderHom j))).1
    rw [eqToHom_apply_val ha]; simp only [frontSimplexHom_apply, backSimplexHom_apply]
  have h3 : backSimplexHom (m + k) l =
      backSimplexHom k l ≫ backSimplexHom m (k + l) ≫
        eqToHom (congrArg SimplexCategory.mk ha) := by
    apply SimplexCategory.Hom.ext; ext j
    change ((backSimplexHom (m + k) l).toOrderHom j).1 =
      ((eqToHom (congrArg SimplexCategory.mk ha)).toOrderHom
        ((backSimplexHom m (k + l)).toOrderHom ((backSimplexHom k l).toOrderHom j))).1
    rw [eqToHom_apply_val ha]; simp only [backSimplexHom_apply]; omega
  ext σ
  change x (S.map (frontSimplexHom m k) (S.map (frontSimplexHom (m + k) l) σ)) *
      y (S.map (backSimplexHom m k) (S.map (frontSimplexHom (m + k) l) σ)) *
      z (S.map (backSimplexHom (m + k) l) σ) =
    (ha ▸ simpCup S m (k + l) x (simpCup S k l y z)) σ
  rw [← S.map_comp, ← S.map_comp, h1, h2, h3, mul_assoc, cochain_cast_apply S ha]
  simp only [S.map_comp, map_eqToHom_eq_cast S ha, simpCup, LinearMap.mk₂_apply]

private lemma simpCup_d_mul (S : SimpSet) (m k : ℕ)
    (x : SimpCochain S m) (y : SimpCochain S k) :
    simpCoboundary S (m + k) (simpCup S m k x y) =
      ((by omega : (m + 1) + k = (m + k) + 1) ▸
        simpCup S (m + 1) k (simpCoboundary S m x) y) +
      ((by omega : m + (k + 1) = (m + k) + 1) ▸
        simpCup S m (k + 1) x (simpCoboundary S k y)) := by
  have hmk : (m + 1) + k = (m + k) + 1 := by omega
  ext σ
  let σ' : S.obj ((m + 1) + k) := hmk.symm ▸ σ
  have hσ' : S.map (eqToHom (congrArg SimplexCategory.mk hmk)) σ = σ' :=
    map_eqToHom_eq_cast S hmk σ
  have hL : simpCoboundary S (m + k) (simpCup S m k x y) σ =
      ∑ i : Fin (m + k + 2),
        x (S.map (frontSimplexHom m k ≫ SimplexCategory.δ i) σ) *
        y (S.map (backSimplexHom m k ≫ SimplexCategory.δ i) σ) := by
    change ∑ i : Fin (m + k + 2),
      x (S.map (frontSimplexHom m k) (S.map (SimplexCategory.δ i) σ)) *
      y (S.map (backSimplexHom m k) (S.map (SimplexCategory.δ i) σ)) = _
    refine Finset.sum_congr rfl fun i _ => by rw [S.map_comp, S.map_comp]
  have hR1 : ((hmk ▸ simpCup S (m + 1) k (simpCoboundary S m x) y) : SimpCochain S (m + k + 1)) σ =
      ∑ j : Fin (m + 2),
        x (S.map (SimplexCategory.δ j ≫ frontSimplexHom (m + 1) k) σ') *
        y (S.map (backSimplexHom (m + 1) k) σ') := by
    rw [cochain_cast_apply S hmk]
    change (∑ j : Fin (m + 2), x (S.map (SimplexCategory.δ j)
        (S.map (frontSimplexHom (m + 1) k) σ'))) *
      y (S.map (backSimplexHom (m + 1) k) σ') = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by rw [S.map_comp]
  have hR2 : (((by omega : m + (k + 1) = (m + k) + 1) ▸
        simpCup S m (k + 1) x (simpCoboundary S k y)) : SimpCochain S (m + k + 1)) σ =
      ∑ j : Fin (k + 2),
        x (S.map (frontSimplexHom m (k + 1)) σ) *
        y (S.map (SimplexCategory.δ j ≫ backSimplexHom m (k + 1)) σ) := by
    change x (S.map (frontSimplexHom m (k + 1)) σ) *
      (∑ j : Fin (k + 2), y (S.map (SimplexCategory.δ j)
        (S.map (backSimplexHom m (k + 1)) σ))) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [S.map_comp]
  change simpCoboundary S (m + k) (simpCup S m k x y) σ =
    ((hmk ▸ simpCup S (m + 1) k (simpCoboundary S m x) y) : SimpCochain S (m + k + 1)) σ +
    (((by omega : m + (k + 1) = (m + k) + 1) ▸
      simpCup S m (k + 1) x (simpCoboundary S k y)) : SimpCochain S (m + k + 1)) σ
  rw [hL, hR1, hR2]
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_succ (n := k + 1)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + k + 2) => i.1 ≤ m)]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + k + 2) => i.1 ≤ m),
        x (S.map (frontSimplexHom m k ≫ SimplexCategory.δ i) σ) *
        y (S.map (backSimplexHom m k ≫ SimplexCategory.δ i) σ)) =
      ∑ j : Fin (m + 1),
        x (S.map (SimplexCategory.δ j.castSucc ≫ frontSimplexHom (m + 1) k) σ') *
        y (S.map (backSimplexHom (m + 1) k) σ') := by
    refine Finset.sum_bij (fun i hi => ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext rfl⟩)
      (fun i hi => ?_)
    have hi_le : i.1 ≤ m := (Finset.mem_filter.mp hi).2
    have hf : frontSimplexHom m k ≫ SimplexCategory.δ i =
        SimplexCategory.δ (⟨i.1, Nat.lt_succ_of_le hi_le⟩ : Fin (m + 1)).castSucc ≫
          frontSimplexHom (m + 1) k ≫ eqToHom (congrArg SimplexCategory.mk hmk) := by
      apply SimplexCategory.Hom.ext; ext j
      change ((SimplexCategory.δ i).toOrderHom ((frontSimplexHom m k).toOrderHom j)).1 =
        ((eqToHom (congrArg SimplexCategory.mk hmk)).toOrderHom
          ((frontSimplexHom (m + 1) k).toOrderHom
            ((SimplexCategory.δ (⟨i.1, Nat.lt_succ_of_le hi_le⟩ : Fin (m + 1)).castSucc).toOrderHom j))).1
      rw [eqToHom_apply_val hmk]
      simp only [frontSimplexHom_apply, delta_apply_val, Fin.coe_castSucc]
    have hb : backSimplexHom m k ≫ SimplexCategory.δ i =
        backSimplexHom (m + 1) k ≫ eqToHom (congrArg SimplexCategory.mk hmk) := by
      apply SimplexCategory.Hom.ext; ext j
      change ((SimplexCategory.δ i).toOrderHom ((backSimplexHom m k).toOrderHom j)).1 =
        ((eqToHom (congrArg SimplexCategory.mk hmk)).toOrderHom
          ((backSimplexHom (m + 1) k).toOrderHom j)).1
      rw [eqToHom_apply_val hmk]
      simp only [backSimplexHom_apply, delta_apply_val]
      split_ifs <;> omega
    rw [hf, hb, S.map_comp, S.map_comp, S.map_comp, hσ', ← S.map_comp]
  have hhigh :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + k + 2) => ¬ i.1 ≤ m),
        x (S.map (frontSimplexHom m k ≫ SimplexCategory.δ i) σ) *
        y (S.map (backSimplexHom m k ≫ SimplexCategory.δ i) σ)) =
      ∑ j : Fin (k + 1),
        x (S.map (frontSimplexHom m (k + 1)) σ) *
        y (S.map (SimplexCategory.δ j.succ ≫ backSimplexHom m (k + 1)) σ) := by
    refine Finset.sum_bij
      (fun i hi => ⟨i.1 - (m + 1), by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - (m + 1) = i₂.1 - (m + 1) := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨m + 1 + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by simp)⟩)
      (fun i hi => ?_)
    have hi_gt : m < i.1 := Nat.lt_of_not_le (Finset.mem_filter.mp hi).2
    have hf : frontSimplexHom m k ≫ SimplexCategory.δ i = frontSimplexHom m (k + 1) := by
      apply SimplexCategory.Hom.ext; ext j
      change ((SimplexCategory.δ i).toOrderHom ((frontSimplexHom m k).toOrderHom j)).1 =
        ((frontSimplexHom m (k + 1)).toOrderHom j).1
      simp only [frontSimplexHom_apply, delta_apply_val]
      split_ifs <;> omega
    have hb : backSimplexHom m k ≫ SimplexCategory.δ i =
        SimplexCategory.δ (⟨i.1 - (m + 1), by omega⟩ : Fin (k + 1)).succ ≫
          backSimplexHom m (k + 1) := by
      apply SimplexCategory.Hom.ext; ext j
      change ((SimplexCategory.δ i).toOrderHom ((backSimplexHom m k).toOrderHom j)).1 =
        ((backSimplexHom m (k + 1)).toOrderHom
          ((SimplexCategory.δ (⟨i.1 - (m + 1), by omega⟩ : Fin (k + 1)).succ).toOrderHom j)).1
      simp only [backSimplexHom_apply, delta_apply_val, Fin.val_succ]
      split_ifs <;> omega
    rw [hf, hb]
  have hmid :
      x (S.map (SimplexCategory.δ (Fin.last (m + 1)) ≫ frontSimplexHom (m + 1) k) σ') *
        y (S.map (backSimplexHom (m + 1) k) σ') =
      x (S.map (frontSimplexHom m (k + 1)) σ) *
        y (S.map (SimplexCategory.δ 0 ≫ backSimplexHom m (k + 1)) σ) := by
    have hf : frontSimplexHom m (k + 1) =
        SimplexCategory.δ (Fin.last (m + 1)) ≫ frontSimplexHom (m + 1) k ≫
          eqToHom (congrArg SimplexCategory.mk hmk) := by
      apply SimplexCategory.Hom.ext; ext j
      change ((frontSimplexHom m (k + 1)).toOrderHom j).1 =
        ((eqToHom (congrArg SimplexCategory.mk hmk)).toOrderHom
          ((frontSimplexHom (m + 1) k).toOrderHom
            ((SimplexCategory.δ (Fin.last (m + 1))).toOrderHom j))).1
      rw [eqToHom_apply_val hmk]
      simp only [frontSimplexHom_apply, delta_apply_val, Fin.val_last]
      split_ifs <;> omega
    have hb : SimplexCategory.δ 0 ≫ backSimplexHom m (k + 1) =
        backSimplexHom (m + 1) k ≫ eqToHom (congrArg SimplexCategory.mk hmk) := by
      apply SimplexCategory.Hom.ext; ext j
      change ((backSimplexHom m (k + 1)).toOrderHom ((SimplexCategory.δ 0).toOrderHom j)).1 =
        ((eqToHom (congrArg SimplexCategory.mk hmk)).toOrderHom
          ((backSimplexHom (m + 1) k).toOrderHom j)).1
      rw [eqToHom_apply_val hmk]
      simp only [backSimplexHom_apply, delta_apply_val, Fin.val_zero]
      split_ifs <;> omega
    simp only [hf, hb, S.map_comp, hσ']
  rw [hlow, hhigh, hmid]
  have hcancel : ∀ (a b c : ZMod 2), a + b = (a + c) + (c + b) := by
    intro a b c
    calc a + b = a + (0 + b) := by rw [zero_add]
      _ = a + ((c + c) + b) := by rw [CharTwo.add_self_eq_zero c]
      _ = (a + c) + (c + b) := by ring
  exact hcancel _ _ _

private lemma skelFilt_antitone {E B : SimpSet} (p : SimpMap E B) (f m : ℕ) :
    skelFilt p (f + 1) m ≤ skelFilt p f m := by
  cases f with
  | zero => intro _ _; trivial
  | succ f' =>
    intro φ hφ σ ⟨k, α, τ', hk, hτ⟩
    exact hφ σ ⟨k, α, τ', Nat.le_succ_of_le hk, hτ⟩

private lemma skelFilt_bounded {E B : SimpSet} (p : SimpMap E B) (f m : ℕ) (h : m < f) :
    skelFilt p f m = ⊥ := by
  cases f with
  | zero => omega
  | succ f' =>
    rw [eq_bot_iff]
    intro φ hφ
    change φ = 0
    ext σ
    exact hφ σ ⟨m, 𝟙 (SimplexCategory.mk m), p.toFun m σ, by omega, B.map_id _⟩

private lemma skelFilt_d {E B : SimpSet} (p : SimpMap E B) (f m : ℕ) (x : SimpCochain E m)
    (hx : x ∈ skelFilt p f m) :
    simpCoboundary E m x ∈ skelFilt p f (m + 1) := by
  cases f with
  | zero => trivial
  | succ f' =>
    intro σ ⟨k, α, τ', hk, hτ⟩
    change ∑ i : Fin (m + 2), x (E.map (SimplexCategory.δ i) σ) = 0
    refine Finset.sum_eq_zero fun i _ => hx _ ?_
    refine ⟨k, SimplexCategory.δ i ≫ α, τ', hk, ?_⟩
    rw [B.map_comp, hτ, ← p.naturality]

private lemma skelFilt_mul {E B : SimpSet} (p : SimpMap E B) (f₁ f₂ m₁ m₂ : ℕ)
    (x : SimpCochain E m₁) (y : SimpCochain E m₂)
    (hx : x ∈ skelFilt p f₁ m₁) (hy : y ∈ skelFilt p f₂ m₂) :
    simpCup E m₁ m₂ x y ∈ skelFilt p (f₁ + f₂) (m₁ + m₂) := by
  cases f₁ with
  | zero =>
    rw [Nat.zero_add]
    cases f₂ with
    | zero => trivial
    | succ f₂' =>
      intro σ ⟨k, α, τ', hk, hτ⟩
      change x (E.map (frontSimplexHom m₁ m₂) σ) * y (E.map (backSimplexHom m₁ m₂) σ) = 0
      have hy0 : y (E.map (backSimplexHom m₁ m₂) σ) = 0 := by
        apply hy
        refine ⟨k, backSimplexHom m₁ m₂ ≫ α, τ', hk, ?_⟩
        rw [B.map_comp, hτ, ← p.naturality]
      rw [hy0, mul_zero]
  | succ f₁' =>
    cases f₂ with
    | zero =>
      rw [Nat.add_zero]
      intro σ ⟨k, α, τ', hk, hτ⟩
      change x (E.map (frontSimplexHom m₁ m₂) σ) * y (E.map (backSimplexHom m₁ m₂) σ) = 0
      have hx0 : x (E.map (frontSimplexHom m₁ m₂) σ) = 0 := by
        apply hx
        refine ⟨k, frontSimplexHom m₁ m₂ ≫ α, τ', hk, ?_⟩
        rw [B.map_comp, hτ, ← p.naturality]
      rw [hx0, zero_mul]
    | succ f₂' =>
      have hsucc : (f₁' + 1) + (f₂' + 1) = (f₁' + f₂' + 1) + 1 := by omega
      rw [hsucc]
      intro σ ⟨k, α, τ', hk, hτ⟩
      change x (E.map (frontSimplexHom m₁ m₂) σ) * y (E.map (backSimplexHom m₁ m₂) σ) = 0
      let mid : Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1) := ⟨m₁, by dsimp; omega⟩
      let v : ℕ := (α.toOrderHom mid).1
      by_cases hv : v ≤ f₁'
      · have hx0 : x (E.map (frontSimplexHom m₁ m₂) σ) = 0 := by
          apply hx
          let β : SimplexCategory.mk m₁ ⟶ SimplexCategory.mk v :=
            SimplexCategory.Hom.mk
              { toFun := fun j => ⟨(α.toOrderHom ⟨j.1, by have := j.2; dsimp at this ⊢; omega⟩).1, by
                  have hmon := α.toOrderHom.monotone (show (⟨j.1, by have := j.2; dsimp at this ⊢; omega⟩ :
                      Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1)) ≤ mid by
                    show j.1 ≤ m₁; have := j.2; dsimp at this; omega)
                  show (α.toOrderHom ⟨j.1, _⟩).1 < v + 1
                  exact Nat.lt_succ_of_le hmon⟩
                monotone' := fun j₁ j₂ hj => α.toOrderHom.monotone hj }
          let ι : SimplexCategory.mk v ⟶ SimplexCategory.mk k :=
            SimplexCategory.Hom.mk
              { toFun := fun j => ⟨j.1, by
                  have hvlt : v < k + 1 := (α.toOrderHom mid).2
                  have := j.2; dsimp at this ⊢; omega⟩
                monotone' := fun _ _ h => h }
          have hcomp : frontSimplexHom m₁ m₂ ≫ α = β ≫ ι := by
            apply SimplexCategory.Hom.ext; ext j; rfl
          refine ⟨v, β, B.map ι τ', hv, ?_⟩
          rw [← B.map_comp, ← hcomp, B.map_comp, hτ, ← p.naturality]
        rw [hx0, zero_mul]
      · have hy0 : y (E.map (backSimplexHom m₁ m₂) σ) = 0 := by
          apply hy
          have hk' : k ≤ f₁' + f₂' + 1 := hk
          have hvgt : f₁' + 1 ≤ v := by omega
          let β : SimplexCategory.mk m₂ ⟶ SimplexCategory.mk (k - v) :=
            SimplexCategory.Hom.mk
              { toFun := fun j => ⟨(α.toOrderHom ⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩).1 - v, by
                  have hlt : (α.toOrderHom ⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩).1 < k + 1 :=
                    (α.toOrderHom ⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩).2
                  have hge : v ≤ (α.toOrderHom ⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩).1 :=
                    α.toOrderHom.monotone (show mid ≤
                      (⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩ :
                        Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1)) by show m₁ ≤ m₁ + j.1; omega)
                  show (α.toOrderHom ⟨m₁ + j.1, _⟩).1 - v < (k - v) + 1
                  omega⟩
                monotone' := fun j₁ j₂ hj => by
                  have hmon : (α.toOrderHom ⟨m₁ + j₁.1, by have := j₁.2; dsimp at this ⊢; omega⟩).1 ≤
                      (α.toOrderHom ⟨m₁ + j₂.1, by have := j₂.2; dsimp at this ⊢; omega⟩).1 :=
                    α.toOrderHom.monotone (show (⟨m₁ + j₁.1, by have := j₁.2; dsimp at this ⊢; omega⟩ :
                        Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1)) ≤
                      ⟨m₁ + j₂.1, by have := j₂.2; dsimp at this ⊢; omega⟩ by show m₁ + j₁.1 ≤ m₁ + j₂.1; omega)
                  exact Nat.sub_le_sub_right hmon v }
          let ι : SimplexCategory.mk (k - v) ⟶ SimplexCategory.mk k :=
            SimplexCategory.Hom.mk
              { toFun := fun j => ⟨v + j.1, by
                  have hvlt : v < k + 1 := (α.toOrderHom mid).2
                  have := j.2; dsimp at this ⊢; omega⟩
                monotone' := fun _ _ h => Nat.add_le_add_left h v }
          have hcomp : backSimplexHom m₁ m₂ ≫ α = β ≫ ι := by
            apply SimplexCategory.Hom.ext; ext j
            have hge : v ≤ (α.toOrderHom ⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩).1 :=
              α.toOrderHom.monotone (show mid ≤
                (⟨m₁ + j.1, by have := j.2; dsimp at this ⊢; omega⟩ :
                  Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1)) by show m₁ ≤ m₁ + j.1; omega)
            change (α.toOrderHom ⟨m₁ + j.1, _⟩).1 =
              v + ((α.toOrderHom ⟨m₁ + j.1, _⟩).1 - v)
            omega
          refine ⟨k - v, β, B.map ι τ', by omega, ?_⟩
          rw [← B.map_comp, ← hcomp, B.map_comp, hτ, ← p.naturality]
        rw [hy0, mul_zero]

/-- Skeletal filtered mod 2 DGA on `C*_simp(E; ℤ₂)` induced by a simplicial map `p : E → B`. -/
def simpSkelFiltDGA {E B : SimpSet} (p : SimpMap E B) : BoundedFilteredMod2DGA where
  cochain m := SimpCochain E m
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d m := simpCoboundary E m
  d_sq m x := LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary E m) x
  one _ := 1
  d_one := by
    ext σ
    change ∑ _ : Fin 2, (1 : ZMod 2) = 0
    decide
  mul m k := simpCup E m k
  one_mul k x := simpCup_one_mul E k x
  mul_one m x := simpCup_mul_one E m x
  mul_assoc m k l x y z := simpCup_assoc E m k l x y z
  d_mul m k x y := simpCup_d_mul E m k x y
  filt f m := skelFilt p f m
  filt_zero _ := rfl
  filt_antitone f m := skelFilt_antitone p f m
  filt_bounded f m h := skelFilt_bounded p f m h
  d_filt f m x hx := skelFilt_d p f m x hx
  mul_filt f₁ f₂ m₁ m₂ x y hx hy := skelFilt_mul p f₁ f₂ m₁ m₂ x y hx hy

/-! ## Section 2: Simplicial EM Path-Pullback Fibration -/

/-- Simplicial pullback `emSimpSet 2 ×_{emSimpSet 3} emPathSimpSet 2` along
`φ : emSimpSet 2 → emSimpSet 3`. -/
def emPathPullbackSimp (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) : SimpSet where
  obj m := { p : (emSimpSet 2).obj m × (emPathSimpSet 2).obj m //
    φ.toFun m p.1 = (emPathProj 2).toFun m p.2 }
  map α p := ⟨((emSimpSet 2).map α p.1.1, (emPathSimpSet 2).map α p.1.2), by
    dsimp only
    rw [φ.naturality, p.2, ← (emPathProj 2).naturality]⟩
  map_id p := Subtype.ext (Prod.ext ((emSimpSet 2).map_id _) ((emPathSimpSet 2).map_id _))
  map_comp α β p := Subtype.ext (Prod.ext ((emSimpSet 2).map_comp _ _ _) ((emPathSimpSet 2).map_comp _ _ _))

/-- Projection `emPathPullbackSimp φ → emSimpSet 2`. -/
def emPathPullbackProj (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    SimpMap (emPathPullbackSimp φ) (emSimpSet 2) where
  toFun _ p := p.1.1
  naturality _ _ := rfl

/-- Projection `emPathPullbackSimp φ → emPathSimpSet 2`. -/
def emPathPullbackToPath (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) :
    SimpMap (emPathPullbackSimp φ) (emPathSimpSet 2) where
  toFun _ p := p.1.2
  naturality _ _ := rfl

/-- Zero `m`-simplex of `emSimpSet n`. -/
def zeroEMSimplex (n m : ℕ) : (emSimpSet n).obj m :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- Fiber inclusion `emSimpSet 2 → emPathPullbackSimp φ` over the zero base simplex (when `φ` is pointed). -/
def emPathPullbackFiberIncl (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    SimpMap (emSimpSet 2) (emPathPullbackSimp φ) where
  toFun m c := ⟨(zeroEMSimplex 2 m, (emPathFiberIncl 2).toFun m c), by
    rw [hφ0 m]
    apply Subtype.ext; funext γ
    exact (c.2.2 γ).symm⟩
  naturality α c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; funext _; rfl
    · apply Subtype.ext; funext _; rfl

/-- Skeletal filtered mod 2 DGA of `emPathPullbackProj φ`. -/
abbrev emPathPullbackDGA (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) : BoundedFilteredMod2DGA :=
  simpSkelFiltDGA (emPathPullbackProj φ)

/-- Pullback of a normalized base `m`-cocycle `z` on `emSimpSet 2` to a `Z_2^{m,0}` cycle
of `emPathPullbackDGA φ`. -/
def pullbackBaseZ2 (φ : SimpMap (emSimpSet 2) (emSimpSet 3)) (m : ℕ)
    (z : LinearMap.ker (normSimpCoboundary (emSimpSet 2) m)) :
    filtZ (emPathPullbackDGA φ) 2 m 0 :=
  ⟨simpCochainPullback (emPathPullbackProj φ) m z.1.1,
   by
     cases m with
     | zero => trivial
     | succ m' =>
       intro σ ⟨k, α, τ', hk, hτ⟩
       change z.1.1 ((emPathPullbackProj φ).toFun (m' + 1) σ) = 0
       rw [← hτ]
       exact z.1.2 _ ⟨k, α, τ', by omega, rfl⟩,
   by
     have hdz : simpCoboundary (emPathPullbackSimp φ) m
         (simpCochainPullback (emPathPullbackProj φ) m z.1.1) = 0 := by
       rw [simpCoboundary_pullback]
       have hz0 : simpCoboundary (emSimpSet 2) m z.1.1 = 0 := congrArg Subtype.val z.2
       rw [hz0, map_zero]
     change simpCoboundary (emPathPullbackSimp φ) m
       (simpCochainPullback (emPathPullbackProj φ) m z.1.1) ∈ _
     rw [hdz]
     exact Submodule.zero_mem _⟩

/-- Restriction of a `Z_2^{0,n}` cycle `x` of `emPathPullbackDGA φ` to a simplicial `n`-cocycle
on the fiber `emSimpSet 2`. -/
def fiberRestrictCocycle (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ)
    (x : filtZ (emPathPullbackDGA φ) 2 0 n) :
    LinearMap.ker (simpCoboundary (emSimpSet 2) n) :=
  ⟨simpCochainPullback (emPathPullbackFiberIncl φ hφ0) n
      (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) x.1), by
    rw [LinearMap.mem_ker, simpCoboundary_pullback]
    ext σ
    change (emPathPullbackDGA φ).d n
      (cochainCastDGA (emPathPullbackDGA φ) (Nat.zero_add n) x.1)
      ((emPathPullbackFiberIncl φ hφ0).toFun (n + 1) σ) = 0
    rw [d_cochainCastDGA]
    have hmem : cochainCastDGA (emPathPullbackDGA φ) (congrArg (· + 1) (Nat.zero_add n))
        ((emPathPullbackDGA φ).d (0 + n) x.1) ∈
        skelFilt (emPathPullbackProj φ) 2 (n + 1) :=
      cochainCastDGA_mem_filt (emPathPullbackDGA φ) (congrArg (· + 1) (Nat.zero_add n)) x.2.2
    apply hmem
    refine ⟨0, SimplexCategory.const (SimplexCategory.mk (n + 1)) (SimplexCategory.mk 0) 0,
      zeroEMSimplex 2 0, Nat.zero_le 1, ?_⟩
    apply Subtype.ext; funext _; rfl⟩

/-- Canonical compatibility of a `FibrationE2Witness` for `emPathPullbackDGA φ` with
`pullbackBaseZ2` and `fiberRestrictCocycle`. -/
def IsCanonicalPullbackE2Witness (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m)
    (W : FibrationE2Witness (emPathPullbackDGA φ)
      (geomRealMap (emPathPullbackProj φ))
      (geomRealMap (emPathPullbackFiberIncl φ hφ0))) : Prop :=
  (∀ (m : ℕ) (b : SingCohomology (emSpace 2) m)
     (z : LinearMap.ker (normSimpCoboundary (emSimpSet 2) m)),
    geomRealUnitCohom (emSimpSet 2) m b =
      simpToCohomologyClass (emSimpSet 2) m ⟨z.1.1, congrArg Subtype.val z.2⟩ →
    mkFiltPage (emPathPullbackDGA φ) 2 m 0 (pullbackBaseZ2 φ m z) = W.e2Base m b) ∧
  (∀ (n : ℕ) (f : SingCohomology (emSpace 2) n)
     (x : filtZ (emPathPullbackDGA φ) 2 0 n),
    geomRealUnitCohom (emSimpSet 2) n f =
      simpToCohomologyClass (emSimpSet 2) n (fiberRestrictCocycle φ hφ0 n x) →
    mkFiltPage (emPathPullbackDGA φ) 2 0 n x = W.e2Fiber n f)

/-! ## Section 3: Three Independent Sub-Card Obligations -/

/-- Child 1 (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL`):
Simplicial pullback model and multiplicative cohomology isomorphisms for
`ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)`. -/
def PsiLoopE2PrimeSimpModel : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
        (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m)
        (eB : ∀ m, SingCohomology psiLoopEM3 m ≃ₗ[ZMod 2] SingCohomology (emSpace 2) m)
        (eF : ∀ n, SingCohomology (psiLoopF2Prime S σ ι ψ) n ≃ₗ[ZMod 2]
          SingCohomology (emSpace 2) n)
        (eE : ∀ n, SingCohomology (psiLoopE2Prime S σ ι ψ) n ≃ₗ[ZMod 2]
          SingCohomology (GeomReal (emPathPullbackSimp φ)) n),
        (∀ m₁ m₂ b₁ b₂,
          eB (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) = cupProduct m₁ m₂ (eB m₁ b₁) (eB m₂ b₂)) ∧
        (∀ n₁ n₂ f₁ f₂,
          eF (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) = cupProduct n₁ n₂ (eF n₁ f₁) (eF n₂ f₂)) ∧
        (∀ n b,
          eE n (cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) n b) =
            cohomologyMap (geomRealMap (emPathPullbackProj φ)) n (eB n b)) ∧
        (∀ n c,
          eF n (cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) n c) =
            cohomologyMap (geomRealMap (emPathPullbackFiberIncl φ hφ0)) n (eE n c)) ∧
        eF 2 (psiLoopF2PrimeClass2 S σ ι ψ) = ι.ι 2 ∧
        eF 3 (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ)) = S.sq 1 2 (ι.ι 2) ∧
        eB 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) =
          cohomologyMap (geomRealMap φ) 3 (ι.ι 3) ∧
        eB 5 (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) =
          cohomologyMap (geomRealMap φ) 5 (S.sq 2 3 (ι.ι 3))

/-- Child 2 (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_E2`):
Canonical `FibrationE2Witness` for `emPathPullbackDGA φ`. -/
def EMPathPullbackE2Witness : Prop :=
  ∀ (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m),
    ∃ W : FibrationE2Witness (emPathPullbackDGA φ)
      (geomRealMap (emPathPullbackProj φ))
      (geomRealMap (emPathPullbackFiberIncl φ hφ0)),
      IsCanonicalPullbackE2Witness φ hφ0 W

/-- Child 3 (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_TRANSG`):
Explicit simplicial cochain witnesses for `d_2(Sq¹ ι₂) = 0`, `d_3(ι₂) = φ*(ι₃)`, and
`d_5(ι₂²) = φ*(Sq² ι₃)`. -/
def EMPathPullbackTransgressions : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∀ (ι : EMFundClasses)
      (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
      (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m)
      (W : FibrationE2Witness (emPathPullbackDGA φ)
        (geomRealMap (emPathPullbackProj φ))
        (geomRealMap (emPathPullbackFiberIncl φ hφ0))),
      IsCanonicalPullbackE2Witness φ hφ0 W →
      FiltD2Zero (emPathPullbackDGA φ) W 3 (S.sq 1 2 (ι.ι 2)) ∧
      FiltTransgresses (emPathPullbackDGA φ) W 2
        (ι.ι 2) (cohomologyMap (geomRealMap φ) 3 (ι.ι 3)) ∧
      FiltTransgresses (emPathPullbackDGA φ) W 4
        (cupProduct 2 2 (ι.ι 2) (ι.ι 2))
        (cohomologyMap (geomRealMap φ) 5 (S.sq 2 3 (ι.ι 3)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
