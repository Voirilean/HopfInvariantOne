import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

/-!
# Simplicial Prism Factorization for `skelFilt (emPathProj n)`

Proves that for `n ≥ 1`, any `(q + 1)`-cocycle `θ` on `emPathSimpSet n` lying in
`skelFilt (emPathProj n) (q + 1) (q + 1)` is constant on fibers of `emPathProj n` and therefore
factors through a simplicial `(q + 1)`-cocycle `ψ` on `emSimpSet (n + 1)` vanishing on the
degenerate zero simplex `zeroEMCocycle (n + 1) (q + 1)`. Also provides the basepoint-vanishing
coboundary adjustment lemma `adjust_coboundary_zero`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.SkelFactor

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

private def stepHom (m r : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.mkHom
    ⟨fun j => if j.1 < r then 0 else 1, fun a b hab => by
      change (if a.1 < r then (0 : Fin 2) else 1) ≤ (if b.1 < r then 0 else 1)
      by_cases ha : a.1 < r
      · by_cases hb : b.1 < r <;> simp [ha, hb]
      · have hb : ¬ b.1 < r := fun hb => ha (lt_of_le_of_lt hab hb)
        simp [ha, hb]⟩

private lemma stepHom_zero (m : ℕ) : stepHom m 0 = const1Hom m := by
  apply SimplexCategory.Hom.ext; ext j; simp [stepHom, const1Hom]

private lemma stepHom_top (m : ℕ) : stepHom m (m + 1) = const0Hom m := by
  apply SimplexCategory.Hom.ext; ext j
  have hj : j.1 < m + 1 := j.2
  simp [stepHom, const0Hom, hj]

private lemma delta_castSucc_comp_shufI (m : ℕ) (k : Fin (m + 1)) :
    SimplexCategory.δ k.castSucc ≫ shufI m k = stepHom m k.1 := by
  apply SimplexCategory.Hom.ext; ext j
  change (if (k.castSucc.succAbove j).1 ≤ k.1 then (0 : Fin 2) else 1).1 =
    (if j.1 < k.1 then (0 : Fin 2) else 1).1
  by_cases hj : j.1 < k.1
  · have hlt : j.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hj
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos hj, if_pos (by simp; omega)]
  · have hle : k.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr (Nat.le_of_not_lt hj)
    rw [Fin.succAbove_of_le_castSucc _ _ hle, if_neg hj, if_neg (by simp; omega)]

private lemma delta_succ_comp_shufI (m : ℕ) (k : Fin (m + 1)) :
    SimplexCategory.δ k.succ ≫ shufI m k = stepHom m (k.1 + 1) := by
  apply SimplexCategory.Hom.ext; ext j
  change (if (k.succ.succAbove j).1 ≤ k.1 then (0 : Fin 2) else 1).1 =
    (if j.1 < k.1 + 1 then (0 : Fin 2) else 1).1
  by_cases hj : j.1 < k.1 + 1
  · have hlt : j.castSucc < k.succ := by show j.1 < k.1 + 1; exact hj
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos hj, if_pos (by simp; omega)]
  · have hle : k.succ ≤ j.castSucc := by show k.1 + 1 ≤ j.1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, if_neg hj, if_neg (by simp; omega)]

private lemma telescoping_sum_zmod2 (f : ℕ → ZMod 2) :
    ∀ r : ℕ, ∑ k : Fin r, (f k.1 + f (k.1 + 1)) = f 0 + f r
  | 0 => by simp [CharTwo.add_self_eq_zero]
  | r + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [telescoping_sum_zmod2 f r]
    have : f 0 + f r + (f r + f (r + 1)) = f 0 + (f r + f r) + f (r + 1) := by ring
    rw [this, CharTwo.add_self_eq_zero, add_zero]

private def prismB {n' m d : ℕ} (b : (emPathSimpSet n').obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathSimpSet n').obj d :=
  ⟨fun β => if ∀ i : Fin (n' + 1), ε.toOrderHom (β.toOrderHom i) = 1 then b.1 (β ≫ α) else 0,
   fun β hβ => by
     dsimp only
     rw [b.2 (β ≫ α) (fun hinj => hβ (Function.Injective.of_comp hinj))]
     split_ifs <;> rfl⟩

private lemma map_prismB {n' m d d' : ℕ} (b : (emPathSimpSet n').obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (f : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) :
    (emPathSimpSet n').map f (prismB b α ε) = prismB b (f ≫ α) (f ≫ ε) := by
  apply Subtype.ext; funext β
  change (if ∀ i : Fin (n' + 1), ε.toOrderHom ((β ≫ f).toOrderHom i) = 1
      then b.1 ((β ≫ f) ≫ α) else 0) =
    (if ∀ i : Fin (n' + 1), (f ≫ ε).toOrderHom (β.toOrderHom i) = 1
      then b.1 (β ≫ (f ≫ α)) else 0)
  simp only [Category.assoc]; rfl

private def prismSimplex {n' m d : ℕ}
    (σ₁ : (emPathSimpSet (n' + 1)).obj m) (b : (emPathSimpSet n').obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathSimpSet (n' + 1)).obj d :=
  addEMCochain ((emPathSimpSet (n' + 1)).map α σ₁)
    ((emPathFiberIncl (n' + 1)).toFun d ((emPathProj n').toFun d (prismB b α ε)))

private lemma map_prismSimplex {n' m d d' : ℕ}
    (σ₁ : (emPathSimpSet (n' + 1)).obj m) (b : (emPathSimpSet n').obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (f : SimplexCategory.mk d' ⟶ SimplexCategory.mk d) :
    (emPathSimpSet (n' + 1)).map f (prismSimplex σ₁ b α ε) =
      prismSimplex σ₁ b (f ≫ α) (f ≫ ε) := by
  apply Subtype.ext; funext γ
  have hB : (emPathProj n').toFun d' (prismB b (f ≫ α) (f ≫ ε)) =
      (emSimpSet (n' + 1)).map f ((emPathProj n').toFun d (prismB b α ε)) := by
    rw [← map_prismB, (emPathProj n').naturality]
  change σ₁.1 ((γ ≫ f) ≫ α) +
      ((emPathProj n').toFun d (prismB b α ε)).1 (γ ≫ f) =
    σ₁.1 (γ ≫ (f ≫ α)) +
      ((emPathProj n').toFun d' (prismB b (f ≫ α) (f ≫ ε))).1 γ
  rw [hB, Category.assoc]; rfl

private lemma proj_prismSimplex {n' m d : ℕ}
    (σ₁ : (emPathSimpSet (n' + 1)).obj m) (b : (emPathSimpSet n').obj m)
    (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m)
    (ε : SimplexCategory.mk d ⟶ SimplexCategory.mk 1) :
    (emPathProj (n' + 1)).toFun d (prismSimplex σ₁ b α ε) =
      (emSimpSet (n' + 2)).map α ((emPathProj (n' + 1)).toFun m σ₁) := by
  apply Subtype.ext; funext γ
  have hcoc := ((emPathProj n').toFun d (prismB b α ε)).2.2 γ
  change ∑ i : Fin (n' + 3),
      (σ₁.1 ((SimplexCategory.δ i ≫ γ) ≫ α) +
        ((emPathProj n').toFun d (prismB b α ε)).1 (SimplexCategory.δ i ≫ γ)) =
    ∑ i : Fin (n' + 3), σ₁.1 (SimplexCategory.δ i ≫ (γ ≫ α))
  rw [Finset.sum_add_distrib, hcoc, add_zero]
  simp only [Category.assoc]

private lemma prismSimplex_const0 {n' m : ℕ}
    (σ₁ : (emPathSimpSet (n' + 1)).obj m) (b : (emPathSimpSet n').obj m) :
    prismSimplex σ₁ b (𝟙 _) (const0Hom m) = σ₁ := by
  apply Subtype.ext; funext γ
  have hzero : prismB b (𝟙 _) (const0Hom m) = zeroEMCochain n' m := by
    apply Subtype.ext; funext β
    have hnot : ¬ ∀ i : Fin (n' + 1), (const0Hom m).toOrderHom (β.toOrderHom i) = 1 := by
      intro h; have := h 0; change (0 : Fin 2) = 1 at this; exact zero_ne_one this
    change (if ∀ i : Fin (n' + 1), (const0Hom m).toOrderHom (β.toOrderHom i) = 1
      then b.1 (β ≫ 𝟙 _) else 0) = 0
    rw [if_neg hnot]
  change σ₁.1 (γ ≫ 𝟙 _) + ((emPathProj n').toFun m (prismB b (𝟙 _) (const0Hom m))).1 γ = σ₁.1 γ
  rw [hzero, Category.comp_id]
  have hproj0 : ((emPathProj n').toFun m (zeroEMCochain n' m)).1 γ = 0 := by
    change ∑ _ : Fin (n' + 2), (0 : ZMod 2) = 0; simp
  rw [hproj0, add_zero]

private lemma emPathProj_coneSec (n k : ℕ) (σ : (emSimpSet (n + 1)).obj k) :
    (emPathProj n).toFun k (coneSec n k σ) = σ :=
  pathProj_coneSec n k σ

private lemma prismSimplex_const1 {n' m : ℕ}
    (σ₁ σ₂ : (emPathSimpSet (n' + 1)).obj m)
    (c : (emSimpSet (n' + 1)).obj m)
    (hc : ∀ γ, c.1 γ = σ₁.1 γ + σ₂.1 γ) :
    prismSimplex σ₁ (coneSec n' m c) (𝟙 _) (const1Hom m) = σ₂ := by
  apply Subtype.ext; funext γ
  have hB : prismB (coneSec n' m c) (𝟙 _) (const1Hom m) = coneSec n' m c := by
    apply Subtype.ext; funext β
    change (if ∀ _ : Fin (n' + 1), (1 : Fin 2) = 1 then (coneSec n' m c).1 (β ≫ 𝟙 _) else 0) = _
    simp
  change σ₁.1 (γ ≫ 𝟙 _) +
      ((emPathProj n').toFun m (prismB (coneSec n' m c) (𝟙 _) (const1Hom m))).1 γ = σ₂.1 γ
  rw [hB, Category.comp_id, emPathProj_coneSec, hc γ]
  have : σ₁.1 γ + (σ₁.1 γ + σ₂.1 γ) = (σ₁.1 γ + σ₁.1 γ) + σ₂.1 γ := by ring
  rw [this, CharTwo.add_self_eq_zero, zero_add]

/-- A `(q + 1)`-cocycle in `skelFilt (emPathProj n) (q + 1) (q + 1)` is constant on fibers. -/
lemma skelFilt_cocycle_fiber_const {n q : ℕ} (hn : 1 ≤ n)
    (θ : SimpCochain (emPathSimpSet n) (q + 1))
    (hθ_coc : simpCoboundary (emPathSimpSet n) (q + 1) θ = 0)
    (hθ_filt : θ ∈ skelFilt (emPathProj n) (q + 1) (q + 1))
    (σ₁ σ₂ : (emPathSimpSet n).obj (q + 1))
    (hproj : (emPathProj n).toFun (q + 1) σ₁ = (emPathProj n).toFun (q + 1) σ₂) :
    θ σ₁ = θ σ₂ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let c : (emSimpSet (n' + 1)).obj (q + 1) :=
    ⟨fun γ => σ₁.1 γ + σ₂.1 γ,
     fun γ hγ => by dsimp only; rw [σ₁.2 γ hγ, σ₂.2 γ hγ, add_zero],
     fun γ => by
       rw [Finset.sum_add_distrib]
       have heq := congrFun (congrArg Subtype.val hproj) γ
       change ((emPathProj (n' + 1)).toFun (q + 1) σ₁).1 γ +
         ((emPathProj (n' + 1)).toFun (q + 1) σ₂).1 γ = 0
       rw [heq]; exact CharTwo.add_self_eq_zero _⟩
  let b : (emPathSimpSet n').obj (q + 1) := coneSec n' (q + 1) c
  let m := q + 1
  have hsum_zero :
      ∑ k : Fin (m + 1),
        ∑ i : Fin (m + 2),
          θ (prismSimplex σ₁ b (SimplexCategory.δ i ≫ SimplexCategory.σ k)
              (SimplexCategory.δ i ≫ shufI m k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun hθ_coc (prismSimplex σ₁ b (SimplexCategory.σ k) (shufI m k))
    change ∑ i : Fin (m + 2),
      θ ((emPathSimpSet (n' + 1)).map (SimplexCategory.δ i)
        (prismSimplex σ₁ b (SimplexCategory.σ k) (shufI m k))) = 0 at hk
    simpa only [map_prismSimplex] using hk
  have hside : ∀ (k : Fin (m + 1)) (i : Fin (m + 2)),
      i ≠ k.castSucc → i ≠ k.succ →
      θ (prismSimplex σ₁ b (SimplexCategory.δ i ≫ SimplexCategory.σ k)
          (SimplexCategory.δ i ≫ shufI m k)) = 0 := by
    intro k i hi1 hi2
    apply hθ_filt
    rw [proj_prismSimplex]
    have hnotinj : ¬ Function.Injective (SimplexCategory.δ i ≫ SimplexCategory.σ k).toOrderHom := by
      intro hinj
      have h1 : k.castSucc ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi1.symm
      have h2 : k.succ ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hi2.symm
      rcases h1 with ⟨a₁, ha₁⟩; rcases h2 with ⟨a₂, ha₂⟩
      have hEq : a₁ = a₂ := hinj (by
        change k.predAbove (i.succAbove a₁) = k.predAbove (i.succAbove a₂)
        rw [ha₁, ha₂]
        rw [Fin.predAbove_of_le_castSucc k k.castSucc le_rfl,
            Fin.predAbove_of_castSucc_lt k k.succ (Fin.castSucc_lt_succ k)]
        simp)
      subst hEq
      exact Fin.ne_of_lt (Fin.castSucc_lt_succ k) (ha₁.symm.trans ha₂)
    obtain ⟨p, β, hfac⟩ := factor_through_sigma (SimplexCategory.δ i ≫ SimplexCategory.σ k) hnotinj
    refine ⟨q, SimplexCategory.σ p,
      (emSimpSet (n' + 2)).map β ((emPathProj (n' + 1)).toFun m σ₁), le_rfl, ?_⟩
    rw [← (emSimpSet (n' + 2)).map_comp, hfac]
  have hreduce :
      (∑ k : Fin (m + 1),
        ∑ i : Fin (m + 2),
          θ (prismSimplex σ₁ b (SimplexCategory.δ i ≫ SimplexCategory.σ k)
              (SimplexCategory.δ i ≫ shufI m k))) =
      ∑ k : Fin (m + 1),
        (θ (prismSimplex σ₁ b (𝟙 _) (stepHom m k.1)) +
         θ (prismSimplex σ₁ b (𝟙 _) (stepHom m (k.1 + 1)))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_subset (s₁ := {k.castSucc, k.succ}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (Fin.castSucc_lt_succ k).ne,
          delta_castSucc_comp_sigma k, delta_succ_comp_sigma k,
          delta_castSucc_comp_shufI m k, delta_succ_comp_shufI m k]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hside k i hi.1 hi.2
  rw [hreduce, telescoping_sum_zmod2 (fun r => θ (prismSimplex σ₁ b (𝟙 _) (stepHom m r))) (m + 1),
      stepHom_zero, stepHom_top, prismSimplex_const0,
      prismSimplex_const1 σ₁ σ₂ c (fun _ => rfl)] at hsum_zero
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hsum_zero
  exact hsum_zero.symm

/-- Factorization of a `(q + 1)`-cocycle in `skelFilt (emPathProj n) (q + 1) (q + 1)` through
a simplicial `(q + 1)`-cocycle on `emSimpSet (n + 1)` vanishing on `zeroEMCocycle`. -/
lemma skelFilt_cocycle_factors {n q : ℕ} (hn : 1 ≤ n)
    (θ : SimpCochain (emPathSimpSet n) (q + 1))
    (hθ_coc : simpCoboundary (emPathSimpSet n) (q + 1) θ = 0)
    (hθ_filt : θ ∈ skelFilt (emPathProj n) (q + 1) (q + 1)) :
    ∃ ψ : SimpCochain (emSimpSet (n + 1)) (q + 1),
      simpCoboundary (emSimpSet (n + 1)) (q + 1) ψ = 0 ∧
      simpCochainPullback (emPathProj n) (q + 1) ψ = θ ∧
      ψ (zeroEMCocycle (n + 1) (q + 1)) = 0 := by
  let ψ : SimpCochain (emSimpSet (n + 1)) (q + 1) := fun τ => θ (coneSec n (q + 1) τ)
  have hpull : simpCochainPullback (emPathProj n) (q + 1) ψ = θ := by
    ext σ
    exact skelFilt_cocycle_fiber_const hn θ hθ_coc hθ_filt
      (coneSec n (q + 1) ((emPathProj n).toFun (q + 1) σ)) σ
      (emPathProj_coneSec n (q + 1) _)
  have hψ_coc : simpCoboundary (emSimpSet (n + 1)) (q + 1) ψ = 0 := by
    ext ρ
    have h1 := congrFun (simpCoboundary_pullback (emPathProj n) (q + 1) ψ) (coneSec n (q + 2) ρ)
    rw [hpull, hθ_coc] at h1
    simpa [simpCochainPullback, emPathProj_coneSec] using h1.symm
  have hψ_zero : ψ (zeroEMCocycle (n + 1) (q + 1)) = 0 := by
    apply hθ_filt
    rw [emPathProj_coneSec]
    let c0 : SimplexCategory.mk (q + 1) ⟶ SimplexCategory.mk 0 :=
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    exact ⟨0, c0, zeroEMCocycle (n + 1) 0, Nat.zero_le q, rfl⟩
  exact ⟨ψ, hψ_coc, hpull, hψ_zero⟩

/-- For `q ≥ 1`, any `q`-cochain `η` on `emSimpSet (n + 1)` whose coboundary vanishes on
`zeroEMCocycle (n + 1) (q + 1)` can be adjusted without changing `d η` so that
`η (zeroEMCocycle (n + 1) q) = 0`. -/
lemma adjust_coboundary_zero {n q : ℕ} (hq : 1 ≤ q)
    (η : SimpCochain (emSimpSet (n + 1)) q)
    (hη : simpCoboundary (emSimpSet (n + 1)) q η (zeroEMCocycle (n + 1) (q + 1)) = 0) :
    ∃ η' : SimpCochain (emSimpSet (n + 1)) q,
      simpCoboundary (emSimpSet (n + 1)) q η' = simpCoboundary (emSimpSet (n + 1)) q η ∧
      η' (zeroEMCocycle (n + 1) q) = 0 := by
  by_cases hpar : Odd q
  · refine ⟨η, rfl, ?_⟩
    change ∑ _ : Fin (q + 2), η (zeroEMCocycle (n + 1) q) = 0 at hη
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hη
    rcases hpar with ⟨k, rfl⟩
    have hodd : ((2 * k + 1 + 2 : ℕ) : ZMod 2) = 1 := by
      have : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [this]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp
    rw [hodd, one_mul] at hη
    exact hη
  · have heven : Even q := Nat.not_odd_iff_even.mp hpar
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    let c₀ : ZMod 2 := η (zeroEMCocycle (n + 1) (q' + 1))
    let γ : SimpCochain (emSimpSet (n + 1)) q' := fun _ => c₀
    refine ⟨η + simpCoboundary (emSimpSet (n + 1)) q' γ, ?_, ?_⟩
    · have hdd : simpCoboundary (emSimpSet (n + 1)) (q' + 1)
          (simpCoboundary (emSimpSet (n + 1)) q' γ) = 0 :=
        LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emSimpSet (n + 1)) q') γ
      rw [map_add, hdd, add_zero]
    · change η (zeroEMCocycle (n + 1) (q' + 1)) +
        ∑ _ : Fin (q' + 2), c₀ = 0
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases heven with ⟨k, hk⟩
      have hodd : ((q' + 2 : ℕ) : ZMod 2) = 1 := by
        have : q' + 2 = 2 * k + 1 := by omega
        rw [this]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp
      rw [hodd, one_mul]
      exact CharTwo.add_self_eq_zero c₀

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.SkelFactor
