import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl

/-!
# Simplicial Cup Product and Homotopy Invariance

Defines the Alexander–Whitney cup product on `SimpCohomology S`, proves that
`geomRealUnitCohom S` is a graded ring isomorphism `(SingCohomology (GeomReal S), cupProduct) ≃
(SimpCohomology S, simpCupProduct)`, and proves simplicial homotopy invariance of
`simpCohomologyMap` via `geomRealHomotopyOfSimp`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl

/-- Cast of a simplicial cochain along a degree equality. -/
def simpCochainCast {S : SimpSet} {m n : ℕ} (h : m = n) :
    SimpCochain S m →ₗ[ZMod 2] SimpCochain S n where
  toFun c x := c (S.map (eqToHom (congrArg SimplexCategory.mk h)) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma simpCochainCast_apply {S : SimpSet} {m n : ℕ} (h : m = n) (c : SimpCochain S m) (x : S.obj n) :
    simpCochainCast h c x = c (S.map (eqToHom (congrArg SimplexCategory.mk h)) x) := rfl

/-- Simplicial Alexander–Whitney cup product on cochains. -/
def simpCupCochain (S : SimpSet) (p q : ℕ) :
    SimpCochain S p →ₗ[ZMod 2] SimpCochain S q →ₗ[ZMod 2] SimpCochain S (p + q) where
  toFun φ :=
    { toFun := fun ψ x => φ (S.map (frontSimplexHom p q) x) * ψ (S.map (backSimplexHom p q) x)
      map_add' := fun ψ₁ ψ₂ => by ext x; simp [mul_add]
      map_smul' := fun r ψ => by ext x; simp [mul_left_comm] }
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext; intro ψ; ext x; simp [add_mul]
  map_smul' r φ := by
    apply LinearMap.ext; intro ψ; ext x; simp [mul_assoc]

/-- Pullback of simplicial cochains preserves the Alexander–Whitney cup product. -/
lemma simpCochainPullback_simpCupCochain {S T : SimpSet} (f : SimpMap S T) (p q : ℕ)
    (φ : SimpCochain T p) (ψ : SimpCochain T q) :
    simpCochainPullback f (p + q) (simpCupCochain T p q φ ψ) =
      simpCupCochain S p q (simpCochainPullback f p φ) (simpCochainPullback f q ψ) := by
  ext x
  change φ (T.map (frontSimplexHom p q) (f.toFun (p + q) x)) *
      ψ (T.map (backSimplexHom p q) (f.toFun (p + q) x)) =
    φ (f.toFun p (S.map (frontSimplexHom p q) x)) *
      ψ (f.toFun q (S.map (backSimplexHom p q) x))
  rw [f.naturality, f.naturality]

private lemma eqToHom_simplex_val' {m n : ℕ} (h : m = n) (x : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom x : ℕ) = x.1 := by
  subst h; rfl

private lemma delta_val' {n : ℕ} (p : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ p).toOrderHom x : ℕ) = if x.1 < p.1 then x.1 else x.1 + 1 := by
  change (p.succAbove x).1 = _
  by_cases h : x.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p x (show x.castSucc < p from h), if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc p x (show p ≤ x.castSucc from Nat.not_lt.mp h), if_neg h]; rfl

private lemma front_val' (p q : ℕ) (x : Fin (p + 1)) :
    ((frontSimplexHom p q).toOrderHom x : ℕ) = x.1 := rfl

private lemma back_val' (p q : ℕ) (x : Fin (q + 1)) :
    ((backSimplexHom p q).toOrderHom x : ℕ) = p + x.1 := rfl

private lemma front_δ_le {p q : ℕ} (i : Fin (p + 2)) :
    frontSimplexHom p q ≫ SimplexCategory.δ ⟨i.1, by omega⟩ =
      SimplexCategory.δ i ≫ frontSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  have hL : ((SimplexCategory.δ (⟨i.1, by omega⟩ : Fin (p + q + 2))).toOrderHom
      ((frontSimplexHom p q).toOrderHom x) : ℕ) = if x.1 < i.1 then x.1 else x.1 + 1 := by
    rw [delta_val', front_val']
  have hR : ((eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1)))).toOrderHom
      ((frontSimplexHom (p + 1) q).toOrderHom ((SimplexCategory.δ i).toOrderHom x)) : ℕ) =
      if x.1 < i.1 then x.1 else x.1 + 1 := by
    rw [eqToHom_simplex_val' (by omega : (p + 1) + q = p + (q + 1)), front_val', delta_val']
  exact hL.trans hR.symm

private lemma back_δ_le {p q : ℕ} (i : Fin (p + 1)) :
    backSimplexHom p q ≫ SimplexCategory.δ ⟨i.1, by omega⟩ =
      backSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  have hi : i.1 < p + 1 := i.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val' (by omega : (p + 1) + q = p + (q + 1)),
    back_val' (p + 1) q, delta_val', back_val' p q]
  dsimp only
  split_ifs <;> omega

private lemma front_δ_ge {p q : ℕ} (j : Fin (q + 1)) :
    frontSimplexHom p q ≫ SimplexCategory.δ ⟨p + 1 + j.1, by omega⟩ =
      frontSimplexHom p (q + 1) := by
  ext x
  have hx : x.1 < p + 1 := x.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [delta_val', front_val' p q, front_val' p (q + 1)]
  dsimp only
  split_ifs <;> omega

private lemma back_δ_ge {p q : ℕ} (j : Fin (q + 2)) :
    backSimplexHom p q ≫ SimplexCategory.δ ⟨p + j.1, by omega⟩ =
      SimplexCategory.δ j ≫ backSimplexHom p (q + 1) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [back_val' p (q + 1), delta_val', back_val' p q, delta_val']
  dsimp only
  split_ifs <;> omega

private lemma front_last {p q : ℕ} :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ frontSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) =
      frontSimplexHom p (q + 1) := by
  ext x
  have hx : x.1 < p + 1 := x.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val' (by omega : (p + 1) + q = p + (q + 1)),
    front_val' (p + 1) q, delta_val', front_val' p (q + 1)]
  simp only [Fin.val_last]
  split_ifs <;> omega

private lemma back_zero {p q : ℕ} :
    SimplexCategory.δ (0 : Fin (q + 2)) ≫ backSimplexHom p (q + 1) =
      backSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_simplex_val' (by omega : (p + 1) + q = p + (q + 1)),
    back_val' (p + 1) q x,
    back_val' p (q + 1) ((SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom x),
    delta_val']
  simp only [Fin.val_zero]
  split_ifs <;> omega

/-- Leibniz rule for the simplicial Alexander–Whitney cup product. -/
theorem simpCoboundary_simpCupCochain (S : SimpSet) (p q : ℕ)
    (φ : SimpCochain S p) (ψ : SimpCochain S q) :
    simpCoboundary S (p + q) (simpCupCochain S p q φ ψ) =
      simpCochainCast (by omega : (p + 1) + q = p + (q + 1))
        (simpCupCochain S (p + 1) q (simpCoboundary S p φ) ψ) +
      simpCupCochain S p (q + 1) φ (simpCoboundary S q ψ) := by
  ext x
  have h1 : (p + 1) + q = p + (q + 1) := by omega
  let e : SimplexCategory.mk ((p + 1) + q) ⟶ SimplexCategory.mk (p + (q + 1)) :=
    eqToHom (congrArg SimplexCategory.mk h1)
  let F : Fin (p + q + 2) → ZMod 2 := fun k =>
    φ (S.map (frontSimplexHom p q) (S.map (SimplexCategory.δ k) x)) *
    ψ (S.map (backSimplexHom p q) (S.map (SimplexCategory.δ k) x))
  have hlhs : (∑ k : Fin (p + q + 2), F k) =
      (∑ i : Fin (p + 1), F ⟨i.1, by omega⟩) +
      (∑ j : Fin (q + 1), F ⟨p + 1 + j.1, by omega⟩) := by
    have hcard : (p + 1) + (q + 1) = p + q + 2 := by omega
    rw [← Equiv.sum_comp (finCongr hcard), Fin.sum_univ_add]; rfl
  have htermL : ∀ i : Fin (p + 1),
      F ⟨i.1, by omega⟩ =
        φ (S.map (SimplexCategory.δ i.castSucc) (S.map (frontSimplexHom (p + 1) q) (S.map e x))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e x)) := by
    intro i; dsimp only [F]
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp]
    congr 1
    · rw [Category.assoc, ← front_δ_le (p := p) (q := q) i.castSucc]; rfl
    · rw [back_δ_le (p := p) (q := q) i]
  have htermR : ∀ j : Fin (q + 1),
      F ⟨p + 1 + j.1, by omega⟩ =
        φ (S.map (frontSimplexHom p (q + 1)) x) *
        ψ (S.map (SimplexCategory.δ j.succ) (S.map (backSimplexHom p (q + 1)) x)) := by
    intro j; dsimp only [F]
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp]
    congr 1
    · rw [front_δ_ge (p := p) (q := q) j]
    · have hidx : (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) = ⟨p + j.succ.1, by omega⟩ := by
        ext; simp [Fin.val_succ]; omega
      rw [hidx, back_δ_ge (p := p) (q := q) j.succ]
  have hmid :
      φ (S.map (SimplexCategory.δ (Fin.last (p + 1))) (S.map (frontSimplexHom (p + 1) q) (S.map e x))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e x)) =
      φ (S.map (frontSimplexHom p (q + 1)) x) *
        ψ (S.map (SimplexCategory.δ (0 : Fin (q + 2))) (S.map (backSimplexHom p (q + 1)) x)) := by
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp]
    congr 1
    · rw [Category.assoc, front_last (p := p) (q := q)]
    · rw [← back_zero (p := p) (q := q)]
  let Lsum : ZMod 2 := ∑ i : Fin (p + 1),
    φ (S.map (SimplexCategory.δ i.castSucc) (S.map (frontSimplexHom (p + 1) q) (S.map e x))) *
      ψ (S.map (backSimplexHom (p + 1) q) (S.map e x))
  let Rsum : ZMod 2 := ∑ j : Fin (q + 1),
    φ (S.map (frontSimplexHom p (q + 1)) x) *
      ψ (S.map (SimplexCategory.δ j.succ) (S.map (backSimplexHom p (q + 1)) x))
  let M : ZMod 2 :=
    φ (S.map (frontSimplexHom p (q + 1)) x) *
      ψ (S.map (SimplexCategory.δ (0 : Fin (q + 2))) (S.map (backSimplexHom p (q + 1)) x))
  have hL_eq : (∑ k : Fin (p + q + 2), F k) = Lsum + Rsum := by
    rw [hlhs]; simp_rw [htermL, htermR]; rfl
  have hR_eq :
      (∑ i : Fin (p + 2),
        φ (S.map (SimplexCategory.δ i) (S.map (frontSimplexHom (p + 1) q) (S.map e x)))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e x)) +
      φ (S.map (frontSimplexHom p (q + 1)) x) *
        (∑ j : Fin (q + 2),
          ψ (S.map (SimplexCategory.δ j) (S.map (backSimplexHom p (q + 1)) x))) =
      (Lsum + M) + (M + Rsum) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Fin.sum_univ_castSucc, hmid]
    · rw [Fin.sum_univ_succ]
  change (∑ k : Fin (p + q + 2), F k) =
      (∑ i : Fin (p + 2),
        φ (S.map (SimplexCategory.δ i) (S.map (frontSimplexHom (p + 1) q) (S.map e x)))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e x)) +
      φ (S.map (frontSimplexHom p (q + 1)) x) *
        (∑ j : Fin (q + 2),
          ψ (S.map (SimplexCategory.δ j) (S.map (backSimplexHom p (q + 1)) x)))
  rw [hL_eq, hR_eq]
  have hMM : M + M = 0 := CharTwo.add_self_eq_zero M
  calc Lsum + Rsum = Lsum + (M + M) + Rsum := by rw [hMM, add_zero]
    _ = (Lsum + M) + (M + Rsum) := by abel

/-- Unit `1 ∈ H^0_simp(S; ℤ₂)`. -/
def simpCohomologyOne (S : SimpSet) : SimpCohomology S 0 :=
  ⟨fun _ => 1, by
    ext x
    change ∑ _ : Fin 2, (1 : ZMod 2) = 0
    decide⟩

lemma geomRealUnitCohom_one (S : SimpSet) :
    geomRealUnitCohom S 0 (cohomologyOne (GeomReal S)) = simpCohomologyOne S := by
  apply Subtype.ext; ext x; rfl

/-- Linear equivalence `H^q(|S|; ℤ₂) ≃ₗ H^q_simp(S; ℤ₂)` from `geomRealCohomIso`. -/
noncomputable def geomRealUnitCohomEquiv (S : SimpSet) (q : ℕ) :
    SingCohomology (GeomReal S) q ≃ₗ[ZMod 2] SimpCohomology S q :=
  LinearEquiv.ofBijective (geomRealUnitCohom S q) (geomRealCohomIso S q)

/-- Simplicial cup product transported via `geomRealUnitCohomEquiv`. -/
noncomputable def simpCupProduct (S : SimpSet) (p q : ℕ) :
    SimpCohomology S p →ₗ[ZMod 2] SimpCohomology S q →ₗ[ZMod 2] SimpCohomology S (p + q) :=
  { toFun := fun x =>
      { toFun := fun y =>
          geomRealUnitCohom S (p + q)
            (cupProduct p q ((geomRealUnitCohomEquiv S p).symm x)
              ((geomRealUnitCohomEquiv S q).symm y))
        map_add' := fun y₁ y₂ => by simp [map_add]
        map_smul' := fun r y => by simp [map_smul] }
    map_add' := fun x₁ x₂ => by apply LinearMap.ext; intro y; simp [map_add]
    map_smul' := fun r x => by apply LinearMap.ext; intro y; simp [map_smul] }

lemma geomRealUnitCohom_cupProduct (S : SimpSet) (p q : ℕ)
    (x : SingCohomology (GeomReal S) p) (y : SingCohomology (GeomReal S) q) :
    geomRealUnitCohom S (p + q) (cupProduct p q x y) =
      simpCupProduct S p q (geomRealUnitCohom S p x) (geomRealUnitCohom S q y) := by
  change geomRealUnitCohom S (p + q) (cupProduct p q x y) =
    geomRealUnitCohom S (p + q)
      (cupProduct p q ((geomRealUnitCohomEquiv S p).symm (geomRealUnitCohomEquiv S p x))
        ((geomRealUnitCohomEquiv S q).symm (geomRealUnitCohomEquiv S q y)))
  simp

private lemma simpCupCocycle_left_coboundary (S : SimpSet) (p q : ℕ)
    (α : SimpCochain S p) (b : LinearMap.ker (simpCoboundary S q))
    (hc : simpCoboundary S ((p + 1) + q)
      (simpCupCochain S (p + 1) q (simpCoboundary S p α) b.1) = 0) :
    simpToCohomologyClass S ((p + 1) + q)
      ⟨simpCupCochain S (p + 1) q (simpCoboundary S p α) b.1, hc⟩ = 0 := by
  have h1 : (p + 1) + q = (p + q) + 1 := by omega
  have hrel := simpCoboundary_simpCupCochain S p q α b.1
  rw [b.2, map_zero, add_zero] at hrel
  have hcast : ∀ {k : ℕ} (hk : (p + q) + 1 = k) (c : LinearMap.ker (simpCoboundary S ((p + q) + 1))),
      c.1 ∈ LinearMap.range (simpCoboundary S (p + q)) →
      simpToCohomologyClass S k (hk ▸ c) = 0 := by
    intro k hk c ⟨β, hβ⟩
    subst hk
    change Submodule.Quotient.mk c = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨β, Subtype.ext hβ⟩
  let c : LinearMap.ker (simpCoboundary S ((p + q) + 1)) :=
    ⟨simpCoboundary S (p + q) (simpCupCochain S p q α b.1),
      LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary S (p + q)) _⟩
  have hceq : (h1.symm ▸ c : LinearMap.ker (simpCoboundary S ((p + 1) + q))) =
      ⟨simpCupCochain S (p + 1) q (simpCoboundary S p α) b.1, hc⟩ := by
    have hval : ∀ {m k : ℕ} (hm : m = k) (z : LinearMap.ker (simpCoboundary S m)),
        (hm ▸ z : LinearMap.ker (simpCoboundary S k)).1 = simpCochainCast hm z.1 := by
      intro m k hm z; subst hm; ext s; simp [simpCochainCast, S.map_id]
    apply Subtype.ext
    rw [hval]
    ext s
    rw [simpCochainCast_apply]
    have h2 := congrFun hrel (S.map (eqToHom (congrArg SimplexCategory.mk h1.symm)) s)
    dsimp only [c]
    rw [h2, simpCochainCast_apply, ← S.map_comp, eqToHom_trans, eqToHom_refl, S.map_id]
  rw [← hceq]
  exact hcast h1.symm c ⟨simpCupCochain S p q α b.1, rfl⟩

private lemma simpCupCocycle_right_coboundary (S : SimpSet) (p q : ℕ)
    (a : LinearMap.ker (simpCoboundary S p)) (β : SimpCochain S q)
    (hc : simpCoboundary S (p + (q + 1))
      (simpCupCochain S p (q + 1) a.1 (simpCoboundary S q β)) = 0) :
    simpToCohomologyClass S (p + (q + 1))
      ⟨simpCupCochain S p (q + 1) a.1 (simpCoboundary S q β), hc⟩ = 0 := by
  have hrel := simpCoboundary_simpCupCochain S p q a.1 β
  rw [a.2, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hrel
  change Submodule.Quotient.mk _ = (0 : SimpCohomology S (p + q + 1))
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨simpCupCochain S p q a.1 β, Subtype.ext hrel⟩

/-- Cup product of two simplicial cocycles as a simplicial cocycle. -/
def simpCupCocycle (S : SimpSet) (p q : ℕ)
    (φ : LinearMap.ker (simpCoboundary S p)) (ψ : LinearMap.ker (simpCoboundary S q)) :
    LinearMap.ker (simpCoboundary S (p + q)) :=
  ⟨simpCupCochain S p q φ.1 ψ.1, by
    change simpCoboundary S (p + q) (simpCupCochain S p q φ.1 ψ.1) = 0
    rw [simpCoboundary_simpCupCochain, φ.2, ψ.2, map_zero, LinearMap.zero_apply,
      map_zero, map_zero, add_zero]⟩

/-- `simpCupProduct` agrees with the Alexander–Whitney `simpCupCochain` on cocycles. -/
theorem simpCupProduct_toCohomologyClass (S : SimpSet) (p q : ℕ)
    (φ : LinearMap.ker (simpCoboundary S p)) (ψ : LinearMap.ker (simpCoboundary S q)) :
    simpCupProduct S p q (simpToCohomologyClass S p φ) (simpToCohomologyClass S q ψ) =
      simpToCohomologyClass S (p + q) (simpCupCocycle S p q φ ψ) := by
  obtain ⟨x, hx⟩ := (geomRealCohomIso S p).2 (simpToCohomologyClass S p φ)
  obtain ⟨y, hy⟩ := (geomRealCohomIso S q).2 (simpToCohomologyClass S q ψ)
  rw [← hx, ← hy, ← geomRealUnitCohom_cupProduct]
  have hx' : ∃ c₁ : LinearMap.ker (coboundary (GeomReal S) p), toCohomologyClass p c₁ = x := by
    cases p with
    | zero => exact ⟨x, rfl⟩
    | succ p' => exact Submodule.Quotient.mk_surjective _ x
  have hy' : ∃ c₂ : LinearMap.ker (coboundary (GeomReal S) q), toCohomologyClass q c₂ = y := by
    cases q with
    | zero => exact ⟨y, rfl⟩
    | succ q' => exact Submodule.Quotient.mk_surjective _ y
  rcases hx' with ⟨c₁, rfl⟩
  rcases hy' with ⟨c₂, rfl⟩
  have hcup : cupProduct p q (toCohomologyClass p c₁) (toCohomologyClass q c₂) =
      toCohomologyClass (p + q) ⟨cupCochain p q c₁.1 c₂.1, by
        change coboundary (GeomReal S) (p + q) (cupCochain p q c₁.1 c₂.1) = 0
        rw [coboundary_cupCochain, c₁.2, c₂.2, map_zero, LinearMap.zero_apply,
          map_zero, map_zero, add_zero]⟩ := by
    cases p <;> cases q <;> rfl
  rw [hcup]
  have hnat : ∀ (r : ℕ) (c : LinearMap.ker (coboundary (GeomReal S) r)),
      geomRealUnitCohom S r (toCohomologyClass r c) =
        simpToCohomologyClass S r ⟨simpCochainPullback (geomRealUnit S) r c.1, by
          change simpCoboundary S r (simpCochainPullback (geomRealUnit S) r c.1) = 0
          rw [simpCoboundary_pullback]
          exact congrArg (simpCochainPullback (geomRealUnit S) (r + 1)) c.2⟩ := by
    intro r c; cases r <;> rfl
  rw [hnat (p + q)]
  rw [hnat p] at hx
  rw [hnat q] at hy
  let a₁ : LinearMap.ker (simpCoboundary S p) :=
    ⟨simpCochainPullback (geomRealUnit S) p c₁.1, by
      change simpCoboundary S p _ = 0; rw [simpCoboundary_pullback]
      exact congrArg (simpCochainPullback (geomRealUnit S) (p + 1)) c₁.2⟩
  let b₁ : LinearMap.ker (simpCoboundary S q) :=
    ⟨simpCochainPullback (geomRealUnit S) q c₂.1, by
      change simpCoboundary S q _ = 0; rw [simpCoboundary_pullback]
      exact congrArg (simpCochainPullback (geomRealUnit S) (q + 1)) c₂.2⟩
  have hpull : simpCochainPullback (geomRealUnit S) (p + q) (cupCochain p q c₁.1 c₂.1) =
      simpCupCochain S p q a₁.1 b₁.1 := by
    ext s
    change c₁.1 ((geomRealUnit S).toFun (p + q) s |>.comp (frontFaceMap p q)) *
        c₂.1 ((geomRealUnit S).toFun (p + q) s |>.comp (backFaceMap p q)) =
      c₁.1 ((geomRealUnit S).toFun p (S.map (frontSimplexHom p q) s)) *
        c₂.1 ((geomRealUnit S).toFun q (S.map (backSimplexHom p q) s))
    rw [(geomRealUnit S).naturality (frontSimplexHom p q) s,
      (geomRealUnit S).naturality (backSimplexHom p q) s]
    rfl
  have hsub_eq : (⟨simpCochainPullback (geomRealUnit S) (p + q) (cupCochain p q c₁.1 c₂.1), by
        change simpCoboundary S (p + q) _ = 0
        rw [hpull, simpCoboundary_simpCupCochain, a₁.2, b₁.2, map_zero, LinearMap.zero_apply,
          map_zero, map_zero, add_zero]⟩ : LinearMap.ker (simpCoboundary S (p + q))) =
      simpCupCocycle S p q a₁ b₁ := Subtype.ext hpull
  rw [hsub_eq]
  have hstep1 : simpToCohomologyClass S (p + q) (simpCupCocycle S p q a₁ b₁) =
      simpToCohomologyClass S (p + q) (simpCupCocycle S p q φ b₁) := by
    cases p with
    | zero =>
      have ha' : a₁ = φ := hx
      subst ha'; rfl
    | succ p' =>
      obtain ⟨α, hα⟩ := (Submodule.Quotient.eq _).mp hx
      have hα' : simpCoboundary S p' α = a₁.1 - φ.1 := congrArg Subtype.val hα
      have hdiff_mem : simpCoboundary S ((p' + 1) + q)
          (simpCupCochain S (p' + 1) q (simpCoboundary S p' α) b₁.1) = 0 := by
        rw [hα', map_sub, LinearMap.sub_apply, map_sub]
        have h1 : simpCoboundary S ((p' + 1) + q) (simpCupCochain S (p' + 1) q a₁.1 b₁.1) = 0 :=
          (simpCupCocycle S (p' + 1) q a₁ b₁).2
        have h2 : simpCoboundary S ((p' + 1) + q) (simpCupCochain S (p' + 1) q φ.1 b₁.1) = 0 :=
          (simpCupCocycle S (p' + 1) q φ b₁).2
        rw [h1, h2, sub_self]
      have h0 := simpCupCocycle_left_coboundary S p' q α b₁ hdiff_mem
      have heq : (⟨simpCupCochain S (p' + 1) q (simpCoboundary S p' α) b₁.1, hdiff_mem⟩ :
          LinearMap.ker (simpCoboundary S ((p' + 1) + q))) =
          simpCupCocycle S (p' + 1) q a₁ b₁ - simpCupCocycle S (p' + 1) q φ b₁ := by
        apply Subtype.ext; change simpCupCochain S (p' + 1) q (simpCoboundary S p' α) b₁.1 =
          simpCupCochain S (p' + 1) q a₁.1 b₁.1 - simpCupCochain S (p' + 1) q φ.1 b₁.1
        rw [hα', map_sub, LinearMap.sub_apply]
      rw [heq, map_sub] at h0
      exact sub_eq_zero.mp h0
  have hstep2 : simpToCohomologyClass S (p + q) (simpCupCocycle S p q φ b₁) =
      simpToCohomologyClass S (p + q) (simpCupCocycle S p q φ ψ) := by
    cases q with
    | zero =>
      have hb' : b₁ = ψ := hy
      subst hb'; rfl
    | succ q' =>
      obtain ⟨β, hβ⟩ := (Submodule.Quotient.eq _).mp hy
      have hβ' : simpCoboundary S q' β = b₁.1 - ψ.1 := congrArg Subtype.val hβ
      have hdiff_mem : simpCoboundary S (p + (q' + 1))
          (simpCupCochain S p (q' + 1) φ.1 (simpCoboundary S q' β)) = 0 := by
        rw [hβ', map_sub, map_sub]
        have h1 : simpCoboundary S (p + (q' + 1)) (simpCupCochain S p (q' + 1) φ.1 b₁.1) = 0 :=
          (simpCupCocycle S p (q' + 1) φ b₁).2
        have h2 : simpCoboundary S (p + (q' + 1)) (simpCupCochain S p (q' + 1) φ.1 ψ.1) = 0 :=
          (simpCupCocycle S p (q' + 1) φ ψ).2
        rw [h1, h2, sub_self]
      have h0 := simpCupCocycle_right_coboundary S p q' φ β hdiff_mem
      have heq : (⟨simpCupCochain S p (q' + 1) φ.1 (simpCoboundary S q' β), hdiff_mem⟩ :
          LinearMap.ker (simpCoboundary S (p + (q' + 1)))) =
          simpCupCocycle S p (q' + 1) φ b₁ - simpCupCocycle S p (q' + 1) φ ψ := by
        apply Subtype.ext; change simpCupCochain S p (q' + 1) φ.1 (simpCoboundary S q' β) =
          simpCupCochain S p (q' + 1) φ.1 b₁.1 - simpCupCochain S p (q' + 1) φ.1 ψ.1
        rw [hβ', map_sub]
      rw [heq, map_sub] at h0
      exact sub_eq_zero.mp h0
  exact hstep1.trans hstep2

/-- Simplicial homotopy invariance of `simpCohomologyMap`. -/
theorem simpCohomologyMap_homotopic {S T : SimpSet}
    (H : SimpMap (simpProd S stdSimpSet1) T) (q : ℕ) :
    simpCohomologyMap (simpMapComp H (cylIncl0 S)) q =
      simpCohomologyMap (simpMapComp H (cylIncl1 S)) q := by
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := (geomRealCohomIso T q).2 y
  rw [← geomRealUnitCohom_natural, ← geomRealUnitCohom_natural]
  congr 1
  exact LinearMap.congr_fun (homotopy_invariance (geomRealHomotopyOfSimp H) q) x

def simpMapId (S : SimpSet) : SimpMap S S where
  toFun _ x := x
  naturality _ _ := rfl

theorem simpCohomologyMap_id (S : SimpSet) (q : ℕ) :
    simpCohomologyMap (simpMapId S) q = LinearMap.id := by
  apply LinearMap.ext; intro y
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q' => refine Submodule.Quotient.induction_on _ y fun c => rfl

theorem simpCohomologyMap_comp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) (q : ℕ) :
    simpCohomologyMap (simpMapComp g f) q =
      (simpCohomologyMap f q).comp (simpCohomologyMap g q) := by
  apply LinearMap.ext; intro y
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q' => refine Submodule.Quotient.induction_on _ y fun c => rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
