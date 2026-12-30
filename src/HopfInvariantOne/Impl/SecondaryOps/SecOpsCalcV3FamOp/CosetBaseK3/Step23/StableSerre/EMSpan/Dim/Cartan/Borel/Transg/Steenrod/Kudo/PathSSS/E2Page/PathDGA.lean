import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

/-- Simplicial Alexander–Whitney cup product on `SimpCochain S`. -/
def simpCupCochain (S : SimpSet) (p q : ℕ) :
    SimpCochain S p →ₗ[ZMod 2] SimpCochain S q →ₗ[ZMod 2] SimpCochain S (p + q) where
  toFun φ :=
    { toFun := fun ψ σ => φ (S.map (frontSimplexHom p q) σ) * ψ (S.map (backSimplexHom p q) σ)
      map_add' := fun ψ₁ ψ₂ => by ext σ; simp [mul_add]
      map_smul' := fun r ψ => by ext σ; simp; ring }
  map_add' φ₁ φ₂ := by ext ψ σ; simp [add_mul]
  map_smul' r φ := by ext ψ σ; simp; ring

lemma eqToHom_mk_val {m n : ℕ} (h : m = n) (y : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom y : ℕ) = y.1 := by
  subst h; rfl

lemma delta_val' {n : ℕ} (p : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ p).toOrderHom x : ℕ) = if x.1 < p.1 then x.1 else x.1 + 1 := by
  change (p.succAbove x : ℕ) = _
  by_cases h : x.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p x h, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc p x (Nat.le_of_not_lt h), if_neg h]; rfl

private lemma front_δ_le {p q : ℕ} (i : Fin (p + 2)) :
    frontSimplexHom p q ≫ SimplexCategory.δ ⟨i.1, by omega⟩ =
      SimplexCategory.δ i ≫ frontSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_mk_val (by omega : (p + 1) + q = p + (q + 1)), delta_val', delta_val']
  rfl

private lemma back_δ_le {p q : ℕ} (i : Fin (p + 1)) :
    backSimplexHom p q ≫ SimplexCategory.δ ⟨i.1, by omega⟩ =
      backSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  have hi : i.1 < p + 1 := i.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_mk_val (by omega : (p + 1) + q = p + (q + 1)), delta_val']
  change (if p + x.1 < i.1 then p + x.1 else p + x.1 + 1) = (p + 1) + x.1
  split_ifs <;> omega

private lemma front_δ_ge {p q : ℕ} (j : Fin (q + 1)) :
    frontSimplexHom p q ≫ SimplexCategory.δ ⟨p + 1 + j.1, by omega⟩ =
      frontSimplexHom p (q + 1) := by
  ext x
  have hx : x.1 < p + 1 := x.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [delta_val']
  change (if x.1 < p + 1 + j.1 then x.1 else x.1 + 1) = x.1
  split_ifs <;> omega

private lemma back_δ_ge {p q : ℕ} (j : Fin (q + 2)) :
    backSimplexHom p q ≫ SimplexCategory.δ ⟨p + j.1, by omega⟩ =
      SimplexCategory.δ j ≫ backSimplexHom p (q + 1) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [delta_val']
  change (if p + x.1 < p + j.1 then p + x.1 else p + x.1 + 1) =
    p + ((SimplexCategory.δ j).toOrderHom x : ℕ)
  rw [delta_val']
  split_ifs <;> omega

private lemma front_last {p q : ℕ} :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ frontSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) =
      frontSimplexHom p (q + 1) := by
  ext x
  have hx : x.1 < p + 1 := x.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_mk_val (by omega : (p + 1) + q = p + (q + 1)), delta_val']
  simp only [Fin.val_last]
  change (if x.1 < p + 1 then x.1 else x.1 + 1) = x.1
  rw [if_pos hx]

private lemma back_zero {p q : ℕ} :
    SimplexCategory.δ (0 : Fin (q + 2)) ≫ backSimplexHom p (q + 1) =
      backSimplexHom (p + 1) q ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : (p + 1) + q = p + (q + 1))) := by
  ext x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  erw [eqToHom_mk_val (by omega : (p + 1) + q = p + (q + 1))]
  change p + ((SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom x : ℕ) = (p + 1) + x.1
  rw [delta_val']
  simp only [Fin.val_zero]
  split_ifs <;> omega

lemma cast_simpCochain_apply {S : SimpSet} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : SimpCochain S m₁) (x : S.obj m₂) :
    (h ▸ c : SimpCochain S m₂) x = c (S.map (eqToHom (congrArg SimplexCategory.mk h)) x) := by
  subst h; simp [S.map_id]

/-- Leibniz rule for `simpCupCochain` over `ℤ₂`. -/
theorem simpCoboundary_simpCupCochain (S : SimpSet) (p q : ℕ)
    (φ : SimpCochain S p) (ψ : SimpCochain S q) :
    simpCoboundary S (p + q) (simpCupCochain S p q φ ψ) =
      ((by omega : (p + 1) + q = (p + q) + 1) ▸
        simpCupCochain S (p + 1) q (simpCoboundary S p φ) ψ) +
      ((by omega : p + (q + 1) = (p + q) + 1) ▸
        simpCupCochain S p (q + 1) φ (simpCoboundary S q ψ)) := by
  ext σ
  have h1 : (p + 1) + q = (p + q) + 1 := by omega
  simp only [Pi.add_apply, simpCoboundary, simpCupCochain, LinearMap.coe_mk, AddHom.coe_mk,
    cast_simpCochain_apply h1]
  let e := eqToHom (congrArg SimplexCategory.mk h1)
  let F : Fin (p + q + 2) → ZMod 2 := fun k =>
    φ (S.map (frontSimplexHom p q) (S.map (SimplexCategory.δ k) σ)) *
      ψ (S.map (backSimplexHom p q) (S.map (SimplexCategory.δ k) σ))
  have hlhs :
      (∑ k : Fin (p + q + 2), F k) =
      (∑ i : Fin (p + 1), F ⟨i.1, by omega⟩) +
      (∑ j : Fin (q + 1), F ⟨p + 1 + j.1, by omega⟩) := by
    have hsplit := Fin.sum_univ_add (a := p + 1) (b := q + 1)
      (fun k : Fin ((p + 1) + (q + 1)) => F ⟨k.1, by omega⟩)
    have hreindex : (∑ k : Fin (p + q + 2), F k) =
        ∑ k : Fin ((p + 1) + (q + 1)), F ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [hreindex, hsplit]; rfl
  have htermL : ∀ i : Fin (p + 1),
      F ⟨i.1, by omega⟩ =
        φ (S.map (SimplexCategory.δ i.castSucc) (S.map (frontSimplexHom (p + 1) q) (S.map e σ))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e σ)) := by
    intro i; dsimp only [F]
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp]
    congr 1
    · congr 2; rw [Category.assoc]; exact front_δ_le i.castSucc
    · congr 2; exact back_δ_le i
  have htermR : ∀ j : Fin (q + 1),
      F ⟨p + 1 + j.1, by omega⟩ =
        φ (S.map (frontSimplexHom p (q + 1)) σ) *
        ψ (S.map (SimplexCategory.δ j.succ) (S.map (backSimplexHom p (q + 1)) σ)) := by
    intro j; dsimp only [F]
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp]
    congr 1
    · congr 2; exact front_δ_ge j
    · congr 2
      have hidx : (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) = ⟨p + j.succ.1, by omega⟩ := by
        ext; simp [Fin.val_succ]; omega
      rw [hidx]; exact back_δ_ge j.succ
  have hmid :
      φ (S.map (SimplexCategory.δ (Fin.last (p + 1))) (S.map (frontSimplexHom (p + 1) q) (S.map e σ))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e σ)) =
      φ (S.map (frontSimplexHom p (q + 1)) σ) *
        ψ (S.map (SimplexCategory.δ (0 : Fin (q + 2))) (S.map (backSimplexHom p (q + 1)) σ)) := by
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp, ← S.map_comp, Category.assoc, front_last, back_zero]
  change (∑ k : Fin (p + q + 2), F k) =
    (∑ i : Fin (p + 2), φ (S.map (SimplexCategory.δ i) (S.map (frontSimplexHom (p + 1) q) (S.map e σ)))) *
      ψ (S.map (backSimplexHom (p + 1) q) (S.map e σ)) +
    φ (S.map (frontSimplexHom p (q + 1)) σ) *
      (∑ j : Fin (q + 2), ψ (S.map (SimplexCategory.δ j) (S.map (backSimplexHom p (q + 1)) σ)))
  rw [hlhs]
  have hL : (∑ i : Fin (p + 1), F ⟨i.1, by omega⟩) =
      ∑ i : Fin (p + 1),
        φ (S.map (SimplexCategory.δ i.castSucc) (S.map (frontSimplexHom (p + 1) q) (S.map e σ))) *
        ψ (S.map (backSimplexHom (p + 1) q) (S.map e σ)) :=
    Finset.sum_congr rfl fun i _ => htermL i
  have hR : (∑ j : Fin (q + 1), F ⟨p + 1 + j.1, by omega⟩) =
      ∑ j : Fin (q + 1),
        φ (S.map (frontSimplexHom p (q + 1)) σ) *
        ψ (S.map (SimplexCategory.δ j.succ) (S.map (backSimplexHom p (q + 1)) σ)) :=
    Finset.sum_congr rfl fun j _ => htermR j
  rw [hL, hR]
  have hsum1 := Fin.sum_univ_castSucc (fun i : Fin (p + 2) =>
    φ (S.map (SimplexCategory.δ i) (S.map (frontSimplexHom (p + 1) q) (S.map e σ))))
  have hsum2 := Fin.sum_univ_succ (fun j : Fin (q + 2) =>
    ψ (S.map (SimplexCategory.δ j) (S.map (backSimplexHom p (q + 1)) σ)))
  rw [hsum1, hsum2, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, ← hmid]
  set A := ∑ i : Fin (p + 1),
    φ (S.map (SimplexCategory.δ i.castSucc) (S.map (frontSimplexHom (p + 1) q) (S.map e σ))) *
    ψ (S.map (backSimplexHom (p + 1) q) (S.map e σ))
  set B := ∑ j : Fin (q + 1),
    φ (S.map (frontSimplexHom p (q + 1)) σ) *
    ψ (S.map (SimplexCategory.δ j.succ) (S.map (backSimplexHom p (q + 1)) σ))
  set M := φ (S.map (SimplexCategory.δ (Fin.last (p + 1)))
      (S.map (frontSimplexHom (p + 1) q) (S.map e σ))) *
    ψ (S.map (backSimplexHom (p + 1) q) (S.map e σ))
  have hMM : M + M = 0 := CharTwo.add_self_eq_zero M
  calc A + B = A + (0 + B) := by rw [zero_add]
    _ = A + ((M + M) + B) := by rw [hMM]
    _ = (A + M) + (M + B) := by ring

/-- Concrete skeletal-filtration `BoundedFilteredMod2DGA` on `emPathSimpSet n`. -/
def emPathDGA (n : ℕ) : BoundedFilteredMod2DGA where
  cochain m := SimpCochain (emPathSimpSet n) m
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d m := simpCoboundary (emPathSimpSet n) m
  d_sq m x := LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emPathSimpSet n) m) x
  one := fun _ => 1
  d_one := by
    ext x
    change ∑ _ : Fin 2, (1 : ZMod 2) = 0
    rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero 1
  mul m k := simpCupCochain (emPathSimpSet n) m k
  one_mul k x := by
    ext σ
    rw [cast_simpCochain_apply (Nat.zero_add k).symm]
    change (1 : ZMod 2) * x ((emPathSimpSet n).map (backSimplexHom 0 k) σ) = _
    rw [one_mul]; congr 1
    apply congrFun (congrArg (emPathSimpSet n).map _); ext i
    erw [eqToHom_mk_val (Nat.zero_add k).symm]; simp [backSimplexHom]
  mul_one m x := by
    ext σ
    change x ((emPathSimpSet n).map (frontSimplexHom m 0) σ) * (1 : ZMod 2) = x σ
    rw [mul_one]
    have hf : frontSimplexHom m 0 = 𝟙 (SimplexCategory.mk m) := by ext i; rfl
    rw [hf, (emPathSimpSet n).map_id]
  mul_assoc m k l x y z := by
    ext σ
    rw [cast_simpCochain_apply (Nat.add_assoc m k l).symm]
    change x ((emPathSimpSet n).map (frontSimplexHom m k)
        ((emPathSimpSet n).map (frontSimplexHom (m + k) l) σ)) *
      y ((emPathSimpSet n).map (backSimplexHom m k)
        ((emPathSimpSet n).map (frontSimplexHom (m + k) l) σ)) *
      z ((emPathSimpSet n).map (backSimplexHom (m + k) l) σ) =
      x ((emPathSimpSet n).map (frontSimplexHom m (k + l))
        ((emPathSimpSet n).map (eqToHom _) σ)) *
      (y ((emPathSimpSet n).map (frontSimplexHom k l)
        ((emPathSimpSet n).map (backSimplexHom m (k + l))
          ((emPathSimpSet n).map (eqToHom _) σ))) *
       z ((emPathSimpSet n).map (backSimplexHom k l)
        ((emPathSimpSet n).map (backSimplexHom m (k + l))
          ((emPathSimpSet n).map (eqToHom _) σ))))
    rw [mul_assoc, ← (emPathSimpSet n).map_comp, ← (emPathSimpSet n).map_comp,
        ← (emPathSimpSet n).map_comp, ← (emPathSimpSet n).map_comp,
        ← (emPathSimpSet n).map_comp, ← (emPathSimpSet n).map_comp,
        ← (emPathSimpSet n).map_comp]
    congr 1
    · congr 2; ext i
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
      erw [eqToHom_mk_val (Nat.add_assoc m k l).symm]; rfl
    · congr 1
      · congr 2; ext i
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
        erw [eqToHom_mk_val (Nat.add_assoc m k l).symm]; rfl
      · congr 2; ext i
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
        erw [eqToHom_mk_val (Nat.add_assoc m k l).symm]
        change (m + k) + i.1 = m + (k + i.1); omega
  d_mul m k x y := simpCoboundary_simpCupCochain (emPathSimpSet n) m k x y
  filt p m := skelFilt (emPathProj n) p m
  filt_zero _ := rfl
  filt_antitone p m := by
    cases p with
    | zero => intro _ _; trivial
    | succ p =>
      intro φ hφ σ ⟨k, α, τ', hk, hmap⟩
      exact hφ σ ⟨k, α, τ', Nat.le_succ_of_le hk, hmap⟩
  filt_bounded p m hlt := by
    cases p with
    | zero => omega
    | succ p =>
      rw [Submodule.eq_bot_iff]
      intro φ hφ; ext σ
      exact hφ σ ⟨m, 𝟙 _, (emPathProj n).toFun m σ, by omega, (emSimpSet (n + 1)).map_id _⟩
  d_filt p m x hx := by
    cases p with
    | zero => trivial
    | succ p =>
      intro σ ⟨k, α, τ', hk, hmap⟩
      change ∑ i : Fin (m + 2), x ((emPathSimpSet n).map (SimplexCategory.δ i) σ) = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      apply hx
      refine ⟨k, SimplexCategory.δ i ≫ α, τ', hk, ?_⟩
      rw [(emSimpSet (n + 1)).map_comp, hmap, (emPathProj n).naturality]
  mul_filt p₁ p₂ m₁ m₂ x y hx hy := by
    cases hsum : p₁ + p₂ with
    | zero => trivial
    | succ f =>
      intro σ ⟨k, α, τ', hk, hmap⟩
      change x ((emPathSimpSet n).map (frontSimplexHom m₁ m₂) σ) *
        y ((emPathSimpSet n).map (backSimplexHom m₁ m₂) σ) = 0
      let mid : Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1) :=
        ⟨m₁, Nat.lt_succ_of_le (Nat.le_add_right m₁ m₂)⟩
      let r : ℕ := (α.toOrderHom mid).1
      have hrk : r ≤ k := Nat.le_of_lt_succ (α.toOrderHom mid).2
      by_cases h1 : r < p₁
      · have hp1 : ∃ p₁', p₁ = p₁' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rcases hp1 with ⟨p₁', rfl⟩
        have hzero : x ((emPathSimpSet n).map (frontSimplexHom m₁ m₂) σ) = 0 := by
          apply hx
          let β : SimplexCategory.mk m₁ ⟶ SimplexCategory.mk r :=
            SimplexCategory.Hom.mk ⟨fun i => ⟨(α.toOrderHom ((frontSimplexHom m₁ m₂).toOrderHom i)).1, by
              have hle := α.toOrderHom.monotone (show (frontSimplexHom m₁ m₂).toOrderHom i ≤ mid from
                Fin.le_def.mpr (Nat.le_of_lt_succ i.2))
              exact Nat.lt_succ_of_le hle⟩,
              fun _ _ h => α.toOrderHom.monotone ((frontSimplexHom m₁ m₂).toOrderHom.monotone h)⟩
          let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk k :=
            SimplexCategory.Hom.mk ⟨fun i => ⟨i.1, by have hi : i.1 < r + 1 := i.2; change i.1 < k + 1; omega⟩,
              fun _ _ h => h⟩
          refine ⟨r, β, (emSimpSet (n + 1)).map ι τ', by omega, ?_⟩
          rw [← (emSimpSet (n + 1)).map_comp, (emPathProj n).naturality, ← hmap,
              ← (emSimpSet (n + 1)).map_comp]
          congr 1
        rw [hzero, zero_mul]
      · have h2 : k - r < p₂ := by omega
        have hp2 : ∃ p₂', p₂ = p₂' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rcases hp2 with ⟨p₂', rfl⟩
        have hzero : y ((emPathSimpSet n).map (backSimplexHom m₁ m₂) σ) = 0 := by
          apply hy
          let β : SimplexCategory.mk m₂ ⟶ SimplexCategory.mk (k - r) :=
            SimplexCategory.Hom.mk ⟨fun j => ⟨(α.toOrderHom ((backSimplexHom m₁ m₂).toOrderHom j)).1 - r, by
              have hle : (α.toOrderHom ((backSimplexHom m₁ m₂).toOrderHom j)).1 < k + 1 :=
                (α.toOrderHom ((backSimplexHom m₁ m₂).toOrderHom j)).2
              change _ < (k - r) + 1; omega⟩,
              fun _ _ h => Nat.sub_le_sub_right
                (α.toOrderHom.monotone ((backSimplexHom m₁ m₂).toOrderHom.monotone h)) r⟩
          let ι : SimplexCategory.mk (k - r) ⟶ SimplexCategory.mk k :=
            SimplexCategory.Hom.mk ⟨fun i => ⟨r + i.1, by
              have hi : i.1 < (k - r) + 1 := i.2
              change r + i.1 < k + 1; omega⟩, fun _ _ h => Nat.add_le_add_left h r⟩
          refine ⟨k - r, β, (emSimpSet (n + 1)).map ι τ', by omega, ?_⟩
          rw [← (emSimpSet (n + 1)).map_comp, (emPathProj n).naturality, ← hmap,
              ← (emSimpSet (n + 1)).map_comp]
          congr 1; ext j
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
            β, ι]
          have hge : r ≤ (α.toOrderHom ((backSimplexHom m₁ m₂).toOrderHom j)).1 :=
            α.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_add_right m₁ j.1))
          exact Nat.add_sub_of_le hge
        rw [hzero, mul_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
