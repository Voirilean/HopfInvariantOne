import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Simplicial Alexander–Whitney Cup Product Helpers

Proves injectivity of `SimplexCategory.toTop.map`, degeneracy preservation for
`frontSimplexHom`/`backSimplexHom`, and the Leibniz rule `simpCoboundary_simpCup`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.SimpCup

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

noncomputable section

private lemma toTop_comp {a b c : ℕ}
    (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) :
    (SimplexCategory.toTop.map g).comp (SimplexCategory.toTop.map f) =
      SimplexCategory.toTop.map (f ≫ g) := by
  rw [SimplexCategory.toTop.map_comp]; rfl

private lemma toTop_id_comp {a b : ℕ} (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk b))).comp (SimplexCategory.toTop.map f) =
      SimplexCategory.toTop.map f := by
  rw [toTop_comp, Category.comp_id]

private lemma toTop_map_injective {k m : ℕ}
    (α₁ α₂ : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
    (heq : SimplexCategory.toTop.map α₁ = SimplexCategory.toTop.map α₂) : α₁ = α₂ := by
  ext j
  let v : (CategoryTheory.forget SimplexCategory).obj (SimplexCategory.mk k) → NNReal :=
    fun i => if i = j then 1 else 0
  have hmem : v ∈ (SimplexCategory.mk k).toTopObj := by
    simp [SimplexCategory.toTopObj, v, Finset.sum_ite_eq']
  have hpt := ContinuousMap.congr_fun heq ⟨v, hmem⟩
  have hcoord := congrFun (congrArg Subtype.val hpt) (α₁.toOrderHom j)
  by_contra hne
  have hL : ((SimplexCategory.toTop.map α₁) ⟨v, hmem⟩).1 (α₁.toOrderHom j) = 1 := by
    change (∑ i ∈ Finset.univ.filter _, v i) = 1
    simp [v, Finset.sum_ite_eq']; rfl
  have hR : ((SimplexCategory.toTop.map α₂) ⟨v, hmem⟩).1 (α₁.toOrderHom j) = 0 := by
    change (∑ i ∈ Finset.univ.filter _, v i) = 0
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have hij : i ≠ j := by
      intro h; subst h; exact hne (congrArg Fin.val hi.2.symm)
    simp [v, hij]
  rw [hL, hR] at hcoord; norm_num at hcoord

lemma not_inj_front_or_back {a b m : ℕ}
    (α : SimplexCategory.mk (a + b) ⟶ SimplexCategory.mk m)
    (hα : ¬ Function.Injective α.toOrderHom) :
    ¬ Function.Injective (frontSimplexHom a b ≫ α).toOrderHom ∨
    ¬ Function.Injective (backSimplexHom a b ≫ α).toOrderHom := by
  have hex : ∃ i : Fin (a + b), α.toOrderHom i.castSucc = α.toOrderHom i.succ := by
    by_contra hall; push_neg at hall; apply hα
    intro x y hxy; by_contra hne
    have hlt : ∀ u v : Fin (a + b + 1), u < v → α.toOrderHom u < α.toOrderHom v := by
      intro u v huv
      have hstep : ∀ k : ℕ, (hk : u.1 + k < a + b + 1) → k ≥ 1 →
          α.toOrderHom u < α.toOrderHom ⟨u.1 + k, hk⟩ := by
        intro k; induction k with
        | zero => intro _ h1; omega
        | succ k ih =>
          intro hk _
          by_cases hk0 : k = 0
          · subst hk0
            exact lt_of_le_of_ne (α.toOrderHom.monotone (by show u.1 ≤ u.1 + 1; omega))
              (hall ⟨u.1, by omega⟩)
          · exact lt_of_lt_of_le (ih (by omega) (by omega))
              (α.toOrderHom.monotone (by show u.1 + k ≤ u.1 + (k + 1); omega))
      have h := hstep (v.1 - u.1) (by omega) (by omega)
      have heq : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin (a + b + 1)) = v := by ext; simp; omega
      rwa [heq] at h
    rcases lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt (hlt x y h) hxy
    · exact ne_of_gt (hlt y x h) hxy
  rcases hex with ⟨i, hi⟩
  by_cases hia : i.1 < a
  · left; intro hinj
    have hval := congrArg Fin.val
      (hinj (a₁ := (⟨i.1, by change i.1 < a + 1; omega⟩ : Fin ((SimplexCategory.mk a).len + 1)))
        (a₂ := (⟨i.1 + 1, by change i.1 + 1 < a + 1; omega⟩ : Fin ((SimplexCategory.mk a).len + 1))) hi)
    dsimp only at hval; omega
  · right; intro hinj
    have hval := congrArg Fin.val
      (hinj (a₁ := (⟨i.1 - a, by change i.1 - a < b + 1; omega⟩ : Fin ((SimplexCategory.mk b).len + 1)))
        (a₂ := (⟨i.1 - a + 1, by change i.1 - a + 1 < b + 1; omega⟩ : Fin ((SimplexCategory.mk b).len + 1)))
        (by
          change α.toOrderHom ⟨a + (i.1 - a), _⟩ = α.toOrderHom ⟨a + (i.1 - a + 1), _⟩
          have h1 : (⟨a + (i.1 - a), by omega⟩ : Fin (a + b + 1)) = i.castSucc := by ext; simp; omega
          have h2 : (⟨a + (i.1 - a + 1), by omega⟩ : Fin (a + b + 1)) = i.succ := by ext; simp; omega
          rw [h1, h2]; exact hi))
    dsimp only at hval; omega

/-- Simplicial Alexander–Whitney cup product on `SimpCochain S`. -/
def simpCup {S : SimpSet} {p q : ℕ}
    (f : SimpCochain S p) (g : SimpCochain S q) : SimpCochain S (p + q) :=
  fun s => f (S.map (frontSimplexHom p q) s) * g (S.map (backSimplexHom p q) s)

lemma simpCoboundary_simpCup {S : SimpSet} {p q : ℕ}
    (f : SimpCochain S p) (g : SimpCochain S q) (s : S.obj (p + q + 1)) :
    simpCoboundary S (p + q) (simpCup f g) s =
      simpCup (simpCoboundary S p f) g
        (S.map (eqToHom (congrArg SimplexCategory.mk (by omega))) s) +
      simpCup f (simpCoboundary S q g) s := by
  let φ : SingCochain (StdSimplex (p + q + 1)) p := fun σ =>
    if h : ∃ α : SimplexCategory.mk p ⟶ SimplexCategory.mk (p + q + 1),
        σ = SimplexCategory.toTop.map α then f (S.map h.choose s) else 0
  let ψ : SingCochain (StdSimplex (p + q + 1)) q := fun σ =>
    if h : ∃ β : SimplexCategory.mk q ⟶ SimplexCategory.mk (p + q + 1),
        σ = SimplexCategory.toTop.map β then g (S.map h.choose s) else 0
  have hφ : ∀ α, φ (SimplexCategory.toTop.map α) = f (S.map α s) := fun α => by
    have hex : ∃ α', SimplexCategory.toTop.map α = SimplexCategory.toTop.map α' := ⟨α, rfl⟩
    dsimp only [φ]; rw [dif_pos hex, toTop_map_injective hex.choose α hex.choose_spec.symm]
  have hψ : ∀ β, ψ (SimplexCategory.toTop.map β) = g (S.map β s) := fun β => by
    have hex : ∃ β', SimplexCategory.toTop.map β = SimplexCategory.toTop.map β' := ⟨β, rfl⟩
    dsimp only [ψ]; rw [dif_pos hex, toTop_map_injective hex.choose β hex.choose_spec.symm]
  have hcob := congrFun (coboundary_cupCochain (X := StdSimplex (p + q + 1)) p q φ ψ)
    (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q + 1))))
  have hL : coboundary (StdSimplex (p + q + 1)) (p + q) (cupCochain p q φ ψ)
      (SimplexCategory.toTop.map (𝟙 _)) = simpCoboundary S (p + q) (simpCup f g) s := by
    change ∑ i : Fin (p + q + 2),
      φ (((SimplexCategory.toTop.map (𝟙 _)).comp (faceMap i)).comp (frontFaceMap p q)) *
      ψ (((SimplexCategory.toTop.map (𝟙 _)).comp (faceMap i)).comp (backFaceMap p q)) = _
    apply Finset.sum_congr rfl; intro i _
    have h1 : ((SimplexCategory.toTop.map (𝟙 _)).comp (faceMap i)).comp (frontFaceMap p q) =
        SimplexCategory.toTop.map (frontSimplexHom p q ≫ SimplexCategory.δ i) := by
      change ((SimplexCategory.toTop.map (𝟙 _)).comp (SimplexCategory.toTop.map (SimplexCategory.δ i))).comp
        (SimplexCategory.toTop.map (frontSimplexHom p q)) = _
      rw [toTop_id_comp, toTop_comp]
    have h2 : ((SimplexCategory.toTop.map (𝟙 _)).comp (faceMap i)).comp (backFaceMap p q) =
        SimplexCategory.toTop.map (backSimplexHom p q ≫ SimplexCategory.δ i) := by
      change ((SimplexCategory.toTop.map (𝟙 _)).comp (SimplexCategory.toTop.map (SimplexCategory.δ i))).comp
        (SimplexCategory.toTop.map (backSimplexHom p q)) = _
      rw [toTop_id_comp, toTop_comp]
    rw [h1, h2, hφ, hψ]; simp [simpCup, S.map_comp]
  have heq_pq : (p + 1) + q = p + (q + 1) := by omega
  have hR1 : cochainCast heq_pq
      (cupCochain (p + 1) q (coboundary (StdSimplex (p + q + 1)) p φ) ψ)
      (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + (q + 1))))) =
      simpCup (simpCoboundary S p f) g
        (S.map (eqToHom (congrArg SimplexCategory.mk heq_pq)) s) := by
    simp only [cochainCast_apply, cupCochain, coboundary, LinearMap.coe_mk, AddHom.coe_mk,
      simpCup, simpCoboundary]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      have h1 : ((((SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + (q + 1))))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_pq)))).comp
          (frontFaceMap (p + 1) q)).comp (faceMap i)) =
          SimplexCategory.toTop.map (SimplexCategory.δ i ≫ frontSimplexHom (p + 1) q ≫
            eqToHom (congrArg SimplexCategory.mk heq_pq)) := by
        change ((((SimplexCategory.toTop.map (𝟙 _)).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_pq)))).comp
          (SimplexCategory.toTop.map (frontSimplexHom (p + 1) q))).comp
          (SimplexCategory.toTop.map (SimplexCategory.δ i))) = _
        rw [toTop_id_comp, toTop_comp, toTop_comp]
      rw [h1, hφ, S.map_comp, S.map_comp]
    · have h2 : (((SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + (q + 1))))).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_pq)))).comp
          (backFaceMap (p + 1) q)) =
          SimplexCategory.toTop.map (backSimplexHom (p + 1) q ≫
            eqToHom (congrArg SimplexCategory.mk heq_pq)) := by
        change (((SimplexCategory.toTop.map (𝟙 _)).comp
          (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk heq_pq)))).comp
          (SimplexCategory.toTop.map (backSimplexHom (p + 1) q))) = _
        rw [toTop_id_comp, toTop_comp]
      rw [h2, hψ, S.map_comp]
  have hR2 : cupCochain p (q + 1) φ (coboundary (StdSimplex (p + q + 1)) q ψ)
      (SimplexCategory.toTop.map (𝟙 _)) = simpCup f (simpCoboundary S q g) s := by
    simp only [cupCochain, coboundary, LinearMap.coe_mk, AddHom.coe_mk, simpCup, simpCoboundary]
    congr 1
    · have h1 : (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + (q + 1))))).comp
          (frontFaceMap p (q + 1)) =
          SimplexCategory.toTop.map (frontSimplexHom p (q + 1)) := by
        change (SimplexCategory.toTop.map (𝟙 _)).comp
          (SimplexCategory.toTop.map (frontSimplexHom p (q + 1))) = _
        exact toTop_id_comp _
      rw [h1, hφ]
    · apply Finset.sum_congr rfl; intro j _
      have h2 : (((SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + (q + 1))))).comp
          (backFaceMap p (q + 1))).comp (faceMap j)) =
          SimplexCategory.toTop.map (SimplexCategory.δ j ≫ backSimplexHom p (q + 1)) := by
        change (((SimplexCategory.toTop.map (𝟙 _)).comp
          (SimplexCategory.toTop.map (backSimplexHom p (q + 1)))).comp
          (SimplexCategory.toTop.map (SimplexCategory.δ j))) = _
        rw [toTop_id_comp, toTop_comp]
      rw [h2, hψ, S.map_comp]
  rw [← hL, hcob]; exact congrArg₂ (· + ·) hR1 hR2

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.SimpCup
