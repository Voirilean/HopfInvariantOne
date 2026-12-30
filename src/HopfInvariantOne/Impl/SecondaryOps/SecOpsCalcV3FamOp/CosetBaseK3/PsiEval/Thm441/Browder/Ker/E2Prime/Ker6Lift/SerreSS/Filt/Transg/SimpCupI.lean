import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Impl.SteenrodSquares.CupI.Main
import HopfInvariantOne.Impl.SteenrodSquares.Coboundary.Main

/-!
# Simplicial Steenrod Cup-`i` Products

Defines the simplicial Steenrod cup-`i` product `simpCupI` on an arbitrary `SimpSet`,
deduces its coboundary formula and `i = 0` agreement with `simpCup` from the singular
`CupIBasicBundle`/`CupICoboundaryBundle` by extending cochains on a single simplex `Δ^N`,
and proves coboundary invariance of `α ⌣₁ α`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.SimpCupI

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SteenrodSquares.CupI
open HopfInvariantOne.Impl.SteenrodSquares.Coboundary

noncomputable section

/-- Simplicial face morphism `[p] ⟶ [n]` corresponding to a vertex subset `A ⊆ Fin (n + 1)`. -/
def simpFaceOfSubset {p n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.card = p + 1) :
    SimplexCategory.mk p ⟶ SimplexCategory.mk n :=
  SimplexCategory.mkHom (Finset.orderEmbOfFin A hA).toOrderHom

/-- Simplicial cochain cast along an equality of degrees. -/
def simpCast {S : SimpSet} {a b : ℕ} (h : a = b) (c : SimpCochain S a) : SimpCochain S b :=
  h ▸ c

lemma simpCast_apply {S : SimpSet} {a b : ℕ} (h : a = b) (c : SimpCochain S a) (σ : S.obj b) :
    simpCast h c σ = c (S.map (eqToHom (congrArg SimplexCategory.mk h)) σ) := by
  subst h
  change c σ = c (S.map (𝟙 _) σ)
  rw [S.map_id]

lemma simpCast_add {S : SimpSet} {a b : ℕ} (h : a = b) (c₁ c₂ : SimpCochain S a) :
    simpCast h (c₁ + c₂) = simpCast h c₁ + simpCast h c₂ := by
  subst h; rfl

lemma simpCast_zero {S : SimpSet} {a b : ℕ} (h : a = b) :
    simpCast (S := S) h 0 = 0 := by
  subst h; rfl

lemma simpCast_comp {S : SimpSet} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : SimpCochain S a) :
    simpCast h₂ (simpCast h₁ x) = simpCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma simpCoboundary_simpCast {S : SimpSet} {a b : ℕ} (h : a = b) (c : SimpCochain S a) :
    simpCoboundary S b (simpCast h c) =
      simpCast (congrArg (· + 1) h) (simpCoboundary S a c) := by
  subst h; rfl

lemma cochainCast_apply_toTop {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (c : SingCochain X a) (σ : SingSimplex X b) :
    cochainCast h c σ =
      c (σ.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)))) := by
  subst h
  change c σ = c (σ.comp (SimplexCategory.toTop.map (𝟙 _)))
  rw [SimplexCategory.toTop.map_id]
  rfl

/-- Raw cochain formula for simplicial Steenrod cup-`i`. -/
def simpCupICochain (S : SimpSet) (i p q : ℕ)
    (u : SimpCochain S p) (v : SimpCochain S q) (σ : S.obj (p + q - i)) : ZMod 2 :=
  ∑ s : Fin (i + 1) → Fin (p + q - i + 1),
    if StrictMono s then
      if hA : (cupIFirstSet i (p + q - i) s).card = p + 1 then
        if hB : (cupISecondSet i (p + q - i) s).card = q + 1 then
          u (S.map (simpFaceOfSubset (cupIFirstSet i (p + q - i) s) hA) σ) *
            v (S.map (simpFaceOfSubset (cupISecondSet i (p + q - i) s) hB) σ)
        else 0
      else 0
    else 0

/-- Simplicial Steenrod cup-`i` product as a bilinear map over `ZMod 2`. -/
def simpCupI (S : SimpSet) (i p q : ℕ) :
    SimpCochain S p →ₗ[ZMod 2] SimpCochain S q →ₗ[ZMod 2] SimpCochain S (p + q - i) :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v σ => simpCupICochain S i p q u v σ)
    (fun u₁ u₂ v => by
      ext σ; simp only [Pi.add_apply]
      unfold simpCupICochain; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp [add_mul])
    (fun r u v => by
      ext σ; simp only [Pi.smul_apply, smul_eq_mul]
      unfold simpCupICochain; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp [mul_assoc])
    (fun u v₁ v₂ => by
      ext σ; simp only [Pi.add_apply]
      unfold simpCupICochain; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp [mul_add])
    (fun r u v => by
      ext σ; simp only [Pi.smul_apply, smul_eq_mul]
      unfold simpCupICochain; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      all_goals simp)

/-- Naturality of `simpCupI` along any simplicial map `f : SimpMap S T`. -/
lemma simpCupI_pullback {S T : SimpSet} (f : SimpMap S T) (i p q : ℕ)
    (u : SimpCochain T p) (v : SimpCochain T q) :
    simpCochainPullback f (p + q - i) (simpCupI T i p q u v) =
      simpCupI S i p q (simpCochainPullback f p u) (simpCochainPullback f q v) := by
  ext σ
  change simpCupICochain T i p q u v (f.toFun (p + q - i) σ) =
    simpCupICochain S i p q (simpCochainPullback f p u) (simpCochainPullback f q v) σ
  unfold simpCupICochain
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · simp only [simpCochainPullback, LinearMap.coe_mk, AddHom.coe_mk, f.naturality]
  all_goals rfl

/-- Compatibility of `simpCupI` with singular `cupI` via `geomRealUnit S`. -/
lemma simpCupI_geomRealUnit (S : SimpSet) (i p q : ℕ)
    (α : SingCochain (GeomReal S) p) (β : SingCochain (GeomReal S) q) :
    simpCochainPullback (geomRealUnit S) (p + q - i) (cupI i p q α β) =
      simpCupI S i p q
        (simpCochainPullback (geomRealUnit S) p α)
        (simpCochainPullback (geomRealUnit S) q β) := by
  ext σ
  change cupICochain i p q α β ((geomRealUnit S).toFun (p + q - i) σ) =
    simpCupICochain S i p q
      (simpCochainPullback (geomRealUnit S) p α)
      (simpCochainPullback (geomRealUnit S) q β) σ
  unfold cupICochain simpCupICochain
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs hA hB
  · have hnatA := (geomRealUnit S).naturality (simpFaceOfSubset (cupIFirstSet i (p + q - i) s) hA) σ
    have hnatB := (geomRealUnit S).naturality (simpFaceOfSubset (cupISecondSet i (p + q - i) s) hB) σ
    change α (((geomRealUnit S).toFun (p + q - i) σ).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset (cupIFirstSet i (p + q - i) s) hA))) *
      β (((geomRealUnit S).toFun (p + q - i) σ).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset (cupISecondSet i (p + q - i) s) hB))) =
      α ((geomRealUnit S).toFun p (S.map (simpFaceOfSubset (cupIFirstSet i (p + q - i) s) hA) σ)) *
      β ((geomRealUnit S).toFun q (S.map (simpFaceOfSubset (cupISecondSet i (p + q - i) s) hB) σ))
    rw [hnatA, hnatB]; rfl
  all_goals rfl

private lemma toTop_comp {a b c : ℕ}
    (f : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (g : SimplexCategory.mk b ⟶ SimplexCategory.mk c) :
    (SimplexCategory.toTop.map g).comp (SimplexCategory.toTop.map f) =
      SimplexCategory.toTop.map (f ≫ g) := by
  rw [SimplexCategory.toTop.map_comp]; rfl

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

/-- Extend a simplicial `m`-cochain on `S` to a singular `m`-cochain on `Δ^N` via `σ : S.obj N`. -/
private def extendCochain {S : SimpSet} {N m : ℕ} (σ : S.obj N) (c : SimpCochain S m) :
    SingCochain (StdSimplex N) m :=
  fun τ =>
    if h : ∃ f : SimplexCategory.mk m ⟶ SimplexCategory.mk N, τ = SimplexCategory.toTop.map f
    then c (S.map h.choose σ)
    else 0

private lemma extendCochain_map {S : SimpSet} {N m : ℕ} (σ : S.obj N) (c : SimpCochain S m)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk N) :
    extendCochain σ c (SimplexCategory.toTop.map f) = c (S.map f σ) := by
  unfold extendCochain
  have hex : ∃ g : SimplexCategory.mk m ⟶ SimplexCategory.mk N,
      SimplexCategory.toTop.map f = SimplexCategory.toTop.map g := ⟨f, rfl⟩
  rw [dif_pos hex]
  have hEq : hex.choose = f := toTop_map_injective hex.choose f hex.choose_spec.symm
  rw [hEq]

private lemma coboundary_extendCochain {S : SimpSet} {N m : ℕ} (σ : S.obj N) (c : SimpCochain S m)
    (g : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk N) :
    coboundary (StdSimplex N) m (extendCochain σ c) (SimplexCategory.toTop.map g) =
      simpCoboundary S m c (S.map g σ) := by
  change ∑ i : Fin (m + 2),
    extendCochain σ c ((SimplexCategory.toTop.map g).comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) =
    ∑ i : Fin (m + 2), c (S.map (SimplexCategory.δ i) (S.map g σ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toTop_comp, extendCochain_map, S.map_comp]

private lemma cupI_extendCochain {S : SimpSet} {N i p q : ℕ} (σ : S.obj N)
    (u : SimpCochain S p) (v : SimpCochain S q)
    (g : SimplexCategory.mk (p + q - i) ⟶ SimplexCategory.mk N) :
    cupI i p q (extendCochain σ u) (extendCochain σ v) (SimplexCategory.toTop.map g) =
      simpCupI S i p q u v (S.map g σ) := by
  change cupICochain i p q (extendCochain σ u) (extendCochain σ v) (SimplexCategory.toTop.map g) =
    simpCupICochain S i p q u v (S.map g σ)
  unfold cupICochain simpCupICochain
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs hA hB
  · change extendCochain σ u ((SimplexCategory.toTop.map g).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset (cupIFirstSet i (p + q - i) s) hA))) *
      extendCochain σ v ((SimplexCategory.toTop.map g).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset (cupISecondSet i (p + q - i) s) hB))) = _
    rw [toTop_comp, toTop_comp, extendCochain_map, extendCochain_map, S.map_comp, S.map_comp]
  all_goals rfl

private lemma extendCochain_coboundary_cupI {S : SimpSet} {N i p q : ℕ} (σ : S.obj N)
    (u : SimpCochain S p) (v : SimpCochain S q)
    (g : SimplexCategory.mk ((p + 1) + q - i) ⟶ SimplexCategory.mk N) :
    cupI i (p + 1) q (coboundary (StdSimplex N) p (extendCochain σ u)) (extendCochain σ v)
        (SimplexCategory.toTop.map g) =
      simpCupI S i (p + 1) q (simpCoboundary S p u) v (S.map g σ) := by
  change cupICochain i (p + 1) q _ _ _ = simpCupICochain S i (p + 1) q _ _ _
  unfold cupICochain simpCupICochain
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs hA hB
  · change coboundary (StdSimplex N) p (extendCochain σ u) ((SimplexCategory.toTop.map g).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset _ hA))) *
      extendCochain σ v ((SimplexCategory.toTop.map g).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset _ hB))) = _
    rw [toTop_comp, toTop_comp, coboundary_extendCochain, extendCochain_map, S.map_comp, S.map_comp]
  all_goals rfl

private lemma extendCochain_cupI_coboundary {S : SimpSet} {N i p q : ℕ} (σ : S.obj N)
    (u : SimpCochain S p) (v : SimpCochain S q)
    (g : SimplexCategory.mk (p + (q + 1) - i) ⟶ SimplexCategory.mk N) :
    cupI i p (q + 1) (extendCochain σ u) (coboundary (StdSimplex N) q (extendCochain σ v))
        (SimplexCategory.toTop.map g) =
      simpCupI S i p (q + 1) u (simpCoboundary S q v) (S.map g σ) := by
  change cupICochain i p (q + 1) _ _ _ = simpCupICochain S i p (q + 1) _ _ _
  unfold cupICochain simpCupICochain
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs hA hB
  · change extendCochain σ u ((SimplexCategory.toTop.map g).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset _ hA))) *
      coboundary (StdSimplex N) q (extendCochain σ v) ((SimplexCategory.toTop.map g).comp
        (SimplexCategory.toTop.map (simpFaceOfSubset _ hB))) = _
    rw [toTop_comp, toTop_comp, extendCochain_map, coboundary_extendCochain, S.map_comp, S.map_comp]
  all_goals rfl

/-- Agreement of `simpCupI S 0` with the Alexander–Whitney cup product `simpCup S`. -/
lemma simpCupI_zero (S : SimpSet) (p q : ℕ) (u : SimpCochain S p) (v : SimpCochain S q) :
    simpCupI S 0 p q u v = simpCup S p q u v := by
  have hf : HopfInvariantOne.Specs.SingularCohomology.frontSimplexHom p q =
      HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.frontSimplexHom p q := by
    apply SimplexCategory.Hom.ext; ext j; rfl
  have hb : HopfInvariantOne.Specs.SingularCohomology.backSimplexHom p q =
      HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.backSimplexHom p q := by
    apply SimplexCategory.Hom.ext; ext j; rfl
  ext σ
  have h1 := cupI_extendCochain (i := 0) σ u v (𝟙 (SimplexCategory.mk (p + q)))
  rw [show S.map (𝟙 (SimplexCategory.mk (p + q))) σ = σ from S.map_id σ] at h1
  rw [← h1, cupIBasicBundle.aw p q (extendCochain σ u) (extendCochain σ v)]
  change extendCochain σ u ((SimplexCategory.toTop.map (𝟙 _)).comp
      (SimplexCategory.toTop.map (HopfInvariantOne.Specs.SingularCohomology.frontSimplexHom p q))) *
    extendCochain σ v ((SimplexCategory.toTop.map (𝟙 _)).comp
      (SimplexCategory.toTop.map (HopfInvariantOne.Specs.SingularCohomology.backSimplexHom p q))) =
    u (S.map (HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.frontSimplexHom p q) σ) *
    v (S.map (HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit.backSimplexHom p q) σ)
  rw [hf, hb, toTop_comp, toTop_comp, Category.comp_id, Category.comp_id, extendCochain_map, extendCochain_map]

/-- Steenrod coboundary formula for `simpCupI S (i + 1)`. -/
lemma simpCupI_coboundary_succ (S : SimpSet) (i p q : ℕ) (hi : i + 1 ≤ p + q)
    (u : SimpCochain S p) (v : SimpCochain S q) :
    simpCast (by omega : p + q - (i + 1) + 1 = p + q - i)
      (simpCoboundary S (p + q - (i + 1)) (simpCupI S (i + 1) p q u v)) =
      simpCast (by omega : (p + 1) + q - (i + 1) = p + q - i)
        (simpCupI S (i + 1) (p + 1) q (simpCoboundary S p u) v) +
      simpCast (by omega : p + (q + 1) - (i + 1) = p + q - i)
        (simpCupI S (i + 1) p (q + 1) u (simpCoboundary S q v)) +
      simpCupI S i p q u v +
      simpCast (by omega : q + p - i = p + q - i)
        (simpCupI S i q p v u) := by
  ext σ
  have hcob := congrFun (cupICoboundaryBundle.coboundary_succ i p q hi
    (extendCochain σ u) (extendCochain σ v)) (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q - i))))
  have hL : cochainCast (by omega : p + q - (i + 1) + 1 = p + q - i)
      (coboundary (StdSimplex (p + q - i)) (p + q - (i + 1))
        (cupI (i + 1) p q (extendCochain σ u) (extendCochain σ v)))
      (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q - i)))) =
    simpCast (by omega : p + q - (i + 1) + 1 = p + q - i)
      (simpCoboundary S (p + q - (i + 1)) (simpCupI S (i + 1) p q u v)) σ := by
    rw [cochainCast_apply_toTop, simpCast_apply, toTop_comp, Category.comp_id]
    change ∑ j : Fin (p + q - (i + 1) + 2),
        cupI (i + 1) p q (extendCochain σ u) (extendCochain σ v)
          ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega)))).comp
            (SimplexCategory.toTop.map (SimplexCategory.δ j))) =
      ∑ j : Fin (p + q - (i + 1) + 2),
        simpCupI S (i + 1) p q u v
          (S.map (SimplexCategory.δ j) (S.map (eqToHom (congrArg SimplexCategory.mk (by omega))) σ))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toTop_comp, cupI_extendCochain, S.map_comp]
  have hR1 : cochainCast (by omega : (p + 1) + q - (i + 1) = p + q - i)
      (cupI (i + 1) (p + 1) q (coboundary (StdSimplex (p + q - i)) p (extendCochain σ u)) (extendCochain σ v))
      (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q - i)))) =
    simpCast (by omega : (p + 1) + q - (i + 1) = p + q - i)
      (simpCupI S (i + 1) (p + 1) q (simpCoboundary S p u) v) σ := by
    rw [cochainCast_apply_toTop, simpCast_apply, toTop_comp, Category.comp_id, extendCochain_coboundary_cupI]
  have hR2 : cochainCast (by omega : p + (q + 1) - (i + 1) = p + q - i)
      (cupI (i + 1) p (q + 1) (extendCochain σ u) (coboundary (StdSimplex (p + q - i)) q (extendCochain σ v)))
      (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q - i)))) =
    simpCast (by omega : p + (q + 1) - (i + 1) = p + q - i)
      (simpCupI S (i + 1) p (q + 1) u (simpCoboundary S q v)) σ := by
    rw [cochainCast_apply_toTop, simpCast_apply, toTop_comp, Category.comp_id, extendCochain_cupI_coboundary]
  have hR3 : cupI i p q (extendCochain σ u) (extendCochain σ v)
      (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q - i)))) =
    simpCupI S i p q u v σ := by
    rw [cupI_extendCochain, S.map_id]
  have hR4 : cochainCast (by omega : q + p - i = p + q - i)
      (cupI i q p (extendCochain σ v) (extendCochain σ u))
      (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk (p + q - i)))) =
    simpCast (by omega : q + p - i = p + q - i) (simpCupI S i q p v u) σ := by
    rw [cochainCast_apply_toTop, simpCast_apply, toTop_comp, Category.comp_id, cupI_extendCochain]
  simpa only [Pi.add_apply, hL, hR1, hR2, hR3, hR4] using hcob

/-- Specialization of `simpCupI_coboundary_succ` to `i = 0` (`⌣₁`). -/
lemma simpCupI_coboundary_one (S : SimpSet) (p q : ℕ) (h1 : 1 ≤ p + q)
    (u : SimpCochain S p) (v : SimpCochain S q) :
    simpCast (by omega : p + q - 1 + 1 = p + q)
      (simpCoboundary S (p + q - 1) (simpCupI S 1 p q u v)) =
      simpCast (by omega : (p + 1) + q - 1 = p + q)
        (simpCupI S 1 (p + 1) q (simpCoboundary S p u) v) +
      simpCast (by omega : p + (q + 1) - 1 = p + q)
        (simpCupI S 1 p (q + 1) u (simpCoboundary S q v)) +
      simpCup S p q u v +
      simpCast (by omega : q + p = p + q) (simpCup S q p v u) := by
  have h := simpCupI_coboundary_succ S 0 p q h1 u v
  rw [simpCupI_zero, simpCupI_zero] at h
  exact h

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.SimpCupI
