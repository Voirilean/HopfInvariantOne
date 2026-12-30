import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.GluingMid

/-!
# Basic Properties of `FatReal` and Contractibility of Standard Simplices

Provides functoriality `fatRealMap`, naturality with `fatRealProj`, simplicial homeomorphisms,
standard simplex `stdSimpSet k` (`Δ^k`) and boundary `bdrySimpSet k` (`∂Δ^k`), and explicit
cone contractions giving `fatRealProj_stdSimpSet_isHtpyEquiv`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit

/-- Functoriality of `FatReal` on morphisms of simplicial sets. -/
def fatRealMap {A B : SimpSet} (φ : SimpMap A B) : C(FatReal A, FatReal B) where
  toFun := Quot.lift
    (fun p : (Σ q : (Σ n : ℕ, A.obj n), StdSimplex q.1) =>
      Quot.mk (FatRealRel B) ⟨⟨p.1.1, φ.toFun p.1.1 p.1.2⟩, p.2⟩)
    (by
      intro a b hab; cases hab with
      | glue α hα x t =>
        dsimp only; rw [φ.naturality α x]
        exact Quot.sound (FatRealRel.glue α hα (φ.toFun _ x) t))
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun q =>
    continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun p : (Σ m : ℕ, B.obj m) => StdSimplex p.1)
        (i := ⟨q.1, φ.toFun q.1 q.2⟩)))

lemma fatRealProj_natural {A B : SimpSet} (φ : SimpMap A B) :
    (fatRealProj B).comp (fatRealMap φ) = (geomRealMap φ).comp (fatRealProj A) := by
  ext z; obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep z
  simp [fatRealProj, fatRealMap, geomRealMap]

/-- Homeomorphism of `FatReal` induced by mutually inverse simplicial maps. -/
def fatRealHomeo {A B : SimpSet} (φ : SimpMap A B) (ψ : SimpMap B A)
    (hL : ∀ n x, ψ.toFun n (φ.toFun n x) = x) (hR : ∀ n y, φ.toFun n (ψ.toFun n y) = y) :
    FatReal A ≃ₜ FatReal B where
  toFun := fatRealMap φ
  invFun := fatRealMap ψ
  left_inv z := by
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp only [fatRealMap, ContinuousMap.coe_mk]
    exact congrArg (fun u => Quot.mk (FatRealRel A) ⟨⟨n, u⟩, t⟩) (hL n x)
  right_inv z := by
    obtain ⟨⟨⟨n, y⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp only [fatRealMap, ContinuousMap.coe_mk]
    exact congrArg (fun u => Quot.mk (FatRealRel B) ⟨⟨n, u⟩, t⟩) (hR n y)
  continuous_toFun := (fatRealMap φ).continuous
  continuous_invFun := (fatRealMap ψ).continuous

/-- Homeomorphism of `GeomReal` induced by mutually inverse simplicial maps. -/
def geomRealHomeo {A B : SimpSet} (φ : SimpMap A B) (ψ : SimpMap B A)
    (hL : ∀ n x, ψ.toFun n (φ.toFun n x) = x) (hR : ∀ n y, φ.toFun n (ψ.toFun n y) = y) :
    GeomReal A ≃ₜ GeomReal B where
  toFun := geomRealMap φ
  invFun := geomRealMap ψ
  left_inv z := by
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp only [geomRealMap, ContinuousMap.coe_mk]
    exact congrArg (fun u => Quot.mk (GeomRealRel A) ⟨⟨n, u⟩, t⟩) (hL n x)
  right_inv z := by
    obtain ⟨⟨⟨n, y⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp only [geomRealMap, ContinuousMap.coe_mk]
    exact congrArg (fun u => Quot.mk (GeomRealRel B) ⟨⟨n, u⟩, t⟩) (hR n y)
  continuous_toFun := (geomRealMap φ).continuous
  continuous_invFun := (geomRealMap ψ).continuous

/-- Standard `k`-simplex `Δ^k` as a `SimpSet`. -/
def stdSimpSet (k : ℕ) : SimpSet where
  obj n := SimplexCategory.mk n ⟶ SimplexCategory.mk k
  map α f := α ≫ f
  map_id _ := Category.id_comp _
  map_comp _ _ _ := Category.assoc _ _ _

/-- Boundary `∂Δ^k` of the standard `k`-simplex: non-surjective morphisms `[n] → [k]`. -/
def bdrySimpSet (k : ℕ) : SimpSet where
  obj n := { f : SimplexCategory.mk n ⟶ SimplexCategory.mk k // ¬ Function.Surjective f.toOrderHom }
  map α f := ⟨α ≫ f.1, fun hsurj => f.2 (fun y => by
    obtain ⟨x, hx⟩ := hsurj y; exact ⟨α.toOrderHom x, hx⟩)⟩
  map_id f := Subtype.ext (Category.id_comp f.1)
  map_comp α β f := Subtype.ext (Category.assoc α β f.1)

/-- Canonical inclusion `∂Δ^k ↪ Δ^k`. -/
def bdryIncl (k : ℕ) : SimpMap (bdrySimpSet k) (stdSimpSet k) where
  toFun _ f := f.1
  naturality _ _ := rfl

lemma bdryIncl_inj (k n : ℕ) : Function.Injective ((bdryIncl k).toFun n) :=
  fun _ _ h => Subtype.ext h

/-- The constant-zero morphism `[0] ⟶ [k]`. -/
def constZeroHom (k : ℕ) : SimplexCategory.mk 0 ⟶ SimplexCategory.mk k :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

lemma constZeroHom_inj (k : ℕ) : Function.Injective (constZeroHom k).toOrderHom := by
  intro a b _; apply Fin.ext
  have ha := a.2; have hb := b.2; simp only [SimplexCategory.len_mk] at ha hb; omega

/-- The unique point of `StdSimplex 0`. -/
def pt0 : StdSimplex 0 :=
  ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩

/-- Cone on a morphism `α : [n] ⟶ [k]`: sends `0 ↦ 0` and `j+1 ↦ α(j)`. -/
def coneHom {n k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k) :
    SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases (0 : Fin (k + 1)) (fun j => α.toOrderHom j), by
      intro a b hab
      cases a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd hab (not_le.mpr (Fin.succ_pos i))
        | succ j => exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)⟩

/-- Functorial action of cone on simplicial operators `β : [m] ⟶ [n]`. -/
def coneMap {m n : ℕ} (β : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk (n + 1) :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases (0 : Fin (n + 2)) (fun j => (β.toOrderHom j).succ), by
      intro a b hab
      cases a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd hab (not_le.mpr (Fin.succ_pos i))
        | succ j => exact Fin.succ_le_succ_iff.mpr (β.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab))⟩

lemma coneMap_inj {m n : ℕ} {β : SimplexCategory.mk m ⟶ SimplexCategory.mk n}
    (hβ : Function.Injective β.toOrderHom) : Function.Injective (coneMap β).toOrderHom := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hab.symm (Fin.succ_ne_zero _)
  | succ i =>
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.succ_ne_zero _)
    | succ j =>
      simp only [coneMap, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.cases_succ,
        Fin.succ_inj] at hab
      exact congrArg Fin.succ (hβ hab)

lemma coneMap_comp_coneHom {m n k : ℕ} (β : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k) :
    coneMap β ≫ coneHom α = coneHom (β ≫ α) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  cases i using Fin.cases <;> rfl

lemma delta0_comp_coneHom {n k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k) :
    SimplexCategory.δ (0 : Fin (n + 2)) ≫ coneHom α = α := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  simp [coneHom, SimplexCategory.δ, Fin.succAbove]

lemma constZero_comp_coneHom {n k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk k) :
    constZeroHom (n + 1) ≫ coneHom α = constZeroHom k := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl

/-- Cone point `(r, t) ↦ (r, (1 - r) • t)` in `StdSimplex (n + 1)`. -/
def conePt (n : ℕ) : C(unitInterval × StdSimplex n, StdSimplex (n + 1)) where
  toFun p :=
    let v : Fin (n + 2) → NNReal := Fin.cases ⟨p.1.1, p.1.2.1⟩
      (fun j => ⟨(1 - p.1.1) * (p.2.1 j : ℝ),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2.1 j).2⟩)
    ⟨v, by
      show (∑ i : Fin (n + 2), v i) = (1 : NNReal)
      rw [Fin.sum_univ_succ]; apply NNReal.eq
      simp only [v, Fin.cases_zero, Fin.cases_succ, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mk,
        NNReal.coe_one, ← Finset.mul_sum]
      have hsum : (∑ j : Fin (n + 1), (p.2.1 j : ℝ)) = 1 := by
        simpa using congrArg (fun x : NNReal => (x : ℝ)) p.2.2
      rw [hsum]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (continuous_subtype_val.comp continuous_fst).subtype_mk _
    · exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (NNReal.continuous_coe.comp ((continuous_apply j).comp
          (continuous_subtype_val.comp continuous_snd))))).subtype_mk _

private lemma toTop_map_coord {m n : ℕ} (β : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map β t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => β.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap β t).1 j = _
  simp only [SimplexCategory.toTopMap, ContinuousMap.coe_mk]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

lemma toTop_coneMap_conePt {m n : ℕ} (β : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (r : unitInterval) (t : StdSimplex m) :
    SimplexCategory.toTop.map (coneMap β) (conePt m (r, t)) =
      conePt n (r, SimplexCategory.toTop.map β t) := by
  apply Subtype.ext; funext i; rw [toTop_map_coord]
  cases i using Fin.cases with
  | zero =>
    have hfilt : Finset.univ.filter (fun a : Fin (m + 2) => (coneMap β).toOrderHom a = 0) = {0} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases a using Fin.cases with
      | zero => simp [coneMap]
      | succ a' => simp [coneMap, Fin.succ_ne_zero]
    rw [hfilt, Finset.sum_singleton]; rfl
  | succ j =>
    apply NNReal.eq
    simp only [conePt, ContinuousMap.coe_mk, Fin.cases_succ, NNReal.coe_sum, NNReal.coe_mk,
      toTop_map_coord, Finset.mul_sum]
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [coneMap, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.cases_zero,
      Fin.cases_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte, zero_add, Fin.succ_inj,
      NNReal.coe_mk, Finset.sum_filter]

lemma conePt_zero {n : ℕ} (t : StdSimplex n) :
    conePt n (0, t) = SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin (n + 2))) t := by
  apply Subtype.ext; funext i; rw [toTop_map_coord]
  cases i using Fin.cases with
  | zero =>
    have hfilt : Finset.univ.filter
        (fun a : Fin (n + 1) => (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom a = 0) = ∅ := by
      ext a; simp [SimplexCategory.δ, Fin.succAbove, Fin.succ_ne_zero]
    rw [hfilt, Finset.sum_empty]; rfl
  | succ j =>
    have hfilt : Finset.univ.filter
        (fun a : Fin (n + 1) => (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom a = j.succ) = {j} := by
      ext a; simp [SimplexCategory.δ, Fin.succAbove]
    rw [hfilt, Finset.sum_singleton]; apply NNReal.eq; simp [conePt]

lemma conePt_one {n : ℕ} (t : StdSimplex n) :
    conePt n (1, t) = SimplexCategory.toTop.map (constZeroHom (n + 1)) pt0 := by
  apply Subtype.ext; funext i; rw [toTop_map_coord]
  cases i using Fin.cases with
  | zero =>
    have hfilt : Finset.univ.filter (fun a : Fin 1 => (constZeroHom (n + 1)).toOrderHom a = 0) = {0} := by
      ext a; simp [constZeroHom, Fin.eq_zero a]
    rw [hfilt, Finset.sum_singleton]; rfl
  | succ j =>
    have hfilt : Finset.univ.filter (fun a : Fin 1 => (constZeroHom (n + 1)).toOrderHom a = j.succ) = ∅ := by
      ext a; simp [constZeroHom, (Fin.succ_ne_zero j).symm]
    rw [hfilt, Finset.sum_empty]; apply NNReal.eq; simp [conePt]

private lemma continuous_cone_homotopy {k : ℕ}
    {R : (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1) →
         (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1) → Prop}
    (H_fun : unitInterval × Quot R → Quot R)
    (hH : ∀ r s t, H_fun (r, Quot.mk R ⟨s, t⟩) =
      Quot.mk R ⟨⟨s.1 + 1, coneHom s.2⟩, conePt s.1 (r, t)⟩) :
    Continuous H_fun := by
  apply continuous_of_id_prod_quot
  let e := (Homeomorph.prodComm unitInterval
    (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1)).trans Homeomorph.sigmaProdDistrib
  let g : (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1 × unitInterval) → Quot R :=
    fun q => Quot.mk R ⟨⟨q.1.1 + 1, coneHom q.1.2⟩, conePt q.1.1 (q.2.2, q.2.1)⟩
  have hg : Continuous g := continuous_sigma_iff.mpr fun s => continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun q : (Σ m : ℕ, (stdSimpSet k).obj m) => StdSimplex q.1)
      (i := ⟨s.1 + 1, coneHom s.2⟩)).comp
      ((conePt s.1).continuous.comp (continuous_snd.prod_mk continuous_fst)))
  have heq : (fun p : unitInterval × (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1) =>
      H_fun (p.1, Quot.mk R p.2)) = g ∘ e := by ext ⟨r, ⟨s, t⟩⟩; exact hH r s t
  rw [heq]; exact hg.comp e.continuous

/-- `FatReal (stdSimpSet k)` is contractible. -/
lemma fatReal_stdSimpSet_contractible (k : ℕ) :
    ∃ x₀ : FatReal (stdSimpSet k),
      Nonempty ((ContinuousMap.id (FatReal (stdSimpSet k))).Homotopy
        (ContinuousMap.const (FatReal (stdSimpSet k)) x₀)) := by
  let x₀ : FatReal (stdSimpSet k) := Quot.mk (FatRealRel (stdSimpSet k)) ⟨⟨0, constZeroHom k⟩, pt0⟩
  let H_fun : unitInterval × FatReal (stdSimpSet k) → FatReal (stdSimpSet k) := fun p =>
    Quot.lift (fun q : (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1) =>
      Quot.mk (FatRealRel (stdSimpSet k)) ⟨⟨q.1.1 + 1, coneHom q.1.2⟩, conePt q.1.1 (p.1, q.2)⟩)
      (by
        intro a b hab; cases hab with
        | glue β hβ α t =>
          dsimp only; rw [← toTop_coneMap_conePt β p.1 t]
          have h := Quot.sound (FatRealRel.glue (A := stdSimpSet k)
            (coneMap β) (coneMap_inj hβ) (coneHom α) (conePt _ (p.1, t)))
          rw [show (stdSimpSet k).map (coneMap β) (coneHom α) = coneHom ((stdSimpSet k).map β α) from
            coneMap_comp_coneHom β α] at h
          exact h)
      p.2
  refine ⟨x₀, ⟨{
    toContinuousMap := ⟨H_fun, continuous_cone_homotopy H_fun fun _ _ _ => rfl⟩
    map_zero_left := fun z => by
      obtain ⟨⟨⟨n, α⟩, t⟩, rfl⟩ := Quot.exists_rep z
      simp only [ContinuousMap.id_apply]
      change Quot.mk (FatRealRel (stdSimpSet k)) ⟨⟨n + 1, coneHom α⟩, conePt n (0, t)⟩ = _
      rw [conePt_zero]
      have hδ : Function.Injective (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom :=
        fun _ _ h => Fin.succAbove_right_injective (p := (0 : Fin (n + 2))) h
      have h := Quot.sound (FatRealRel.glue (A := stdSimpSet k)
        (SimplexCategory.δ (0 : Fin (n + 2))) hδ (coneHom α) t)
      rw [show (stdSimpSet k).map (SimplexCategory.δ 0) (coneHom α) = α from delta0_comp_coneHom α] at h
      exact h.symm
    map_one_left := fun z => by
      obtain ⟨⟨⟨n, α⟩, t⟩, rfl⟩ := Quot.exists_rep z
      change Quot.mk (FatRealRel (stdSimpSet k)) ⟨⟨n + 1, coneHom α⟩, conePt n (1, t)⟩ = x₀
      rw [conePt_one]
      have h := Quot.sound (FatRealRel.glue (A := stdSimpSet k)
        (constZeroHom (n + 1)) (constZeroHom_inj (n + 1)) (coneHom α) pt0)
      rw [show (stdSimpSet k).map (constZeroHom (n + 1)) (coneHom α) = constZeroHom k from
        constZero_comp_coneHom α] at h
      exact h.symm }⟩⟩

/-- `GeomReal (stdSimpSet k)` is contractible. -/
lemma geomReal_stdSimpSet_contractible (k : ℕ) :
    ∃ y₀ : GeomReal (stdSimpSet k),
      Nonempty ((ContinuousMap.id (GeomReal (stdSimpSet k))).Homotopy
        (ContinuousMap.const (GeomReal (stdSimpSet k)) y₀)) := by
  let y₀ : GeomReal (stdSimpSet k) := Quot.mk (GeomRealRel (stdSimpSet k)) ⟨⟨0, constZeroHom k⟩, pt0⟩
  let H_fun : unitInterval × GeomReal (stdSimpSet k) → GeomReal (stdSimpSet k) := fun p =>
    Quot.lift (fun q : (Σ s : (Σ n : ℕ, (stdSimpSet k).obj n), StdSimplex s.1) =>
      Quot.mk (GeomRealRel (stdSimpSet k)) ⟨⟨q.1.1 + 1, coneHom q.1.2⟩, conePt q.1.1 (p.1, q.2)⟩)
      (by
        intro a b hab; cases hab with
        | glue β α t =>
          dsimp only; rw [← toTop_coneMap_conePt β p.1 t]
          have h := Quot.sound (GeomRealRel.glue (S := stdSimpSet k)
            (coneMap β) (coneHom α) (conePt _ (p.1, t)))
          rw [show (stdSimpSet k).map (coneMap β) (coneHom α) = coneHom ((stdSimpSet k).map β α) from
            coneMap_comp_coneHom β α] at h
          exact h)
      p.2
  refine ⟨y₀, ⟨{
    toContinuousMap := ⟨H_fun, continuous_cone_homotopy H_fun fun _ _ _ => rfl⟩
    map_zero_left := fun z => by
      obtain ⟨⟨⟨n, α⟩, t⟩, rfl⟩ := Quot.exists_rep z
      simp only [ContinuousMap.id_apply]
      change Quot.mk (GeomRealRel (stdSimpSet k)) ⟨⟨n + 1, coneHom α⟩, conePt n (0, t)⟩ = _
      rw [conePt_zero]
      have h := Quot.sound (GeomRealRel.glue (S := stdSimpSet k)
        (SimplexCategory.δ (0 : Fin (n + 2))) (coneHom α) t)
      rw [show (stdSimpSet k).map (SimplexCategory.δ 0) (coneHom α) = α from delta0_comp_coneHom α] at h
      exact h.symm
    map_one_left := fun z => by
      obtain ⟨⟨⟨n, α⟩, t⟩, rfl⟩ := Quot.exists_rep z
      change Quot.mk (GeomRealRel (stdSimpSet k)) ⟨⟨n + 1, coneHom α⟩, conePt n (1, t)⟩ = y₀
      rw [conePt_one]
      have h := Quot.sound (GeomRealRel.glue (S := stdSimpSet k)
        (constZeroHom (n + 1)) (coneHom α) pt0)
      rw [show (stdSimpSet k).map (constZeroHom (n + 1)) (coneHom α) = constZeroHom k from
        constZero_comp_coneHom α] at h
      exact h.symm }⟩⟩

/-- Any continuous map between contractible spaces is a homotopy equivalence. -/
lemma isHtpyEquiv_of_contractible {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y))
    (hX : ∃ x₀ : X, Nonempty ((ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)))
    (hY : ∃ y₀ : Y, Nonempty ((ContinuousMap.id Y).Homotopy (ContinuousMap.const Y y₀))) :
    IsHtpyEquiv f := by
  rcases hX with ⟨x₀, ⟨HX⟩⟩; rcases hY with ⟨y₀, ⟨HY⟩⟩
  refine ⟨ContinuousMap.const Y x₀, ⟨htpyCongr HX.symm (by ext x; rfl) rfl⟩, ⟨?_⟩⟩
  have h1 : (ContinuousMap.const Y (f x₀)).Homotopy (ContinuousMap.const Y y₀) :=
    htpyCompRight HY (ContinuousMap.const Y (f x₀))
  exact (htpyCongr h1 (by ext y; rfl) (by ext y; rfl)).trans HY.symm

/-- `fatRealProj (stdSimpSet k) : ‖Δ^k‖ → |Δ^k|` is a homotopy equivalence for all `k`. -/
theorem fatRealProj_stdSimpSet_isHtpyEquiv (k : ℕ) :
    IsHtpyEquiv (fatRealProj (stdSimpSet k)) :=
  isHtpyEquiv_of_contractible (fatRealProj (stdSimpSet k))
    (fatReal_stdSimpSet_contractible k) (geomReal_stdSimpSet_contractible k)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection
