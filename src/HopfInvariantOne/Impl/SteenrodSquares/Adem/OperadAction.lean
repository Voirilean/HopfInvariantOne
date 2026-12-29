import HopfInvariantOne.Impl.SteenrodSquares.Adem.SurjEval

/-!
# Barratt–Eccles `E₄` Operad Action on Mod 2 Singular Cocycles

Assembles `BarE4ActionBundle` (BMM 2021, §4, Lemma 4.1) by composing:
- `tableRed : NormBarE 4 d →ₗ[ZMod 2] SurjChain` (`Adem.TableReduction`, `Adem.TableRedComp`),
- `surjEval : SurjChain →ₗ[ZMod 2] ZMod 2` (`Adem.SurjEval`),
- simplicial `faceData` restriction and `cupI` ↔ `cupIComb` translation.
-/

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

noncomputable section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Simplicial face maps and `faceData` -/

private lemma castSimplex_strictMono {m n : ℕ} (h : m = n) :
    StrictMono (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1))) :=
  fun _ _ hab => Fin.lt_def.mpr (Fin.lt_def.mp hab)

private def simplexOfMono {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) : C(StdSimplex m, StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.mkHom ⟨f, hf.monotone⟩)

private def castSimplex {m n : ℕ} (h : m = n) : C(StdSimplex m, StdSimplex n) :=
  simplexOfMono (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1)))
    (castSimplex_strictMono h)

private lemma eqToHom_mk_eq_mkHom_finCongr {m n : ℕ} (h : m = n) :
    eqToHom (congrArg SimplexCategory.mk h) =
      SimplexCategory.mkHom
        ⟨fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1)),
          (castSimplex_strictMono h).monotone⟩ := by
  cases h; rfl

private lemma cochainCast_apply_castSimplex {X : Type} [TopologicalSpace X]
    {m n : ℕ} (h : m = n) (φ : SingCochain X m) (σ : SingSimplex X n) :
    cochainCast h φ σ = φ (σ.comp (castSimplex h)) := by
  rw [cochainCast_apply]
  unfold castSimplex simplexOfMono
  rw [eqToHom_mk_eq_mkHom_finCongr h]

private lemma faceOfSubset_eq_simplexOfMono {p n : ℕ} (A : Finset (Fin (n + 1)))
    (hA : A.card = p + 1) :
    faceOfSubset A hA = simplexOfMono (A.orderEmbOfFin hA) (A.orderEmbOfFin hA).strictMono := rfl

private lemma faceMap_eq_simplexOfMono {n : ℕ} (v : Fin (n + 2)) :
    faceMap v = simplexOfMono (Fin.succAboveOrderEmb v) (Fin.succAboveOrderEmb v).strictMono := rfl

private lemma comp_toTop_map {X : Type} [TopologicalSpace X] {a b c : SimplexCategory}
    (σ : C(SimplexCategory.toTopObj c, X)) (f : a ⟶ b) (g : b ⟶ c) :
    (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
      σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
  rw [ContinuousMap.comp_assoc, Functor.map_comp]; rfl

private lemma simplexOfMono_comp {a b c : ℕ}
    (f : Fin (b + 1) → Fin (c + 1)) (hf : StrictMono f)
    (g : Fin (a + 1) → Fin (b + 1)) (hg : StrictMono g) :
    (simplexOfMono f hf).comp (simplexOfMono g hg) =
      simplexOfMono (fun k => f (g k)) (hf.comp hg) := by
  unfold simplexOfMono
  have hcomp : (SimplexCategory.mkHom ⟨g, hg.monotone⟩) ≫
      (SimplexCategory.mkHom ⟨f, hf.monotone⟩) =
      SimplexCategory.mkHom ⟨fun k => f (g k), (hf.comp hg).monotone⟩ := by
    ext x; rfl
  have hct := comp_toTop_map (X := StdSimplex c)
      (ContinuousMap.id (StdSimplex c))
      (SimplexCategory.mkHom ⟨g, hg.monotone⟩)
      (SimplexCategory.mkHom ⟨f, hf.monotone⟩)
  simpa [hcomp] using hct

private lemma simplexOfMono_congr {m n : ℕ} {f g : Fin (m + 1) → Fin (n + 1)}
    (hf : StrictMono f) (hg : StrictMono g) (h : f = g) :
    simplexOfMono f hf = simplexOfMono g hg := by
  subst h; rfl

private lemma faceOfSubset_comp_faceOfSubset {p d N : ℕ}
    (W : Finset (Fin (N + 1))) (hW : W.card = d + 1)
    (A : Finset (Fin (d + 1))) (hA : A.card = p + 1) :
    (faceOfSubset W hW).comp (faceOfSubset A hA) =
      faceOfSubset (A.map (W.orderEmbOfFin hW).toEmbedding)
        (by rw [Finset.card_map, hA]) := by
  let w := W.orderEmbOfFin hW
  let a := A.orderEmbOfFin hA
  have hcard : (A.map w.toEmbedding).card = p + 1 := by rw [Finset.card_map, hA]
  have hfun : (fun k : Fin (p + 1) => w (a k)) =
      ⇑((A.map w.toEmbedding).orderEmbOfFin hcard) := by
    apply Finset.orderEmbOfFin_unique
    · intro j; exact Finset.mem_map.mpr ⟨a j, Finset.orderEmbOfFin_mem A hA j, rfl⟩
    · exact w.strictMono.comp a.strictMono
  calc (faceOfSubset W hW).comp (faceOfSubset A hA)
      = simplexOfMono (fun k : Fin (p + 1) => w (a k))
          (w.strictMono.comp a.strictMono) := by
        rw [faceOfSubset_eq_simplexOfMono, faceOfSubset_eq_simplexOfMono, simplexOfMono_comp]
    _ = simplexOfMono ((A.map w.toEmbedding).orderEmbOfFin hcard)
          ((A.map w.toEmbedding).orderEmbOfFin hcard).strictMono :=
        simplexOfMono_congr _ _ hfun
    _ = faceOfSubset (A.map w.toEmbedding) hcard := by
        rw [faceOfSubset_eq_simplexOfMono]

private lemma faceMap_comp_faceOfSubset {p n : ℕ} (v : Fin (n + 2))
    (A : Finset (Fin (n + 1))) (hA : A.card = p + 1) :
    (faceMap v).comp (faceOfSubset A hA) =
      faceOfSubset (A.map (Fin.succAboveOrderEmb v).toEmbedding)
        (by rw [Finset.card_map, hA]) := by
  let w := Fin.succAboveOrderEmb v
  let a := A.orderEmbOfFin hA
  have hcard : (A.map w.toEmbedding).card = p + 1 := by rw [Finset.card_map, hA]
  have hfun : (fun k : Fin (p + 1) => w (a k)) =
      ⇑((A.map w.toEmbedding).orderEmbOfFin hcard) := by
    apply Finset.orderEmbOfFin_unique
    · intro j; exact Finset.mem_map.mpr ⟨a j, Finset.orderEmbOfFin_mem A hA j, rfl⟩
    · exact w.strictMono.comp a.strictMono
  calc (faceMap v).comp (faceOfSubset A hA)
      = simplexOfMono (fun k : Fin (p + 1) => w (a k))
          (w.strictMono.comp a.strictMono) := by
        rw [faceMap_eq_simplexOfMono, faceOfSubset_eq_simplexOfMono, simplexOfMono_comp]
    _ = simplexOfMono ((A.map w.toEmbedding).orderEmbOfFin hcard)
          ((A.map w.toEmbedding).orderEmbOfFin hcard).strictMono :=
        simplexOfMono_congr _ _ hfun
    _ = faceOfSubset (A.map w.toEmbedding) hcard := by
        rw [faceOfSubset_eq_simplexOfMono]

private lemma faceOfSubset_comp_faceMap {p n : ℕ}
    (A : Finset (Fin (n + 1))) (hA : A.card = p + 2) (j : Fin (p + 2)) :
    (faceOfSubset A hA).comp (faceMap j) =
      faceOfSubset (A.erase (A.orderEmbOfFin hA j))
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem A hA j), hA]; omega) := by
  let a := A.orderEmbOfFin hA
  have hcard : (A.erase (a j)).card = p + 1 := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem A hA j), hA]; omega
  have hfun : (fun k : Fin (p + 1) => a (Fin.succAboveOrderEmb j k)) =
      ⇑((A.erase (a j)).orderEmbOfFin hcard) := by
    apply Finset.orderEmbOfFin_unique
    · intro m
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.orderEmbOfFin_mem A hA _⟩
      intro heq
      exact Fin.succAbove_ne j m (a.injective heq)
    · exact a.strictMono.comp (Fin.succAboveOrderEmb j).strictMono
  calc (faceOfSubset A hA).comp (faceMap j)
      = simplexOfMono (fun k : Fin (p + 1) => a (Fin.succAboveOrderEmb j k))
          (a.strictMono.comp (Fin.succAboveOrderEmb j).strictMono) := by
        rw [faceOfSubset_eq_simplexOfMono, faceMap_eq_simplexOfMono, simplexOfMono_comp]
    _ = simplexOfMono ((A.erase (a j)).orderEmbOfFin hcard)
          ((A.erase (a j)).orderEmbOfFin hcard).strictMono :=
        simplexOfMono_congr _ _ hfun
    _ = faceOfSubset (A.erase (a j)) hcard := by
        rw [faceOfSubset_eq_simplexOfMono]

private def faceData {X : Type} [TopologicalSpace X] (r : ℕ)
    (φ : SingCochain X r) {N : ℕ} (σ : SingSimplex X N) :
    Finset (Fin (N + 1)) → ZMod 2 :=
  fun S => if hS : S.card = r + 1 then φ (σ.comp (faceOfSubset S hS)) else 0

private lemma faceData_cocycle {X : Type} [TopologicalSpace X] {r N : ℕ}
    (φ : SingCochain X r) (hφ : coboundary X r φ = 0) (σ : SingSimplex X N) :
    IsCocycleData r (N + 1) (faceData r φ σ) := by
  intro U hU
  have hτ : coboundary X r φ (σ.comp (faceOfSubset U hU)) = 0 := by rw [hφ]; rfl
  have hsum : (∑ j : Fin (r + 2), φ ((σ.comp (faceOfSubset U hU)).comp (faceMap j))) = 0 := by
    simpa [coboundary] using hτ
  rw [← hsum]
  symm
  refine Finset.sum_nbij (fun j : Fin (r + 2) => U.orderEmbOfFin hU j)
    (fun j _ => Finset.orderEmbOfFin_mem U hU j) ?_ ?_ ?_
  · intro j₁ _ j₂ _ heq; exact (U.orderEmbOfFin hU).injective heq
  · intro x hx
    rw [Finset.mem_coe] at hx
    have hr : x ∈ Set.range (U.orderEmbOfFin hU) := by rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hr with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
  · intro j _
    have hcard : (U.erase (U.orderEmbOfFin hU j)).card = r + 1 := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem U hU j), hU]; omega
    simp only [faceData, hcard, ↓reduceDIte]
    rw [ContinuousMap.comp_assoc, faceOfSubset_comp_faceMap]

private def valEmb {m n : ℕ} (h : m = n) : Fin (m + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by omega⟩) (fun _ _ hlt => hlt)

private lemma valEmb_apply {m n : ℕ} (h : m = n) (i : Fin (m + 1)) :
    (valEmb h i).val = i.val := rfl

private lemma valEmb_surj {m n : ℕ} (h : m = n) :
    ∀ y : Fin (n + 1), ∃ x : Fin (m + 1), valEmb h x = y := by
  intro y; exact ⟨⟨y.val, by omega⟩, Fin.ext rfl⟩

private lemma castSimplex_eq_valEmb {m n : ℕ} (h : m = n) :
    castSimplex h = simplexOfMono (valEmb h) (valEmb h).strictMono := rfl

private lemma castSimplex_comp_faceOfSubset {p m n : ℕ} (h : m = n)
    (A : Finset (Fin (m + 1))) (hA : A.card = p + 1) :
    (castSimplex h).comp (faceOfSubset A hA) =
      faceOfSubset (A.map (valEmb h).toEmbedding)
        (by rw [Finset.card_map, hA]) := by
  let v := valEmb h
  let a := A.orderEmbOfFin hA
  have hcard : (A.map v.toEmbedding).card = p + 1 := by rw [Finset.card_map, hA]
  have hfun : (fun k : Fin (p + 1) => v (a k)) =
      ⇑((A.map v.toEmbedding).orderEmbOfFin hcard) := by
    apply Finset.orderEmbOfFin_unique
    · intro k; exact Finset.mem_map.mpr ⟨a k, Finset.orderEmbOfFin_mem A hA k, rfl⟩
    · exact v.strictMono.comp a.strictMono
  calc (castSimplex h).comp (faceOfSubset A hA)
      = simplexOfMono (fun k : Fin (p + 1) => v (a k))
          (v.strictMono.comp a.strictMono) := by
        rw [castSimplex_eq_valEmb, faceOfSubset_eq_simplexOfMono, simplexOfMono_comp]
    _ = simplexOfMono ((A.map v.toEmbedding).orderEmbOfFin hcard)
          ((A.map v.toEmbedding).orderEmbOfFin hcard).strictMono :=
        simplexOfMono_congr _ _ hfun
    _ = faceOfSubset (A.map v.toEmbedding) hcard := by
        rw [faceOfSubset_eq_simplexOfMono]

private lemma faceData_comp_castSimplex {X : Type} [TopologicalSpace X] {r m n : ℕ}
    (h : m = n) (φ : SingCochain X r) (σ : SingSimplex X n) :
    faceData r φ (σ.comp (castSimplex h)) =
      fun S : Finset (Fin (m + 1)) =>
        faceData r φ σ (S.map (valEmb h).toEmbedding) := by
  funext S
  by_cases hS : S.card = r + 1
  · have hS' : (S.map (valEmb h).toEmbedding).card = r + 1 := by rw [Finset.card_map, hS]
    simp only [faceData, hS, hS', ↓reduceDIte]
    rw [ContinuousMap.comp_assoc, castSimplex_comp_faceOfSubset h S hS]
  · have hS' : (S.map (valEmb h).toEmbedding).card ≠ r + 1 := by rw [Finset.card_map]; exact hS
    simp only [faceData, hS, hS', ↓reduceDIte]

private lemma faceData_comp_faceOfSubset {X : Type} [TopologicalSpace X] {r d N : ℕ}
    (φ : SingCochain X r) (σ : SingSimplex X N)
    (W : Finset (Fin (N + 1))) (hW : W.card = d + 1) :
    faceData r φ (σ.comp (faceOfSubset W hW)) =
      fun S : Finset (Fin (d + 1)) =>
        faceData r φ σ (S.map (W.orderEmbOfFin hW).toEmbedding) := by
  funext S
  by_cases hS : S.card = r + 1
  · have hS' : (S.map (W.orderEmbOfFin hW).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    simp only [faceData, hS, hS', ↓reduceDIte]
    rw [ContinuousMap.comp_assoc, faceOfSubset_comp_faceOfSubset W hW S hS]
  · have hS' : (S.map (W.orderEmbOfFin hW).toEmbedding).card ≠ r + 1 := by
      rw [Finset.card_map]; exact hS
    simp only [faceData, hS, hS', ↓reduceDIte]

private lemma succAbove_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    ((Fin.succAboveOrderEmb p) x).val = if x.val < p.val then x.val else x.val + 1 := by
  change (p.succAbove x : ℕ) = _
  by_cases h : x.val < p.val
  · have hlt : x.castSucc < p := h
    rw [Fin.succAbove_of_castSucc_lt p x hlt, if_pos h]; rfl
  · have hle : p ≤ x.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc p x hle, if_neg h]; rfl

private lemma face_vertex_map_eq {n N : ℕ} (hdeg : n + 1 = N)
    (v : Fin (n + 2)) (S : Finset (Fin N)) :
    ((S.map (finCongr hdeg.symm).toEmbedding).map
        (Fin.succAboveOrderEmb v).toEmbedding).map
        (valEmb hdeg).toEmbedding
      = S.map (Fin.succAboveOrderEmb
          (finCongr (by omega : n + 2 = N + 1) v)).toEmbedding := by
  let e := finCongr hdeg.symm
  let w : Fin (N + 1) := finCongr (by omega : n + 2 = N + 1) v
  have hf : (fun x : Fin N => valEmb hdeg (Fin.succAboveOrderEmb v (e x))) =
      (fun x : Fin N => Fin.succAboveOrderEmb w x) := by
    funext x
    apply Fin.ext
    change (valEmb hdeg (Fin.succAboveOrderEmb v (e x))).val = (Fin.succAboveOrderEmb w x).val
    rw [valEmb_apply, succAbove_val v (e x), succAbove_val w x]
    rfl
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨c, hc, rfl⟩
    rcases Finset.mem_map.mp hc with ⟨b, hb, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, ha, (congrFun hf a).symm⟩
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨Fin.succAboveOrderEmb v (e a),
      Finset.mem_map.mpr ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩, congrFun hf a⟩

private def restrictFaceData {X : Type} [TopologicalSpace X] {n N : ℕ}
    (hdeg : n + 1 = N) (r : ℕ) (φ : SingCochain X r) (τ : SingSimplex X n) :
    Finset (Fin N) → ZMod 2 :=
  fun S => faceData r φ τ (S.map (finCongr hdeg.symm).toEmbedding)

private lemma restrictFaceData_face {X : Type} [TopologicalSpace X] {n N r : ℕ}
    (hdeg : n + 1 = N) (φ : SingCochain X r) (σ : SingSimplex X N) (v : Fin (n + 2)) :
    restrictFaceData hdeg r φ ((σ.comp (castSimplex hdeg)).comp (faceMap v)) =
      restrictData (finCongr (by omega : n + 2 = N + 1) v) (faceData r φ σ) := by
  funext S
  set w : Fin (N + 1) := finCongr (by omega : n + 2 = N + 1) v
  by_cases hS : S.card = r + 1
  · have hT : (S.map (finCongr hdeg.symm).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    have hSw : (S.map (Fin.succAboveOrderEmb w).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    unfold restrictFaceData faceData restrictData
    dsimp only
    simp only [hT, hSw, ↓reduceDIte]
    have hcomp : (((σ.comp (castSimplex hdeg)).comp (faceMap v)).comp
        (faceOfSubset (S.map (finCongr hdeg.symm).toEmbedding) hT)) =
        σ.comp (faceOfSubset (S.map (Fin.succAboveOrderEmb w).toEmbedding) hSw) := by
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      congr 1
      rw [faceMap_comp_faceOfSubset v (S.map (finCongr hdeg.symm).toEmbedding) hT]
      have hcard2 : ((S.map (finCongr hdeg.symm).toEmbedding).map
            (Fin.succAboveOrderEmb v).toEmbedding).card = r + 1 := by
        rw [Finset.card_map, hT]
      rw [castSimplex_comp_faceOfSubset hdeg
        ((S.map (finCongr hdeg.symm).toEmbedding).map
          (Fin.succAboveOrderEmb v).toEmbedding) hcard2]
      congr 1
      exact face_vertex_map_eq hdeg v S
    rw [hcomp]
  · have hT : (S.map (finCongr hdeg.symm).toEmbedding).card ≠ r + 1 := by
      rw [Finset.card_map]; exact hS
    have hSw : (S.map (Fin.succAboveOrderEmb w).toEmbedding).card ≠ r + 1 := by
      rw [Finset.card_map]; exact hS
    unfold restrictFaceData faceData restrictData
    dsimp only
    simp only [hT, hSw, ↓reduceDIte]

/-! ### Part 2: `cupI` ↔ `cupIComb` translation -/

private lemma mem_map_orderEmb_iff {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (S : Finset (Fin (d + 1))) (x : Fin (d + 1)) :
    e x ∈ S.map e.toEmbedding ↔ x ∈ S := by
  simp [Finset.mem_map]

private lemma card_filter_map_lt {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (S : Finset (Fin (d + 1))) (y : Fin (d + 1)) :
    ((S.map e.toEmbedding).filter (· < e y)).card = (S.filter (· < y)).card := by
  symm
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, e.lt_iff_lt.mpr hx.2⟩
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro x hx
    rw [Finset.mem_filter] at hx
    rcases Finset.mem_map.mp hx.1 with ⟨z, hzS, rfl⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨hzS, e.lt_iff_lt.mp hx.2⟩, rfl⟩

private lemma isRegularPair_map_iff {d N i : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (W A B : Finset (Fin (d + 1))) :
    IsRegularPair i (W.map e.toEmbedding) (A.map e.toEmbedding) (B.map e.toEmbedding) ↔
      IsRegularPair i W A B := by
  constructor
  · rintro ⟨hun, hint, hpar⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.map_injective e.toEmbedding; rw [Finset.map_union]; exact hun
    · rw [← Finset.map_inter] at hint; simpa using hint
    · intro x hxW hxAB
      have hxW' : e x ∈ W.map e.toEmbedding := Finset.mem_map.mpr ⟨x, hxW, rfl⟩
      have hxAB' : e x ∉ A.map e.toEmbedding ∩ B.map e.toEmbedding := by
        rw [← Finset.map_inter, mem_map_orderEmb_iff]; exact hxAB
      have h := hpar (e x) hxW' hxAB'
      rwa [← Finset.map_inter, mem_map_orderEmb_iff, card_filter_map_lt] at h
  · rintro ⟨hun, hint, hpar⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.map_union, hun]
    · rw [← Finset.map_inter, Finset.card_map, hint]
    · intro y hyW hyAB
      rcases Finset.mem_map.mp hyW with ⟨x, hxW, rfl⟩
      have hxAB : x ∉ A ∩ B := fun h =>
        hyAB (by rw [← Finset.map_inter]; exact Finset.mem_map.mpr ⟨x, h, rfl⟩)
      have h := hpar x hxW hxAB
      simp only [RelEmbedding.coe_toEmbedding]
      rwa [← Finset.map_inter, mem_map_orderEmb_iff, card_filter_map_lt]

private lemma cupIComb_map_orderEmb {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (he : ∀ y : Fin (N + 1), ∃ x : Fin (d + 1), e x = y)
    (i r s : ℕ) (f g : Finset (Fin (N + 1)) → ZMod 2) :
    cupIComb i r s (fun S => f (S.map e.toEmbedding))
        (fun S => g (S.map e.toEmbedding)) Finset.univ =
      cupIComb i r s f g Finset.univ := by
  have hmap_univ : Finset.univ.map e.toEmbedding = Finset.univ := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]; exact he y
  have hsurj : ∀ T : Finset (Fin (N + 1)), ∃ S : Finset (Fin (d + 1)),
      S.map e.toEmbedding = T := by
    intro T
    refine ⟨Finset.univ.filter (fun x => e x ∈ T), ?_⟩
    ext y
    constructor
    · intro hy; rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    · intro hy; rcases he y with ⟨x, rfl⟩
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  unfold cupIComb
  refine Finset.sum_nbij (fun A : Finset (Fin (d + 1)) => A.map e.toEmbedding)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Finset.map_injective e.toEmbedding h)
    (fun T _ => let ⟨S, hS⟩ := hsurj T; ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), hS⟩)
    (fun A _ => ?_)
  refine Finset.sum_nbij (fun B : Finset (Fin (d + 1)) => B.map e.toEmbedding)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Finset.map_injective e.toEmbedding h)
    (fun T _ => let ⟨S, hS⟩ := hsurj T; ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), hS⟩)
    (fun B _ => ?_)
  have hreg : IsRegularPair i Finset.univ (A.map e.toEmbedding) (B.map e.toEmbedding) ↔
      IsRegularPair i Finset.univ A B := by
    have := isRegularPair_map_iff (i := i) e Finset.univ A B
    rwa [hmap_univ] at this
  simp only [hreg, Finset.card_map]

private lemma cupIComb_map_orderEmb_face {d N : ℕ} (w : Fin (d + 1) ↪o Fin (N + 1))
    (W : Finset (Fin (N + 1))) (hW : Finset.univ.map w.toEmbedding = W)
    (i r s : ℕ) (f g : Finset (Fin (N + 1)) → ZMod 2) :
    cupIComb i r s f g W =
      cupIComb i r s (fun A => f (A.map w.toEmbedding))
        (fun B => g (B.map w.toEmbedding)) Finset.univ := by
  have hrange : ∀ x : Fin (N + 1), x ∈ W ↔ ∃ y : Fin (d + 1), w y = x := by
    intro x; rw [← hW]; simp [Finset.mem_map]
  have hmem_pow : ∀ S : Finset (Fin (d + 1)), S.map w.toEmbedding ∈ W.powerset := by
    intro S; rw [Finset.mem_powerset]; intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact (hrange (w y)).mpr ⟨y, rfl⟩
  have hsurj : ∀ A ∈ W.powerset, ∃ S : Finset (Fin (d + 1)), S.map w.toEmbedding = A := by
    intro A hA; rw [Finset.mem_powerset] at hA
    refine ⟨Finset.univ.filter (fun y => w y ∈ A), ?_⟩
    ext x; constructor
    · intro hx; rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
    · intro hxA; rcases (hrange x).mp (hA hxA) with ⟨y, rfl⟩
      exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
  unfold cupIComb
  have hsubL : ∀ {A' B' : Finset (Fin (N + 1))}, IsRegularPair i W A' B' → A' ⊆ W :=
    fun h x hx => h.1 ▸ Finset.mem_union_left _ hx
  have hsubR : ∀ {A' B' : Finset (Fin (N + 1))}, IsRegularPair i W A' B' → B' ⊆ W :=
    fun h x hx => h.1 ▸ Finset.mem_union_right _ hx
  have houter : (∑ A' : Finset (Fin (N + 1)), ∑ B' : Finset (Fin (N + 1)),
        if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
        then f A' * g B' else 0) =
      ∑ A' ∈ W.powerset, ∑ B' ∈ W.powerset,
        if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
        then f A' * g B' else 0 := by
    symm
    refine (Finset.sum_congr rfl fun A' _ => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun A' _ hA' =>
        Finset.sum_eq_zero fun B' _ => by
          rw [if_neg]; intro hc; exact hA' (Finset.mem_powerset.mpr (hsubL hc.1)))
    exact Finset.sum_subset (Finset.subset_univ _) fun B' _ hB' => by
      rw [if_neg]; intro hc; exact hB' (Finset.mem_powerset.mpr (hsubR hc.1))
  rw [houter]
  symm
  refine Finset.sum_nbij (fun A : Finset (Fin (d + 1)) => A.map w.toEmbedding)
    (fun A _ => hmem_pow A)
    (fun _ _ _ _ h => Finset.map_injective w.toEmbedding h)
    (fun A' hA' => let ⟨S, hS⟩ := hsurj A' hA'; ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), hS⟩)
    (fun A _ => ?_)
  refine Finset.sum_nbij (fun B : Finset (Fin (d + 1)) => B.map w.toEmbedding)
    (fun B _ => hmem_pow B)
    (fun _ _ _ _ h => Finset.map_injective w.toEmbedding h)
    (fun B' hB' => let ⟨S, hS⟩ := hsurj B' hB'; ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), hS⟩)
    (fun B _ => ?_)
  have hreg : IsRegularPair i W (A.map w.toEmbedding) (B.map w.toEmbedding) ↔
      IsRegularPair i Finset.univ A B := by
    rw [← hW]; exact isRegularPair_map_iff (i := i) w Finset.univ A B
  simp only [hreg, Finset.card_map]

/-- Direct equality between `cupI` and `cupIComb` on `Finset.univ`, via `isRegularPair_iff_exists_strictMono`. -/
private lemma cupI_eq_cupIComb_univ {X : Type} [TopologicalSpace X] (i p q : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X (p + q - i)) :
    cupI i p q φ ψ σ =
      cupIComb i p q (faceData p φ σ) (faceData q ψ σ) Finset.univ := by
  change cupICochain i p q φ ψ σ = _
  unfold cupICochain cupIComb
  rw [← Fintype.sum_prod_type']
  -- Filter LHS to `StrictMono s`, RHS to `IsRegularPair i univ P.1 P.2`
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => StrictMono s)]
  have hz1 : (∑ s ∈ Finset.univ.filter (fun s : Fin (i + 1) → Fin (p + q - i + 1) => ¬ StrictMono s),
      if hs : StrictMono s then
        if hA : (cupIFirstSet i (p + q - i) s).card = p + 1 then
          if hB : (cupISecondSet i (p + q - i) s).card = q + 1 then
            φ (σ.comp (faceOfSubset (cupIFirstSet i (p + q - i) s) hA)) *
              ψ (σ.comp (faceOfSubset (cupISecondSet i (p + q - i) s) hB))
          else 0
        else 0
      else 0) = 0 :=
    Finset.sum_eq_zero fun s hs => by simp only [(Finset.mem_filter.mp hs).2, ↓reduceDIte]
  rw [hz1, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)) =>
      IsRegularPair i Finset.univ P.1 P.2)]
  have hz2 : (∑ P ∈ Finset.univ.filter
      (fun P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)) =>
        ¬ IsRegularPair i Finset.univ P.1 P.2),
      if IsRegularPair i Finset.univ P.1 P.2 ∧ P.1.card = p + 1 ∧ P.2.card = q + 1 then
        faceData p φ σ P.1 * faceData q ψ σ P.2
      else 0) = 0 :=
    Finset.sum_eq_zero fun P hP => if_neg (fun hc => (Finset.mem_filter.mp hP).2 hc.1)
  rw [hz2, add_zero]
  symm
  refine Finset.sum_nbij
    (fun s : Fin (i + 1) → Fin (p + q - i + 1) =>
      (cupIFirstSet i (p + q - i) s, cupISecondSet i (p + q - i) s))
    (fun s hs => by
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _,
        (isRegularPair_iff_exists_strictMono Finset.univ _ _).mpr
          ⟨s, hs.2, fun _ => Finset.mem_univ _, by simp, by simp⟩⟩)
    (fun s₁ hs₁ s₂ hs₂ heq => by
      have h1 : StrictMono s₁ := (Finset.mem_filter.mp hs₁).2
      have h2 : StrictMono s₂ := (Finset.mem_filter.mp hs₂).2
      have hA : cupIFirstSet i (p + q - i) s₁ = cupIFirstSet i (p + q - i) s₂ :=
        congrArg Prod.fst heq
      have hB : cupISecondSet i (p + q - i) s₁ = cupISecondSet i (p + q - i) s₂ :=
        congrArg Prod.snd heq
      have himg : Finset.univ.image s₁ = Finset.univ.image s₂ := by
        rw [← cupIFirstSet_inter_secondSet' h1, ← cupIFirstSet_inter_secondSet' h2, hA, hB]
      have hcard : (Finset.univ.image s₁).card = i + 1 := by
        rw [Finset.card_image_of_injective _ h1.injective, Finset.card_univ, Fintype.card_fin]
      have he1 : s₁ = ⇑((Finset.univ.image s₁).orderEmbOfFin hcard) :=
        Finset.orderEmbOfFin_unique hcard (fun k => Finset.mem_image_of_mem s₁ (Finset.mem_univ k)) h1
      have he2 : s₂ = ⇑((Finset.univ.image s₁).orderEmbOfFin hcard) :=
        Finset.orderEmbOfFin_unique hcard
          (fun k => himg ▸ Finset.mem_image_of_mem s₂ (Finset.mem_univ k)) h2
      exact he1.trans he2.symm)
    (fun P hP => by
      rw [Finset.mem_coe, Finset.mem_filter] at hP
      rcases (isRegularPair_iff_exists_strictMono Finset.univ P.1 P.2).mp hP.2 with
        ⟨s, hs, _, hA, hB⟩
      refine ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩), ?_⟩
      exact Prod.ext (by simpa using hA.symm) (by simpa using hB.symm))
    (fun s hs => by
      have hsm : StrictMono s := (Finset.mem_filter.mp hs).2
      have hreg : IsRegularPair i Finset.univ
          (cupIFirstSet i (p + q - i) s) (cupISecondSet i (p + q - i) s) :=
        (isRegularPair_iff_exists_strictMono Finset.univ _ _).mpr
          ⟨s, hsm, fun _ => Finset.mem_univ _, by simp, by simp⟩
      simp only [hsm, ↓reduceDIte]
      by_cases hA : (cupIFirstSet i (p + q - i) s).card = p + 1
      · by_cases hB : (cupISecondSet i (p + q - i) s).card = q + 1
        · simp only [hA, hB, hreg, and_self, ↓reduceDIte, ↓reduceIte, faceData]
        · simp only [hA, hB, ↓reduceDIte, and_false, ↓reduceIte]
      · simp only [hA, ↓reduceDIte, false_and, and_false, ↓reduceIte])

private lemma cupI_face_eq_cupIComb {X : Type} [TopologicalSpace X] {N i p q : ℕ}
    (φ : SingCochain X p) (ψ : SingCochain X q)
    (σ : SingSimplex X N) (W : Finset (Fin (N + 1)))
    (hW : W.card = p + q - i + 1) :
    cupI i p q φ ψ (σ.comp (faceOfSubset W hW)) =
      cupIComb i p q (faceData p φ σ) (faceData q ψ σ) W := by
  let w := W.orderEmbOfFin hW
  have hw_map : Finset.univ.map w.toEmbedding = W := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; exact Finset.orderEmbOfFin_mem W hW y
    · intro hx
      have hx' : x ∈ Set.range (W.orderEmbOfFin hW) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact hx'
  rw [cupI_eq_cupIComb_univ, faceData_comp_faceOfSubset φ σ W hW,
      faceData_comp_faceOfSubset ψ σ W hW,
      ← cupIComb_map_orderEmb_face w W hw_map]

private lemma cochainCast_cupI {X : Type} [TopologicalSpace X] {i p q N : ℕ}
    (h : p + q - i = N) (φ : SingCochain X p) (ψ : SingCochain X q)
    (σ : SingSimplex X N) :
    cochainCast h (cupI i p q φ ψ) σ =
      cupIComb i p q (faceData p φ σ) (faceData q ψ σ) Finset.univ := by
  rw [cochainCast_apply_castSimplex h, cupI_eq_cupIComb_univ,
      faceData_comp_castSimplex h φ σ, faceData_comp_castSimplex h ψ σ]
  exact cupIComb_map_orderEmb (valEmb h) (valEmb_surj h) i p q (faceData p φ σ) (faceData q ψ σ)

/-! ### Part 3: Construction of `BarE4ActionBundle` -/

private lemma surjEval_cast (n : ℕ) {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (a : Finset (Fin N₁) → ZMod 2) (c : SurjChain) :
    surjEval n N₁ a c =
      surjEval n N₂ (fun S => a (S.map (finCongr h.symm).toEmbedding)) c := by
  subst h
  simp

/-- The Barratt–Eccles `E₄` operad action on mod 2 singular cocycles via `tableRed` + `surjEval`. -/
def barE4Act {X : Type} [TopologicalSpace X] (n d : ℕ) (_hd : d ≤ 4 * n) :
    NormBarE 4 d →ₗ[ZMod 2] (LinearMap.ker (coboundary X n) → SingCochain X (4 * n - d)) where
  toFun c α σ := surjEval n (4 * n - d + 1) (faceData n α.1 σ) (tableRed d c)
  map_add' c₁ c₂ := by
    funext α σ
    simp only [Pi.add_apply, map_add]
  map_smul' r c := by
    funext α σ
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

/-- **Main theorem of `OperadAction`**: the Barratt–Eccles `E₄` operad action satisfies
`BarE4ActionBundle` (BMM 2021, §4, Lemma 4.1). -/
theorem barE4ActionBundle : BarE4ActionBundle := by
  refine ⟨fun {X} _ n d hd => barE4Act n d hd, ?_, ?_, ?_⟩
  · -- (1) Σ₄-invariance
    intro X _ n d hd σ c α
    funext τ
    change surjEval n (4 * n - d + 1) (faceData n α.1 τ) (tableRed d (normBarAction 4 d σ c)) =
      surjEval n (4 * n - d + 1) (faceData n α.1 τ) (tableRed d c)
    rw [tableRed_equivariant, surjEval_mapWordLinear]
  · -- (2) Chain map property
    intro X _ n d hd1 z α
    funext σ
    have hdeg : 4 * n - (d + 1) + 1 = 4 * n - d := by omega
    change surjEval n (4 * n - d + 1) (faceData n α.1 σ) (tableRed d (normBarDiff 4 d z)) = _
    rw [← tableRed_diff d z, surjEval_surjDiff n (4 * n - d) (faceData n α.1 σ)
      (faceData_cocycle α.1 α.2 σ) (tableRed (d + 1) z)]
    rw [cochainCast_apply_castSimplex hdeg]
    change _ = ∑ v : Fin (4 * n - (d + 1) + 2),
      surjEval n (4 * n - (d + 1) + 1)
        (faceData n α.1 ((σ.comp (castSimplex hdeg)).comp (faceMap v))) (tableRed (d + 1) z)
    symm
    refine Finset.sum_nbij
      (fun v : Fin (4 * n - (d + 1) + 2) => finCongr (by omega : 4 * n - (d + 1) + 2 = 4 * n - d + 1) v)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => (finCongr (by omega : 4 * n - (d + 1) + 2 = 4 * n - d + 1)).injective h)
      (fun w _ => ⟨finCongr (by omega : 4 * n - d + 1 = 4 * n - (d + 1) + 2) w,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun v _ => ?_)
    dsimp only
    rw [surjEval_cast n hdeg (faceData n α.1 ((σ.comp (castSimplex hdeg)).comp (faceMap v))) (tableRed (d + 1) z)]
    change surjEval n (4 * n - d)
        (restrictFaceData hdeg n α.1 ((σ.comp (castSimplex hdeg)).comp (faceMap v)))
        (tableRed (d + 1) z) = _
    rw [restrictFaceData_face hdeg α.1 σ v]
  · -- (3) Agreement with iterated cup-i products on `barComp22`
    intro X _ n r s t h α
    funext σ
    change surjEval n (4 * n - (r + s + t) + 1) (faceData n α.1 σ)
        (tableRed (r + s + t) (barComp22 r s t (tildeX r) (tildeX s) (tildeX t))) = _
    rw [tableRed_barComp22 r s t, surjEval_surjComp22 r s t n (4 * n - (r + s + t)) (faceData n α.1 σ)]
    by_cases hs : s ≤ n
    · by_cases ht : t ≤ n
      · simp only [hs, ht, and_self, ↓reduceIte, ↓reduceDIte]
        rw [cochainCast_cupI (by omega : (n + n - s) + (n + n - t) - r = 4 * n - (r + s + t))
          (cupI s n n α.1 α.1) (cupI t n n α.1 α.1) σ]
        have hs2 : 2 * n - s = n + n - s := by omega
        have ht2 : 2 * n - t = n + n - t := by omega
        rw [hs2, ht2]
        unfold cupIComb
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        split_ifs with hc
        · rcases hc with ⟨_, hA, hB⟩
          have hfA : faceData (n + n - s) (cupI s n n α.1 α.1) σ A =
              cupIComb s n n (faceData n α.1 σ) (faceData n α.1 σ) A := by
            simp only [faceData, hA, ↓reduceDIte]
            exact cupI_face_eq_cupIComb α.1 α.1 σ A hA
          have hfB : faceData (n + n - t) (cupI t n n α.1 α.1) σ B =
              cupIComb t n n (faceData n α.1 σ) (faceData n α.1 σ) B := by
            simp only [faceData, hB, ↓reduceDIte]
            exact cupI_face_eq_cupIComb α.1 α.1 σ B hB
          rw [hfA, hfB]; rfl
        · rfl
      · simp only [hs, ht, and_false, ↓reduceIte, ↓reduceDIte, Pi.zero_apply]
    · simp only [hs, false_and, ↓reduceIte, ↓reduceDIte, Pi.zero_apply]

end

end HopfInvariantOne.Impl.SteenrodSquares.Adem
