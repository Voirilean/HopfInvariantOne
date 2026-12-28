import HopfInvariantOne.Specs.SteenrodSquaresCartan
import HopfInvariantOne.Specs.SteenrodSquaresCartanComb

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

noncomputable section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

private lemma castSimplex_strictMono {m n : ℕ} (h : m = n) :
    StrictMono (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1))) :=
  fun a b hab => Fin.lt_def.mpr (Fin.lt_def.mp hab)

/-- Simplicial map induced by a strictly increasing map on vertices. -/
private def simplexOfMono {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) : C(StdSimplex m, StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.mkHom ⟨f, hf.monotone⟩)

/-- The canonical reparametrization of standard simplices along a degree equality. -/
private noncomputable def castSimplex {m n : ℕ} (h : m = n) :
    C(StdSimplex m, StdSimplex n) :=
  simplexOfMono (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1)))
    (castSimplex_strictMono h)

private lemma eqToHom_simplex_val {m n : ℕ} (h : m = n) (y : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom y : ℕ) = y.val := by
  subst h
  rfl

private lemma eqToHom_mk_eq_mkHom_finCongr {m n : ℕ} (h : m = n) :
    eqToHom (congrArg SimplexCategory.mk h) =
      SimplexCategory.mkHom
        ⟨fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1)),
          (castSimplex_strictMono h).monotone⟩ := by
  cases h
  rfl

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
  rw [ContinuousMap.comp_assoc, Functor.map_comp]
  rfl

private lemma simplexOfMono_comp {a b c : ℕ}
    (f : Fin (b + 1) → Fin (c + 1)) (hf : StrictMono f)
    (g : Fin (a + 1) → Fin (b + 1)) (hg : StrictMono g) :
    (simplexOfMono f hf).comp (simplexOfMono g hg) =
      simplexOfMono (fun k => f (g k)) (hf.comp hg) := by
  unfold simplexOfMono
  have hcomp : (SimplexCategory.mkHom ⟨g, hg.monotone⟩) ≫
      (SimplexCategory.mkHom ⟨f, hf.monotone⟩) =
      SimplexCategory.mkHom ⟨fun k => f (g k), (hf.comp hg).monotone⟩ := by
    ext x
    rfl
  have hct := comp_toTop_map (X := StdSimplex c)
      (ContinuousMap.id (StdSimplex c))
      (SimplexCategory.mkHom ⟨g, hg.monotone⟩)
      (SimplexCategory.mkHom ⟨f, hf.monotone⟩)
  simpa [hcomp] using hct

private lemma simplexOfMono_congr {m n : ℕ} {f g : Fin (m + 1) → Fin (n + 1)}
    (hf : StrictMono f) (hg : StrictMono g) (h : f = g) :
    simplexOfMono f hf = simplexOfMono g hg := by
  subst h
  rfl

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
    · intro j
      exact Finset.mem_map.mpr ⟨a j, Finset.orderEmbOfFin_mem A hA j, rfl⟩
    · exact w.strictMono.comp a.strictMono
  calc (faceOfSubset W hW).comp (faceOfSubset A hA)
      = simplexOfMono (fun k : Fin (p + 1) => w (a k))
          (w.strictMono.comp a.strictMono) := by
        rw [faceOfSubset_eq_simplexOfMono, faceOfSubset_eq_simplexOfMono,
          simplexOfMono_comp]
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
    · intro j
      exact Finset.mem_map.mpr ⟨a j, Finset.orderEmbOfFin_mem A hA j, rfl⟩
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
      have hne : (Fin.succAboveOrderEmb j) m ≠ j := Fin.succAbove_ne j m
      exact hne (a.injective heq)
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

private noncomputable def faceData {X : Type} [TopologicalSpace X] (r : ℕ)
    (φ : SingCochain X r) {N : ℕ} (σ : SingSimplex X N) :
    Finset (Fin (N + 1)) → ZMod 2 := by
  classical
  exact fun S => if hS : S.card = r + 1 then φ (σ.comp (faceOfSubset S hS)) else 0

private lemma faceData_cocycle {X : Type} [TopologicalSpace X] {r N : ℕ}
    (φ : SingCochain X r) (hφ : coboundary X r φ = 0) (σ : SingSimplex X N) :
    IsCocycleData r (N + 1) (faceData r φ σ) := by
  classical
  intro U hU
  have hτ : coboundary X r φ (σ.comp (faceOfSubset U hU)) = 0 := by
    rw [hφ]; rfl
  have hsum : (∑ j : Fin (r + 2),
      φ ((σ.comp (faceOfSubset U hU)).comp (faceMap j))) = 0 := by
    simpa [coboundary] using hτ
  rw [← hsum]
  symm
  refine Finset.sum_nbij (fun j : Fin (r + 2) => U.orderEmbOfFin hU j)
    (fun j _ => Finset.orderEmbOfFin_mem U hU j) ?_ ?_ ?_
  · intro j₁ _ j₂ _ heq
    exact (U.orderEmbOfFin hU).injective heq
  · intro x hx
    rw [Finset.mem_coe] at hx
    have hr : x ∈ Set.range (U.orderEmbOfFin hU) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hr with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
  · intro j _
    have hcard : (U.erase (U.orderEmbOfFin hU j)).card = r + 1 := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem U hU j), hU]; omega
    simp only [faceData, hcard, ↓reduceDIte]
    rw [ContinuousMap.comp_assoc, faceOfSubset_comp_faceMap]

private lemma faceData_restrict {X : Type} [TopologicalSpace X] {r m : ℕ}
    (φ : SingCochain X r) (σ : SingSimplex X (m + 1)) (v : Fin (m + 2)) :
    faceData r φ (σ.comp (faceMap v)) = restrictData v (faceData r φ σ) := by
  classical
  funext S
  unfold faceData restrictData
  by_cases hS : S.card = r + 1
  · have hS' : (S.map (Fin.succAboveOrderEmb v).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    simp only [hS, hS', ↓reduceDIte]
    rw [ContinuousMap.comp_assoc, faceMap_comp_faceOfSubset]
  · have hS' : (S.map (Fin.succAboveOrderEmb v).toEmbedding).card ≠ r + 1 := by
      rw [Finset.card_map]; exact hS
    simp only [hS, hS', ↓reduceDIte]


/-! ### Copied regularity machinery -/


/-- `(A, B)` is an `i`-regular pair on `Fin (n + 1)`. -/
private def IsRegular (i n : ℕ) (A B : Finset (Fin (n + 1))) : Prop :=
  ∃ s : Fin (i + 1) → Fin (n + 1), StrictMono s ∧
    cupIFirstSet i n s = A ∧ cupISecondSet i n s = B

private lemma mem_cupIFirstSet_of_mem_range {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (k : Fin (i + 1)) : s k ∈ cupIFirstSet i n s := by
  simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk0 : k.val = 0
  · left
    have hk : k = 0 := Fin.ext hk0
    subst hk; exact le_rfl
  · by_cases hkeven : Even k.val
    · right; left
      let j : Fin i := ⟨k.val - 1, by omega⟩
      refine ⟨j, ?_, ?_, ?_⟩
      · rcases hkeven with ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        show k.val - 1 = 2 * (m - 1) + 1
        omega
      · exact (hs.le_iff_le).mpr (by show k.val - 1 ≤ k.val; omega)
      · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val - 1 + 1; omega)
    · have hkodd : Odd k.val := Nat.not_even_iff_odd.mp hkeven
      by_cases hklast : k.val = i
      · right; right
        have hk : k = Fin.last i := Fin.ext hklast
        subst hk
        exact ⟨hkodd, le_rfl⟩
      · right; left
        let j : Fin i := ⟨k.val, by omega⟩
        refine ⟨j, hkodd, ?_, ?_⟩
        · exact (hs.le_iff_le).mpr (le_refl k.val)
        · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val + 1; omega)

private lemma mem_cupISecondSet_of_mem_range {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (k : Fin (i + 1)) : s k ∈ cupISecondSet i n s := by
  simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hkeven : Even k.val
  · by_cases hklast : k.val = i
    · right
      have hk : k = Fin.last i := Fin.ext hklast
      subst hk
      exact ⟨hkeven, le_rfl⟩
    · left
      let j : Fin i := ⟨k.val, by omega⟩
      refine ⟨j, hkeven, ?_, ?_⟩
      · exact (hs.le_iff_le).mpr (le_refl k.val)
      · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val + 1; omega)
  · have hkodd : Odd k.val := Nat.not_even_iff_odd.mp hkeven
    have hkpos : 0 < k.val := by
      rcases hkodd with ⟨m, hm⟩; omega
    left
    let j : Fin i := ⟨k.val - 1, by omega⟩
    refine ⟨j, ?_, ?_, ?_⟩
    · rcases hkodd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      show k.val - 1 = m + m
      omega
    · exact (hs.le_iff_le).mpr (by show k.val - 1 ≤ k.val; omega)
    · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val - 1 + 1; omega)

private lemma cupIFirstSet_inter_secondSet {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) :
    cupIFirstSet i n s ∩ cupISecondSet i n s = Finset.univ.image s := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hA, hB⟩
    simp only [cupIFirstSet, cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    rcases hA with hle0 | ⟨j₁, hj₁, h1l, h1r⟩ | ⟨hi_odd, hge_last⟩
    · rcases hB with ⟨j₂, _, h2l, _⟩ | ⟨_, hge2⟩
      · have h0le : s 0 ≤ s j₂.castSucc := hs.monotone (Fin.zero_le _)
        have hxeq : x = s 0 := le_antisymm hle0 (le_trans h0le h2l)
        exact ⟨0, hxeq.symm⟩
      · have h0le : s 0 ≤ s (Fin.last i) := hs.monotone (Fin.zero_le _)
        have hxeq : x = s 0 := le_antisymm hle0 (le_trans h0le hge2)
        exact ⟨0, hxeq.symm⟩
    · rcases hB with ⟨j₂, hj₂, h2l, h2r⟩ | ⟨hi_even, hge2⟩
      · have hjne : j₁.val ≠ j₂.val := by
          intro h
          rw [h] at hj₁
          exact Nat.not_even_iff_odd.mpr hj₁ hj₂
        by_cases hlt : j₁.val < j₂.val
        · have hle : j₁.succ ≤ j₂.castSucc := by show j₁.val + 1 ≤ j₂.val; omega
          have hxeq : x = s j₁.succ := le_antisymm h1r (le_trans (hs.monotone hle) h2l)
          exact ⟨j₁.succ, hxeq.symm⟩
        · have hle : j₂.succ ≤ j₁.castSucc := by show j₂.val + 1 ≤ j₁.val; omega
          have hxeq : x = s j₂.succ := le_antisymm h2r (le_trans (hs.monotone hle) h1l)
          exact ⟨j₂.succ, hxeq.symm⟩
      · have hle : j₁.succ ≤ Fin.last i := Fin.le_last _
        have hxeq : x = s (Fin.last i) := le_antisymm (le_trans h1r (hs.monotone hle)) hge2
        exact ⟨Fin.last i, hxeq.symm⟩
    · rcases hB with ⟨j₂, _, _, h2r⟩ | ⟨hi_even, _⟩
      · have hle : j₂.succ ≤ Fin.last i := Fin.le_last _
        have hxeq : x = s (Fin.last i) := le_antisymm (le_trans h2r (hs.monotone hle)) hge_last
        exact ⟨Fin.last i, hxeq.symm⟩
      · exact False.elim (Nat.not_even_iff_odd.mpr hi_odd hi_even)
  · rintro ⟨k, rfl⟩
    exact ⟨mem_cupIFirstSet_of_mem_range hs k, mem_cupISecondSet_of_mem_range hs k⟩

private lemma cupIFirstSet_union_secondSet {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (_hs : StrictMono s) :
    cupIFirstSet i n s ∪ cupISecondSet i n s = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases h0 : x ≤ s 0
  · left
    simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl h0
  · by_cases hlast : s (Fin.last i) ≤ x
    · rcases Nat.even_or_odd i with heven | hodd
      · right
        simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨heven, hlast⟩
      · left
        simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨hodd, hlast⟩)
    · push_neg at h0 hlast
      let S := Finset.univ.filter (fun k : Fin (i + 1) => s k ≤ x)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h0⟩⟩
      let k := S.max' hSne
      have hk_le : s k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hk_lt_i : k.val < i := by
        by_contra hge
        have hkeq : k = Fin.last i := Fin.ext (by
          rw [Fin.val_last]
          have hlt := k.isLt
          omega)
        rw [hkeq] at hk_le
        exact not_le_of_gt hlast hk_le
      let j : Fin i := ⟨k.val, hk_lt_i⟩
      have hj_cast : j.castSucc = k := Fin.ext rfl
      have hlt_succ : x ≤ s j.succ := by
        by_contra hgt
        push_neg at hgt
        have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
        have hmax : j.succ ≤ k := Finset.le_max' S j.succ hmem
        have hmax' : k.val + 1 ≤ k.val := hmax
        omega
      rcases Nat.even_or_odd j.val with heven | hodd
      · right
        simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨j, heven, by rw [hj_cast]; exact hk_le, hlt_succ⟩
      · left
        simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl ⟨j, hodd, by rw [hj_cast]; exact hk_le, hlt_succ⟩)

private lemma rank_image_eq {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (x : Fin (n + 1)) :
    ((Finset.univ.image s).filter (· < x)).card =
      (Finset.univ.filter (fun k : Fin (i + 1) => s k < x)).card := by
  symm
  refine Finset.card_bij (fun k _ => s k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hk.2⟩
  · intro k₁ _ k₂ _ h; exact hs.injective h
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_image] at hy
    rcases hy.1 with ⟨k, _, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hy.2⟩, rfl⟩

private lemma mem_cupIFirstSet_iff_even_rank {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) {x : Fin (n + 1)} (hx : x ∉ Finset.univ.image s) :
    x ∈ cupIFirstSet i n s ↔ Even (((Finset.univ.image s).filter (· < x)).card) := by
  rw [rank_image_eq hs x]
  by_cases h0 : x < s 0
  · have hfilt : Finset.univ.filter (fun k : Fin (i + 1) => s k < x) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      have h0le : s 0 ≤ s k := hs.monotone (Fin.zero_le k)
      exact not_lt_of_ge (le_trans h0.le h0le)
    rw [hfilt, Finset.card_empty]
    simp only [Even.zero, iff_true, cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl h0.le
  · have h0' : s 0 < x := lt_of_le_of_ne (not_lt.mp h0)
      (fun heq => hx (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, heq⟩))
    by_cases hlast : s (Fin.last i) < x
    · have hfilt : Finset.univ.filter (fun k : Fin (i + 1) => s k < x) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_of_le_of_lt (hs.monotone (Fin.le_last k)) hlast
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      have hiff_even : Even (i + 1) ↔ Odd i := Nat.even_add_one.trans Nat.not_even_iff_odd
      rw [hiff_even]
      simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hle0 | ⟨j, _, _, hjr⟩ | ⟨hodd, _⟩)
        · exact absurd hle0 (not_le_of_gt h0')
        · exact absurd (le_trans hjr (hs.monotone (Fin.le_last _))) (not_le_of_gt hlast)
        · exact hodd
      · intro hodd
        exact Or.inr (Or.inr ⟨hodd, hlast.le⟩)
    · have hlast' : x < s (Fin.last i) :=
        lt_of_le_of_ne (not_lt.mp hlast)
          (fun heq => hx (Finset.mem_image.mpr ⟨Fin.last i, Finset.mem_univ _, heq.symm⟩))
      let S := Finset.univ.filter (fun k : Fin (i + 1) => s k < x)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩⟩
      let k := S.max' hSne
      have hk_lt : s k < x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hk_lt_i : k.val < i := by
        by_contra hge
        have hkeq : k = Fin.last i := Fin.ext (by
          rw [Fin.val_last]
          have hlt := k.isLt
          omega)
        rw [hkeq] at hk_lt
        exact not_lt_of_gt hlast' hk_lt
      let j : Fin i := ⟨k.val, hk_lt_i⟩
      have hj_cast : j.castSucc = k := Fin.ext rfl
      have hlt_succ : x < s j.succ := by
        by_contra hge
        have hle := not_lt.mp hge
        have hlt' : s j.succ < x :=
          lt_of_le_of_ne hle (fun heq => hx (Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, heq⟩))
        have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
        have hmax : j.succ ≤ k := Finset.le_max' S j.succ hmem
        have hmax' : k.val + 1 ≤ k.val := hmax
        omega
      have hcard : S.card = j.val + 1 := by
        have hSeq : S = Finset.univ.filter (fun m : Fin (i + 1) => m.val < j.val + 1) := by
          ext m
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hm
            have hle := Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            show m.val < k.val + 1
            have : m.val ≤ k.val := hle
            omega
          · intro hm
            have hm' : m.val < k.val + 1 := hm
            have hle : m ≤ k := Nat.le_of_lt_succ hm'
            exact lt_of_le_of_lt (hs.monotone hle) hk_lt
        rw [hSeq]
        trans (Finset.range (j.val + 1)).card
        · refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_filter] at hm
            exact Finset.mem_range.mpr hm.2
          · intro m₁ _ m₂ _ h; exact Fin.ext h
          · intro a ha
            rw [Finset.mem_range] at ha
            exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
        · exact Finset.card_range _
      change x ∈ cupIFirstSet i n s ↔ Even S.card
      rw [hcard]
      have hiff_even : Even (j.val + 1) ↔ Odd j.val := Nat.even_add_one.trans Nat.not_even_iff_odd
      rw [hiff_even]
      simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hle0 | ⟨j', hj'odd, hj'l, hj'r⟩ | ⟨_, hge_last⟩)
        · exact absurd hle0 (not_le_of_gt h0')
        · have hjeq : j' = j := by
            ext
            have h1 : j'.castSucc < j.succ := hs.lt_iff_lt.mp (lt_of_le_of_lt hj'l hlt_succ)
            have h2 : j.castSucc < j'.succ := hs.lt_iff_lt.mp (lt_of_lt_of_le (by rw [hj_cast]; exact hk_lt) hj'r)
            show j'.val = j.val
            have h1' : j'.val < j.val + 1 := h1
            have h2' : j.val < j'.val + 1 := h2
            omega
          subst hjeq
          exact hj'odd
        · exact absurd hge_last (not_le_of_gt hlast')
      · intro hodd
        exact Or.inr (Or.inl ⟨j, hodd, by rw [hj_cast]; exact hk_lt.le, hlt_succ.le⟩)

/-- Purely set-theoretic characterization of `IsRegular i n A B`. -/
private lemma isRegular_iff (i n : ℕ) (A B : Finset (Fin (n + 1))) :
    IsRegular i n A B ↔
      A ∪ B = Finset.univ ∧ (A ∩ B).card = i + 1 ∧
      ∀ x : Fin (n + 1), x ∉ A ∩ B →
        (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card)) := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    refine ⟨cupIFirstSet_union_secondSet hs, ?_, ?_⟩
    · rw [cupIFirstSet_inter_secondSet hs, Finset.card_image_of_injective _ hs.injective,
        Finset.card_univ, Fintype.card_fin]
    · intro x hx
      rw [cupIFirstSet_inter_secondSet hs] at hx ⊢
      exact mem_cupIFirstSet_iff_even_rank hs hx
  · rintro ⟨hun, hcard, hpar⟩
    let s : Fin (i + 1) → Fin (n + 1) := (A ∩ B).orderEmbOfFin hcard
    have hs : StrictMono s := ((A ∩ B).orderEmbOfFin hcard).strictMono
    have himg : Finset.univ.image s = A ∩ B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr : x ∈ Set.range ((A ∩ B).orderEmbOfFin hcard) ↔ x ∈ A ∩ B := by
        rw [Finset.range_orderEmbOfFin]; rfl
      exact hr
    refine ⟨s, hs, ?_, ?_⟩
    · ext x
      by_cases hx : x ∈ A ∩ B
      · have hx' : x ∈ Finset.univ.image s := himg.symm ▸ hx
        rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        simp [mem_cupIFirstSet_of_mem_range hs k, (Finset.mem_inter.mp hx).1]
      · have hx' : x ∉ Finset.univ.image s := fun h => hx (himg ▸ h)
        rw [mem_cupIFirstSet_iff_even_rank hs hx', himg, ← hpar x hx]
    · ext x
      by_cases hx : x ∈ A ∩ B
      · have hx' : x ∈ Finset.univ.image s := himg.symm ▸ hx
        rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        simp [mem_cupISecondSet_of_mem_range hs k, (Finset.mem_inter.mp hx).2]
      · have hx' : x ∉ Finset.univ.image s := fun h => hx (himg ▸ h)
        have hnotA : x ∈ cupISecondSet i n s ↔ x ∉ cupIFirstSet i n s := by
          constructor
          · intro hB hA
            have hint : x ∈ cupIFirstSet i n s ∩ cupISecondSet i n s :=
              Finset.mem_inter.mpr ⟨hA, hB⟩
            rw [cupIFirstSet_inter_secondSet hs] at hint
            exact hx' hint
          · intro hnotA
            have hun' : x ∈ cupIFirstSet i n s ∪ cupISecondSet i n s := by
              rw [cupIFirstSet_union_secondSet hs]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hun').resolve_left hnotA
        have hnotA2 : x ∈ B ↔ x ∉ A := by
          constructor
          · intro hB hA; exact hx (Finset.mem_inter.mpr ⟨hA, hB⟩)
          · intro hnotA
            have hun' : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hun').resolve_left hnotA
        rw [hnotA, hnotA2, mem_cupIFirstSet_iff_even_rank hs hx', himg, ← hpar x hx]

/-- Uniqueness of the strictly increasing tuple `s` witnessing `IsRegular i n A B`. -/
private lemma regular_tuple_unique {i n : ℕ} {s₁ s₂ : Fin (i + 1) → Fin (n + 1)}
    (hs₁ : StrictMono s₁) (hs₂ : StrictMono s₂)
    (hA : cupIFirstSet i n s₁ = cupIFirstSet i n s₂)
    (hB : cupISecondSet i n s₁ = cupISecondSet i n s₂) :
    s₁ = s₂ := by
  have himg : Finset.univ.image s₁ = Finset.univ.image s₂ := by
    rw [← cupIFirstSet_inter_secondSet hs₁, ← cupIFirstSet_inter_secondSet hs₂, hA, hB]
  have hcard : (Finset.univ.image s₁).card = i + 1 := by
    rw [Finset.card_image_of_injective _ hs₁.injective, Finset.card_univ, Fintype.card_fin]
  have h1 : s₁ = ⇑((Finset.univ.image s₁).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hs₁
  have h2 : s₂ = ⇑((Finset.univ.image s₁).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun k => by rw [himg]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hs₂
  exact h1.trans h2.symm

/-! ### Pair-indexed representation of `cupI`, `δ(cupI)`, and `cupI (δφ) ψ` -/

private noncomputable def evalPair {X : Type} [TopologicalSpace X] {p q n : ℕ}
    (σ : SingSimplex X n) (φ : SingCochain X p) (ψ : SingCochain X q)
    (P : Finset (Fin (n + 1)) × Finset (Fin (n + 1))) : ZMod 2 :=
  if hA : P.1.card = p + 1 then
    if hB : P.2.card = q + 1 then
      φ (σ.comp (faceOfSubset P.1 hA)) * ψ (σ.comp (faceOfSubset P.2 hB))
    else 0
  else 0

private lemma cupI_eq_sum_pairs {X : Type} [TopologicalSpace X] (i p q : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X (p + q - i)) :
    cupI i p q φ ψ σ =
      ∑ P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)),
        (if IsRegular i (p + q - i) P.1 P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
  change cupICochain i p q φ ψ σ = _
  unfold cupICochain
  have hL :
      (∑ s : Fin (i + 1) → Fin (p + q - i + 1),
        if hs : StrictMono s then
          if hA : (cupIFirstSet i (p + q - i) s).card = p + 1 then
            if hB : (cupISecondSet i (p + q - i) s).card = q + 1 then
              φ (σ.comp (faceOfSubset (cupIFirstSet i (p + q - i) s) hA)) *
                ψ (σ.comp (faceOfSubset (cupISecondSet i (p + q - i) s) hB))
            else 0
          else 0
        else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (i + 1) → Fin (p + q - i + 1) => StrictMono s),
        evalPair σ φ ψ (cupIFirstSet i (p + q - i) s, cupISecondSet i (p + q - i) s) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun s : Fin (i + 1) → Fin (p + q - i + 1) => StrictMono s) Finset.univ)]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      simp only [hs.2, ↓reduceDIte, evalPair]
    · intro s _ hns
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hns
      simp [hns]
  have hR :
      (∑ P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)),
        (if IsRegular i (p + q - i) P.1 P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P) =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)) =>
          IsRegular i (p + q - i) P.1 P.2),
        evalPair σ φ ψ P := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : IsRegular i (p + q - i) P.1 P.2 <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_nbij
    (fun s => (cupIFirstSet i (p + q - i) s, cupISecondSet i (p + q - i) s))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ _, s, hs.2, rfl, rfl⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    rcases Prod.mk.inj heq with ⟨hA, hB⟩
    exact regular_tuple_unique hs₁.2 hs₂.2 hA hB
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    rcases hP.2 with ⟨s, hs, hA, hB⟩
    exact ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩), Prod.ext hA hB⟩

private lemma cochainCast_cupI_eq_sum_pairs {X : Type} [TopologicalSpace X]
    {i p q N : ℕ} (h : p + q - i = N)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X N) :
    cochainCast h (cupI i p q φ ψ) σ =
      ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        (if IsRegular i N P.1 P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
  subst h
  simp only [cochainCast, LinearEquiv.refl_apply]
  exact cupI_eq_sum_pairs i p q φ ψ σ


/-! ### Reindexing `IsRegularPair` and `cupIComb` along order embeddings -/

private def valOrderEmb {m n : ℕ} (h : m ≤ n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i : Fin m => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n))
    (fun a b hab => Fin.lt_def.mpr (Fin.lt_def.mp hab))

private lemma mem_map_orderEmb_iff {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (S : Finset (Fin (d + 1))) (y : Fin (d + 1)) :
    e.toEmbedding y ∈ S.map e.toEmbedding ↔ y ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨z, hz, heq⟩
    have hzy : z = y := e.toEmbedding.injective heq
    subst hzy
    exact hz
  · intro h
    exact Finset.mem_map.mpr ⟨y, h, rfl⟩

private lemma card_filter_map_lt {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (S : Finset (Fin (d + 1))) (y : Fin (d + 1)) :
    ((S.map e.toEmbedding).filter (· < e.toEmbedding y)).card = (S.filter (· < y)).card := by
  symm
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_map.mpr ⟨z, hz.1, rfl⟩, e.strictMono hz.2⟩
  · intro z₁ _ z₂ _ heq
    exact e.injective heq
  · intro x hx
    rw [Finset.mem_filter] at hx
    rcases Finset.mem_map.mp hx.1 with ⟨z, hzS, rfl⟩
    have hzy : z < y := e.lt_iff_lt.mp hx.2
    exact ⟨z, Finset.mem_filter.mpr ⟨hzS, hzy⟩, rfl⟩

private lemma isRegularPair_map_iff {d N i : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (W A B : Finset (Fin (d + 1))) :
    IsRegularPair i (W.map e.toEmbedding) (A.map e.toEmbedding) (B.map e.toEmbedding) ↔
      IsRegularPair i W A B := by
  constructor
  · rintro ⟨hun, hint, hpar⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.map_injective e.toEmbedding
      rw [Finset.map_union]
      exact hun
    · rw [← Finset.map_inter] at hint
      simpa using hint
    · intro x hxW hxAB
      have hxW' : e.toEmbedding x ∈ W.map e.toEmbedding :=
        Finset.mem_map.mpr ⟨x, hxW, rfl⟩
      have hxAB' : e.toEmbedding x ∉ A.map e.toEmbedding ∩ B.map e.toEmbedding := by
        rw [← Finset.map_inter]
        rw [mem_map_orderEmb_iff e (A ∩ B) x]
        exact hxAB
      have h := hpar (e.toEmbedding x) hxW' hxAB'
      rw [← Finset.map_inter, mem_map_orderEmb_iff e A x,
        card_filter_map_lt e (A ∩ B) x] at h
      exact h
  · rintro ⟨hun, hint, hpar⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.map_union, hun]
    · rw [← Finset.map_inter, Finset.card_map, hint]
    · intro y hyW hyAB
      rcases Finset.mem_map.mp hyW with ⟨x, hxW, rfl⟩
      have hxAB : x ∉ A ∩ B := by
        intro h
        apply hyAB
        rw [← Finset.map_inter]
        exact Finset.mem_map.mpr ⟨x, h, rfl⟩
      have h := hpar x hxW hxAB
      rw [← Finset.map_inter, mem_map_orderEmb_iff e A x,
        card_filter_map_lt e (A ∩ B) x]
      exact h

private lemma isRegularPair_map_univ_iff {d N i : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (he : Finset.univ.map e.toEmbedding = Finset.univ)
    (A B : Finset (Fin (d + 1))) :
    IsRegularPair i Finset.univ (A.map e.toEmbedding) (B.map e.toEmbedding) ↔
      IsRegularPair i Finset.univ A B := by
  have h := isRegularPair_map_iff (i := i) e Finset.univ A B
  rwa [he] at h

private lemma cupIComb_map_orderEmb {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (he : ∀ y : Fin (N + 1), ∃ x : Fin (d + 1), e x = y)
    (i r s : ℕ) (f g : Finset (Fin (N + 1)) → ZMod 2) :
    cupIComb i r s (fun S : Finset (Fin (d + 1)) => f (S.map e.toEmbedding))
        (fun S : Finset (Fin (d + 1)) => g (S.map e.toEmbedding)) Finset.univ
      = cupIComb i r s f g Finset.univ := by
  classical
  have hmap_univ : Finset.univ.map e.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact he y
  have hinj : Function.Injective (fun A : Finset (Fin (d + 1)) => A.map e.toEmbedding) :=
    fun A₁ A₂ h => Finset.map_injective e.toEmbedding h
  have hsurj : ∀ T : Finset (Fin (N + 1)), ∃ S : Finset (Fin (d + 1)),
      S.map e.toEmbedding = T := by
    intro T
    refine ⟨Finset.univ.filter (fun x : Fin (d + 1) => e x ∈ T), ?_⟩
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      rcases he y with ⟨x, hx⟩
      subst hx
      exact Finset.mem_map.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  unfold cupIComb
  have houter : (∑ A : Finset (Fin (d + 1)),
        ∑ B : Finset (Fin (d + 1)),
          if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
          then f (A.map e.toEmbedding) * g (B.map e.toEmbedding) else 0)
      = ∑ A : Finset (Fin (N + 1)),
        ∑ B : Finset (Fin (N + 1)),
          if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
          then f A * g B else 0 := by
    refine Finset.sum_nbij (s := Finset.univ) (t := Finset.univ)
      (f := fun A : Finset (Fin (d + 1)) =>
        ∑ B : Finset (Fin (d + 1)),
          if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
          then f (A.map e.toEmbedding) * g (B.map e.toEmbedding) else 0)
      (g := fun A : Finset (Fin (N + 1)) =>
        ∑ B : Finset (Fin (N + 1)),
          if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
          then f A * g B else 0)
      (i := fun A : Finset (Fin (d + 1)) => A.map e.toEmbedding)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro A₁ _ A₂ _ h
      exact hinj h
    · intro T _
      rcases hsurj T with ⟨S, rfl⟩
      exact ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro A _
      refine Finset.sum_nbij (s := Finset.univ) (t := Finset.univ)
        (f := fun B : Finset (Fin (d + 1)) =>
          if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
          then f (A.map e.toEmbedding) * g (B.map e.toEmbedding) else 0)
        (g := fun B : Finset (Fin (N + 1)) =>
          if IsRegularPair i Finset.univ (A.map e.toEmbedding) B ∧
            (A.map e.toEmbedding).card = r + 1 ∧ B.card = s + 1
          then f (A.map e.toEmbedding) * g B else 0)
        (i := fun B : Finset (Fin (d + 1)) => B.map e.toEmbedding)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro B₁ _ B₂ _ h
        exact hinj h
      · intro T _
        rcases hsurj T with ⟨S, rfl⟩
        exact ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro B _
        simp only [isRegularPair_map_univ_iff (i := i) e hmap_univ A B,
          Finset.card_map]
  exact houter

private lemma isRegularPair_univ_iff_isRegular {i n : ℕ} (A B : Finset (Fin (n + 1))) :
    IsRegularPair i Finset.univ A B ↔ IsRegular i n A B := by
  rw [isRegular_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx => h3 x (Finset.mem_univ x) hx⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x _ hx => h3 x hx⟩

private lemma isRegularPair_subset_left {i n : ℕ} {W A B : Finset (Fin n)}
    (h : IsRegularPair i W A B) : A ⊆ W := by
  intro x hx
  rw [← h.1]
  exact Finset.mem_union_left _ hx

private lemma isRegularPair_subset_right {i n : ℕ} {W A B : Finset (Fin n)}
    (h : IsRegularPair i W A B) : B ⊆ W := by
  intro x hx
  rw [← h.1]
  exact Finset.mem_union_right _ hx

private lemma map_univ_orderEmbOfFin {N d : ℕ} (W : Finset (Fin (N + 1)))
    (hW : W.card = d + 1) :
    Finset.univ.map (W.orderEmbOfFin hW).toEmbedding = W := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact Finset.orderEmbOfFin_mem W hW y
  · intro hx
    have hr : x ∈ Set.range (W.orderEmbOfFin hW) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hr with ⟨y, hy⟩
    exact ⟨y, hy⟩

private lemma cupIComb_map_orderEmb_face {d N : ℕ} (w : Fin (d + 1) ↪o Fin (N + 1))
    (W : Finset (Fin (N + 1))) (hW : Finset.univ.map w.toEmbedding = W)
    (i r s : ℕ) (f g : Finset (Fin (N + 1)) → ZMod 2) :
    cupIComb i r s f g W =
      cupIComb i r s (fun A : Finset (Fin (d + 1)) => f (A.map w.toEmbedding))
        (fun B : Finset (Fin (d + 1)) => g (B.map w.toEmbedding)) Finset.univ := by
  classical
  have hrange : ∀ x : Fin (N + 1), x ∈ W ↔ ∃ y : Fin (d + 1), w y = x := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ Finset.univ.map w.toEmbedding := by rw [hW]; exact hx
      rcases Finset.mem_map.mp hx' with ⟨y, _, hy⟩
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      rw [← hW]
      exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩
  have hmem_pow : ∀ S : Finset (Fin (d + 1)), S.map w.toEmbedding ∈ W.powerset := by
    intro S
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact (hrange (w y)).mpr ⟨y, rfl⟩
  have hsurj : ∀ A ∈ W.powerset, ∃ S : Finset (Fin (d + 1)),
      S.map w.toEmbedding = A := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    refine ⟨Finset.univ.filter (fun y : Fin (d + 1) => w y ∈ A), ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp hy).2
    · intro hxA
      rcases (hrange x).mp (hA hxA) with ⟨y, hy⟩
      subst hy
      exact Finset.mem_map.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
  unfold cupIComb
  have houter_restrict :
      (∑ A' : Finset (Fin (N + 1)),
        ∑ B' : Finset (Fin (N + 1)),
          if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
          then f A' * g B' else 0)
      = ∑ A' ∈ W.powerset,
        ∑ B' : Finset (Fin (N + 1)),
          if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
          then f A' * g B' else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro A' _ hA'
    refine Finset.sum_eq_zero ?_
    intro B' _
    have hnot : ¬ IsRegularPair i W A' B' := by
      intro hreg
      exact hA' (by rw [Finset.mem_powerset]; exact isRegularPair_subset_left hreg)
    simp [hnot]
  rw [houter_restrict]
  have hinner_restrict : ∀ A' ∈ W.powerset,
      (∑ B' : Finset (Fin (N + 1)),
        if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
        then f A' * g B' else 0)
      = ∑ B' ∈ W.powerset,
        if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
        then f A' * g B' else 0 := by
    intro A' _
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro B' _ hB'
    have hnot : ¬ IsRegularPair i W A' B' := by
      intro hreg
      exact hB' (by rw [Finset.mem_powerset]; exact isRegularPair_subset_right hreg)
    simp [hnot]
  rw [Finset.sum_congr rfl hinner_restrict]
  symm
  refine Finset.sum_nbij (s := Finset.univ) (t := W.powerset)
    (f := fun A : Finset (Fin (d + 1)) =>
      ∑ B : Finset (Fin (d + 1)),
        if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
        then f (A.map w.toEmbedding) * g (B.map w.toEmbedding) else 0)
    (g := fun A' : Finset (Fin (N + 1)) =>
      ∑ B' ∈ W.powerset,
        if IsRegularPair i W A' B' ∧ A'.card = r + 1 ∧ B'.card = s + 1
        then f A' * g B' else 0)
    (i := fun A : Finset (Fin (d + 1)) => A.map w.toEmbedding)
    (fun A _ => hmem_pow A) ?_ ?_ ?_
  · intro A₁ _ A₂ _ h
    exact Finset.map_injective w.toEmbedding h
  · intro A' hA'
    rcases hsurj A' hA' with ⟨S, hS⟩
    exact ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), hS⟩
  · intro A _
    refine Finset.sum_nbij (s := Finset.univ) (t := W.powerset)
      (f := fun B : Finset (Fin (d + 1)) =>
        if IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1
        then f (A.map w.toEmbedding) * g (B.map w.toEmbedding) else 0)
      (g := fun B' : Finset (Fin (N + 1)) =>
        if IsRegularPair i W (A.map w.toEmbedding) B' ∧
          (A.map w.toEmbedding).card = r + 1 ∧ B'.card = s + 1
        then f (A.map w.toEmbedding) * g B' else 0)
      (i := fun B : Finset (Fin (d + 1)) => B.map w.toEmbedding)
      (fun B _ => hmem_pow B) ?_ ?_ ?_
    · intro B₁ _ B₂ _ h
      exact Finset.map_injective w.toEmbedding h
    · intro B' hB'
      rcases hsurj B' hB' with ⟨S, hS⟩
      exact ⟨S, Finset.mem_coe.mpr (Finset.mem_univ _), hS⟩
    · intro B _
      have hreg_iff : IsRegularPair i W (A.map w.toEmbedding) (B.map w.toEmbedding) ↔
          IsRegularPair i Finset.univ A B := by
        rw [← hW]
        exact isRegularPair_map_iff (i := i) w Finset.univ A B
      simp only [hreg_iff, Finset.card_map]

private lemma cupI_face_eq_cupIComb {X : Type} [TopologicalSpace X] {N i r s : ℕ}
    (φ : SingCochain X r) (ψ : SingCochain X s)
    (σ : SingSimplex X N) (W : Finset (Fin (N + 1)))
    (hW : W.card = r + s - i + 1) :
    cupI i r s φ ψ (σ.comp (faceOfSubset W hW)) =
      cupIComb i r s (faceData r φ σ) (faceData s ψ σ) W := by
  classical
  let w := W.orderEmbOfFin hW
  have hw_map : Finset.univ.map w.toEmbedding = W := by
    exact map_univ_orderEmbOfFin W hW
  rw [cupIComb_map_orderEmb_face w W hw_map i r s (faceData r φ σ) (faceData s ψ σ)]
  rw [cupI_eq_sum_pairs i r s φ ψ (σ.comp (faceOfSubset W hW))]
  rw [Fintype.sum_prod_type]
  -- goal: sum over A then B of indicator*evalPair = sum over A then B of if cond ...
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  by_cases hreg : IsRegular i (r + s - i) A B
  · rw [if_pos hreg, one_mul]
    by_cases hA : A.card = r + 1
    · by_cases hB : B.card = s + 1
      · have hA' : (A.map w.toEmbedding).card = r + 1 := by
          rw [Finset.card_map, hA]
        have hB' : (B.map w.toEmbedding).card = s + 1 := by
          rw [Finset.card_map, hB]
        have hcompA : (faceOfSubset W hW).comp (faceOfSubset A hA) =
            faceOfSubset (A.map w.toEmbedding) hA' := by
          simpa [w] using faceOfSubset_comp_faceOfSubset W hW A hA
        have hcompB : (faceOfSubset W hW).comp (faceOfSubset B hB) =
            faceOfSubset (B.map w.toEmbedding) hB' := by
          simpa [w] using faceOfSubset_comp_faceOfSubset W hW B hB
        have hreg' : IsRegularPair i Finset.univ A B :=
          isRegularPair_univ_iff_isRegular A B |>.mpr hreg
        have hfdA : faceData r φ σ (A.map w.toEmbedding) =
            φ (σ.comp (faceOfSubset (A.map w.toEmbedding) hA')) := by
          simp only [faceData, hA', ↓reduceDIte]
        have hfdB : faceData s ψ σ (B.map w.toEmbedding) =
            ψ (σ.comp (faceOfSubset (B.map w.toEmbedding) hB')) := by
          simp only [faceData, hB', ↓reduceDIte]
        have hcond : IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1 :=
          ⟨hreg', hA, hB⟩
        rw [if_pos hcond]
        dsimp only
        rw [hfdA, hfdB]
        simp only [evalPair, hA, hB, ↓reduceDIte]
        rw [← hcompA, ← hcompB, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      · have hB' : (B.map w.toEmbedding).card ≠ s + 1 := by
          rw [Finset.card_map]; exact hB
        have hcond : ¬ (IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1) :=
          fun h => hB h.2.2
        rw [if_neg hcond]
        simp [evalPair, hA, hB, faceData, hB']
    · have hA' : (A.map w.toEmbedding).card ≠ r + 1 := by
        rw [Finset.card_map]; exact hA
      have hcond : ¬ (IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1) :=
        fun h => hA h.2.1
      rw [if_neg hcond]
      simp [evalPair, hA, faceData, hA']
  · have hreg' : ¬ IsRegularPair i Finset.univ A B :=
      fun h => hreg (isRegularPair_univ_iff_isRegular A B |>.mp h)
    have hcond : ¬ (IsRegularPair i Finset.univ A B ∧ A.card = r + 1 ∧ B.card = s + 1) :=
      fun h => hreg' h.1
    rw [if_neg hreg, if_neg hcond]
    simp

private def valEmb {m n : ℕ} (h : m = n) : Fin (m + 1) ↪o Fin (n + 1) :=
  valOrderEmb (by omega : m + 1 ≤ n + 1)

private lemma valEmb_apply {m n : ℕ} (h : m = n) (i : Fin (m + 1)) :
    (valEmb h i).val = i.val := rfl

private lemma valEmb_surj {m n : ℕ} (h : m = n) :
    ∀ y : Fin (n + 1), ∃ x : Fin (m + 1), valEmb h x = y := by
  intro y
  refine ⟨⟨y.val, by omega⟩, ?_⟩
  apply Fin.ext
  rfl

private lemma castSimplex_eq_valEmb {m n : ℕ} (h : m = n) :
    castSimplex h = simplexOfMono (valEmb h) (valEmb h).strictMono := by
  unfold castSimplex valEmb valOrderEmb simplexOfMono
  rfl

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
    · intro k
      exact Finset.mem_map.mpr ⟨a k, Finset.orderEmbOfFin_mem A hA k, rfl⟩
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
  · have hS' : (S.map (valEmb h).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    simp only [faceData, hS, hS', ↓reduceDIte]
    rw [ContinuousMap.comp_assoc, castSimplex_comp_faceOfSubset h S hS]
  · have hS' : (S.map (valEmb h).toEmbedding).card ≠ r + 1 := by
      rw [Finset.card_map]; exact hS
    simp only [faceData, hS, hS', ↓reduceDIte]

private lemma simplexOfMono_id_eq_id {d : ℕ} :
    simplexOfMono (id : Fin (d + 1) → Fin (d + 1)) strictMono_id =
      ContinuousMap.id (StdSimplex d) := by
  unfold simplexOfMono
  have hid : SimplexCategory.mkHom (⟨id, strictMono_id.monotone⟩ : Fin (d + 1) →o Fin (d + 1)) =
      CategoryStruct.id (SimplexCategory.mk d) := by
    ext x
    rfl
  rw [hid]
  have hmap : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk d)) =
      (𝟙 (SimplexCategory.toTop.obj (SimplexCategory.mk d))) :=
    CategoryTheory.Functor.map_id SimplexCategory.toTop (SimplexCategory.mk d)
  rw [hmap]
  rfl

private lemma faceOfSubset_univ_eq_id {d : ℕ}
    (h : (Finset.univ : Finset (Fin (d + 1))).card = d + 1) :
    faceOfSubset (Finset.univ : Finset (Fin (d + 1))) h =
      ContinuousMap.id (StdSimplex d) := by
  have hfun : ⇑((Finset.univ : Finset (Fin (d + 1))).orderEmbOfFin h) = id := by
    exact (Finset.orderEmbOfFin_unique h
      (fun i : Fin (d + 1) => Finset.mem_univ i) strictMono_id).symm
  rw [faceOfSubset_eq_simplexOfMono]
  calc simplexOfMono ((Finset.univ : Finset (Fin (d + 1))).orderEmbOfFin h)
        ((Finset.univ : Finset (Fin (d + 1))).orderEmbOfFin h).strictMono
      = simplexOfMono (id : Fin (d + 1) → Fin (d + 1)) strictMono_id :=
        simplexOfMono_congr _ _ hfun
    _ = ContinuousMap.id (StdSimplex d) := simplexOfMono_id_eq_id

private lemma cupI_castSimplex {X : Type} [TopologicalSpace X] {i r s n : ℕ}
    (h : r + s - i = n) (φ : SingCochain X r) (ψ : SingCochain X s)
    (σ : SingSimplex X n) :
    cupI i r s φ ψ (σ.comp (castSimplex h)) =
      cupIComb i r s (faceData r φ σ) (faceData s ψ σ) Finset.univ := by
  classical
  have hW : (Finset.univ : Finset (Fin (r + s - i + 1))).card = r + s - i + 1 := by simp
  have hface := cupI_face_eq_cupIComb (N := r + s - i) φ ψ
    (σ.comp (castSimplex h)) (Finset.univ : Finset (Fin (r + s - i + 1))) hW
  have hcomp : (σ.comp (castSimplex h)).comp
      (faceOfSubset (Finset.univ : Finset (Fin (r + s - i + 1))) hW) =
      σ.comp (castSimplex h) := by
    rw [ContinuousMap.comp_assoc, faceOfSubset_univ_eq_id hW]
    simp
  rw [← hcomp, hface]
  rw [faceData_comp_castSimplex h φ σ, faceData_comp_castSimplex h ψ σ]
  exact (cupIComb_map_orderEmb (d := r + s - i) (N := n) (valEmb h)
    (valEmb_surj h) i r s (faceData r φ σ) (faceData s ψ σ))

private lemma cochainCast_cupI {X : Type} [TopologicalSpace X] {i r s n : ℕ}
    (h : r + s - i = n) (φ : SingCochain X r) (ψ : SingCochain X s)
    (σ : SingSimplex X n) :
    cochainCast h (cupI i r s φ ψ) σ =
      cupIComb i r s (faceData r φ σ) (faceData s ψ σ) Finset.univ := by
  rw [cochainCast_apply_castSimplex h]
  exact cupI_castSimplex h φ ψ σ

/-! ### Front and back faces as subset faces -/

private lemma frontFaceMap_eq_simplexOfMono (p q : ℕ) :
    frontFaceMap p q = simplexOfMono
      (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1)))
      (by intro a b hab; exact Fin.lt_def.mpr (Fin.lt_def.mp hab)) := by
  unfold frontFaceMap frontSimplexHom simplexOfMono
  rfl

private lemma backFaceMap_eq_simplexOfMono (p q : ℕ) :
    backFaceMap p q = simplexOfMono
      (fun j : Fin (q + 1) => (⟨p + j.val, by omega⟩ : Fin (p + q + 1)))
      (by intro a b hab; exact Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hab
        change p + a.val < p + b.val
        omega)) := by
  unfold backFaceMap backSimplexHom simplexOfMono
  rfl

private lemma card_filter_val_le {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun x : Fin (N + 1) => x.val ≤ m)).card = m + 1 := by
  rw [show m + 1 = (Finset.univ : Finset (Fin (m + 1))).card by simp]
  refine Finset.card_bij
    (fun x hx => (⟨x.val, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin (m + 1)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro x hx y hy heq
    apply Fin.ext
    have := congrArg Fin.val heq
    simpa using this
  · intro b _
    refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := b.isLt; change b.val ≤ m; omega⟩
    · apply Fin.ext
      rfl

private lemma card_filter_val_ge {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter (fun x : Fin (N + 1) => a ≤ x.val)).card = N - a + 1 := by
  rw [show N - a + 1 = (Finset.univ : Finset (Fin (N - a + 1))).card by simp]
  refine Finset.card_bij
    (fun x hx => (⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩ :
      Fin (N - a + 1)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro x hx y hy heq
    apply Fin.ext
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have := congrArg Fin.val heq
    simp only at this
    omega
  · intro b _
    refine ⟨⟨a + b.val, by have := b.isLt; omega⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right a b.val⟩
    · apply Fin.ext
      simp only
      omega

private lemma cast_front_comp_eq_faceOfSubset {p t q' N : ℕ}
    (ht : t ≤ p) (hN : (p + t) + q' = N) :
    (castSimplex hN).comp ((frontFaceMap (p + t) q').comp (castSimplex (cupISqDeg ht)))
      = faceOfSubset
          (Finset.univ.filter (fun x : Fin (N + 1) => x.val ≤ p + t))
          (by
            rw [card_filter_val_le (by omega)]
            have := cupISqDeg ht
            omega) := by
  let W := Finset.univ.filter (fun x : Fin (N + 1) => x.val ≤ p + t)
  have hW : W.card = p + p - (p - t) + 1 := by
    dsimp [W]
    rw [card_filter_val_le (by omega)]
    have := cupISqDeg ht
    omega
  let fF : Fin (p + t + 1) → Fin ((p + t) + q' + 1) :=
    fun i => ⟨i.val, by omega⟩
  have hfF : StrictMono fF :=
    fun a b hab => Fin.lt_def.mpr (Fin.lt_def.mp hab)
  have hcastN := castSimplex_eq_valEmb hN
  have hcast1 := castSimplex_eq_valEmb (cupISqDeg ht)
  have hfront := frontFaceMap_eq_simplexOfMono (p + t) q'
  rw [hcastN, hcast1, hfront]
  rw [simplexOfMono_comp, simplexOfMono_comp]
  rw [faceOfSubset_eq_simplexOfMono]
  have hfun : (fun k : Fin (p + p - (p - t) + 1) =>
      valEmb hN (fF (valEmb (cupISqDeg ht) k))) = ⇑(W.orderEmbOfFin hW) := by
    apply Finset.orderEmbOfFin_unique
    · intro k
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hk := k.isLt
      have hd : p + p - (p - t) = p + t := cupISqDeg ht
      change (valEmb hN (fF (valEmb (cupISqDeg ht) k))).val ≤ p + t
      have hval : (valEmb hN (fF (valEmb (cupISqDeg ht) k))).val = k.val := by
        simp [fF, valEmb_apply]
      omega
    · intro a b hab
      apply Fin.lt_def.mpr
      have ha : (valEmb hN (fF (valEmb (cupISqDeg ht) a))).val = a.val := by
        simp [fF, valEmb_apply]
      have hb : (valEmb hN (fF (valEmb (cupISqDeg ht) b))).val = b.val := by
        simp [fF, valEmb_apply]
      rw [ha, hb]
      exact Fin.lt_def.mp hab
  exact simplexOfMono_congr _ _ hfun

private lemma cast_back_comp_eq_faceOfSubset {a q r N : ℕ}
    (hr : r ≤ q) (hN : a + (q + r) = N) :
    (castSimplex hN).comp ((backFaceMap a (q + r)).comp (castSimplex (cupISqDeg hr)))
      = faceOfSubset
          (Finset.univ.filter (fun x : Fin (N + 1) => a ≤ x.val))
          (by
            rw [card_filter_val_ge (by omega)]
            have := cupISqDeg hr
            omega) := by
  let W := Finset.univ.filter (fun x : Fin (N + 1) => a ≤ x.val)
  have hW : W.card = q + q - (q - r) + 1 := by
    dsimp [W]
    rw [card_filter_val_ge (by omega)]
    have := cupISqDeg hr
    have hNle : a ≤ N := by omega
    omega
  let fB : Fin (q + r + 1) → Fin (a + (q + r) + 1) :=
    fun j => ⟨a + j.val, by omega⟩
  have hfB : StrictMono fB :=
    fun x y hxy => Fin.lt_def.mpr (by
      have := Fin.lt_def.mp hxy
      change a + x.val < a + y.val
      omega)
  have hcastN := castSimplex_eq_valEmb hN
  have hcast1 := castSimplex_eq_valEmb (cupISqDeg hr)
  have hback := backFaceMap_eq_simplexOfMono a (q + r)
  rw [hcastN, hcast1, hback]
  rw [simplexOfMono_comp, simplexOfMono_comp]
  rw [faceOfSubset_eq_simplexOfMono]
  have hfun : (fun k : Fin (q + q - (q - r) + 1) =>
      valEmb hN (fB (valEmb (cupISqDeg hr) k))) = ⇑(W.orderEmbOfFin hW) := by
    apply Finset.orderEmbOfFin_unique
    · intro k
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hk := k.isLt
      have hd : q + q - (q - r) = q + r := cupISqDeg hr
      change a ≤ (valEmb hN (fB (valEmb (cupISqDeg hr) k))).val
      have hval : (valEmb hN (fB (valEmb (cupISqDeg hr) k))).val = a + k.val := by
        simp [fB, valEmb_apply]
      omega
    · intro x y hxy
      apply Fin.lt_def.mpr
      have hx : (valEmb hN (fB (valEmb (cupISqDeg hr) x))).val = a + x.val := by
        simp [fB, valEmb_apply]
      have hy : (valEmb hN (fB (valEmb (cupISqDeg hr) y))).val = a + y.val := by
        simp [fB, valEmb_apply]
      rw [hx, hy]
      have := Fin.lt_def.mp hxy
      omega
  exact simplexOfMono_congr _ _ hfun

private lemma cochainCast_cupI_front {X : Type} [TopologicalSpace X]
    {p t q' N : ℕ} (ht : t ≤ p) (hN : (p + t) + q' = N)
    (α : SingCochain X p) (σ : SingSimplex X N) :
    (cochainCast (cupISqDeg ht) (cupI (p - t) p p α α))
        ((σ.comp (castSimplex hN)).comp (frontFaceMap (p + t) q'))
      = cupIComb (p - t) p p (faceData p α σ) (faceData p α σ)
          (Finset.univ.filter (fun x : Fin (N + 1) => x.val ≤ p + t)) := by
  classical
  rw [cochainCast_apply_castSimplex (cupISqDeg ht)]
  have hassoc : (((σ.comp (castSimplex hN)).comp (frontFaceMap (p + t) q')).comp
        (castSimplex (cupISqDeg ht)))
      = σ.comp ((castSimplex hN).comp ((frontFaceMap (p + t) q').comp
          (castSimplex (cupISqDeg ht)))) := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
  rw [hassoc, cast_front_comp_eq_faceOfSubset ht hN]
  exact cupI_face_eq_cupIComb (i := p - t) (r := p) (s := p) α α σ _
    (by rw [card_filter_val_le (by omega)]; have := cupISqDeg ht; omega)

private lemma cochainCast_cupI_back {X : Type} [TopologicalSpace X]
    {a q r N : ℕ} (hr : r ≤ q) (hN : a + (q + r) = N)
    (β : SingCochain X q) (σ : SingSimplex X N) :
    (cochainCast (cupISqDeg hr) (cupI (q - r) q q β β))
        ((σ.comp (castSimplex hN)).comp (backFaceMap a (q + r)))
      = cupIComb (q - r) q q (faceData q β σ) (faceData q β σ)
          (Finset.univ.filter (fun x : Fin (N + 1) => a ≤ x.val)) := by
  classical
  rw [cochainCast_apply_castSimplex (cupISqDeg hr)]
  have hassoc : (((σ.comp (castSimplex hN)).comp (backFaceMap a (q + r))).comp
        (castSimplex (cupISqDeg hr)))
      = σ.comp ((castSimplex hN).comp ((backFaceMap a (q + r)).comp
          (castSimplex (cupISqDeg hr)))) := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
  rw [hassoc, cast_back_comp_eq_faceOfSubset hr hN]
  exact cupI_face_eq_cupIComb (i := q - r) (r := q) (s := q) β β σ _
    (by rw [card_filter_val_ge (by omega)]; have := cupISqDeg hr; omega)

private lemma cupIComb_congr {n i r s : ℕ}
    {f₁ f₂ g₁ g₂ : Finset (Fin n) → ZMod 2}
    (hf : ∀ A, A.card = r + 1 → f₁ A = f₂ A)
    (hg : ∀ B, B.card = s + 1 → g₁ B = g₂ B)
    (W : Finset (Fin n)) :
    cupIComb i r s f₁ g₁ W = cupIComb i r s f₂ g₂ W := by
  classical
  unfold cupIComb
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : IsRegularPair i W A B ∧ A.card = r + 1 ∧ B.card = s + 1
  · rw [if_pos h, if_pos h, hf A h.2.1, hg B h.2.2]
  · rw [if_neg h, if_neg h]

private lemma faceData_cupI_zero {X : Type} [TopologicalSpace X] {p q N : ℕ}
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X N)
    (A : Finset (Fin (N + 1))) (hA : A.card = p + q + 1) :
    faceData (p + q) (cupI 0 p q φ ψ) σ A =
      cupIComb 0 p q (faceData p φ σ) (faceData q ψ σ) A := by
  classical
  have hfd : faceData (p + q) (cupI 0 p q φ ψ) σ A =
      cupI 0 p q φ ψ (σ.comp (faceOfSubset A hA)) := by
    simp only [faceData, hA, ↓reduceDIte]
  rw [hfd]
  exact cupI_face_eq_cupIComb (N := N) (i := 0) (r := p) (s := q)
    φ ψ σ A (by simpa using hA)

private lemma cartanDefect_eval_eq_cartanDefectComb
    (p q K : ℕ) (hK : K ≤ p + q) {X : Type} [TopologicalSpace X]
    (α : LinearMap.ker (coboundary X p)) (β : LinearMap.ker (coboundary X q))
    (σ : SingSimplex X (p + q + K)) :
    cartanDefect p q K hK α β σ =
      cartanDefectComb p q K hK (faceData p α.1 σ) (faceData q β.1 σ) := by
  classical
  have hfirst :
      cochainCast (cupISqDeg hK)
        (cupI (p + q - K) (p + q) (p + q)
          (cupI 0 p q α.1 β.1) (cupI 0 p q α.1 β.1)) σ
        = cupIComb (p + q - K) (p + q) (p + q)
          (fun A => cupIComb 0 p q (faceData p α.1 σ) (faceData q β.1 σ) A)
          (fun A => cupIComb 0 p q (faceData p α.1 σ) (faceData q β.1 σ) A)
          Finset.univ := by
    rw [cochainCast_cupI (i := p + q - K) (r := p + q) (s := p + q)
      (n := p + q + K) (cupISqDeg hK)]
    exact cupIComb_congr
      (fun A hA => faceData_cupI_zero α.1 β.1 σ A hA)
      (fun B hB => faceData_cupI_zero α.1 β.1 σ B hB) Finset.univ
  have hsecond :
      (∑ t ∈ Finset.range (K + 1),
        (if ht : t ≤ K then
          if ha : t ≤ p ∧ K - t ≤ q then
            cochainCast (by omega : (p + t) + (q + (K - t)) = p + q + K)
              (cupCochain (p + t) (q + (K - t))
                (cochainCast (cupISqDeg ha.1) (cupI (p - t) p p α.1 α.1))
                (cochainCast (cupISqDeg ha.2) (cupI (q - (K - t)) q q β.1 β.1)))
          else 0 else 0) σ)
      = ∑ t ∈ Finset.range (K + 1),
        (if ht : t ≤ p ∧ K - t ≤ q then
          cupIComb (p - t) p p (faceData p α.1 σ) (faceData p α.1 σ)
            (Finset.univ.filter (fun x : Fin (p + q + K + 1) => x.val ≤ p + t)) *
          cupIComb (q - (K - t)) q q (faceData q β.1 σ) (faceData q β.1 σ)
            (Finset.univ.filter (fun x : Fin (p + q + K + 1) => p + t ≤ x.val))
        else 0) := by
    apply Finset.sum_congr rfl
    intro t ht_mem
    have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
    rw [dif_pos htK]
    by_cases ha : t ≤ p ∧ K - t ≤ q
    · rw [dif_pos ha, dif_pos ha]
      have hN : (p + t) + (q + (K - t)) = p + q + K := by omega
      rw [cochainCast_apply_castSimplex hN]
      have hcup : cupCochain (p + t) (q + (K - t))
          (cochainCast (cupISqDeg ha.1) (cupI (p - t) p p α.1 α.1))
          (cochainCast (cupISqDeg ha.2) (cupI (q - (K - t)) q q β.1 β.1))
          (σ.comp (castSimplex hN)) =
          (cochainCast (cupISqDeg ha.1) (cupI (p - t) p p α.1 α.1))
            ((σ.comp (castSimplex hN)).comp (frontFaceMap (p + t) (q + (K - t)))) *
          (cochainCast (cupISqDeg ha.2) (cupI (q - (K - t)) q q β.1 β.1))
            ((σ.comp (castSimplex hN)).comp (backFaceMap (p + t) (q + (K - t)))) := rfl
      rw [hcup]
      have hfront := cochainCast_cupI_front (p := p) (t := t) (q' := q + (K - t))
        (N := p + q + K) ha.1 hN α.1 σ
      have hback := cochainCast_cupI_back (a := p + t) (q := q) (r := K - t)
        (N := p + q + K) ha.2 hN β.1 σ
      rw [hfront, hback]
    · rw [dif_neg ha, dif_neg ha]
      rfl
  unfold cartanDefect cartanDefectComb
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [hfirst, hsecond]

/-! ### Restriction of face data along faces and assembly -/

private lemma succAbove_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    ((Fin.succAboveOrderEmb p) x).val = if x.val < p.val then x.val else x.val + 1 := by
  change (p.succAbove x : ℕ) = _
  by_cases h : x.val < p.val
  · have hlt : x.castSucc < p := h
    rw [Fin.succAbove_of_castSucc_lt p x hlt, if_pos h]
    rfl
  · have hle : p ≤ x.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc p x hle, if_neg h]
    rfl

private lemma face_vertex_map_eq {n N : ℕ} (hdeg : n + 1 = N)
    (v : Fin (n + 2)) (S : Finset (Fin N)) :
    ((S.map (finCongr hdeg.symm).toEmbedding).map
        (Fin.succAboveOrderEmb v).toEmbedding).map
        (valEmb hdeg).toEmbedding
      = S.map (Fin.succAboveOrderEmb
          (finCongr (by omega : n + 2 = N + 1) v)).toEmbedding := by
  let e := finCongr hdeg.symm
  let w : Fin (N + 1) := finCongr (by omega : n + 2 = N + 1) v
  have hval_e : ∀ x : Fin N, (e x).val = x.val := by
    intro x
    dsimp [e]
  have hval_w : w.val = v.val := by
    dsimp [w]
  have hf : (fun x : Fin N =>
      valEmb hdeg (Fin.succAboveOrderEmb v (e x))) =
      (fun x : Fin N => Fin.succAboveOrderEmb w x) := by
    funext x
    apply Fin.ext
    change (valEmb hdeg (Fin.succAboveOrderEmb v (e x))).val =
      (Fin.succAboveOrderEmb w x).val
    rw [valEmb_apply, succAbove_val v (e x), succAbove_val w x, hval_e x, hval_w]
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨c, hc, rfl⟩
    rcases Finset.mem_map.mp hc with ⟨b, hb, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    refine Finset.mem_map.mpr ⟨a, ha, ?_⟩
    exact (congrFun hf a).symm
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨a, ha, rfl⟩
    refine Finset.mem_map.mpr ⟨Fin.succAboveOrderEmb v (e a), ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
    · exact congrFun hf a

private noncomputable def restrictFaceData {X : Type} [TopologicalSpace X] {n N : ℕ}
    (hdeg : n + 1 = N) (r : ℕ) (φ : SingCochain X r) (τ : SingSimplex X n) :
    Finset (Fin N) → ZMod 2 :=
  fun S => faceData r φ τ (S.map (finCongr hdeg.symm).toEmbedding)

private lemma restrictFaceData_face {X : Type} [TopologicalSpace X] {n N r : ℕ}
    (hdeg : n + 1 = N) (φ : SingCochain X r) (σ : SingSimplex X N) (v : Fin (n + 2)) :
    restrictFaceData hdeg r φ ((σ.comp (castSimplex hdeg)).comp (faceMap v))
      = restrictData (finCongr (by omega : n + 2 = N + 1) v) (faceData r φ σ) := by
  classical
  funext S
  let w : Fin (N + 1) := finCongr (by omega : n + 2 = N + 1) v
  have hTcard : (S.map (finCongr hdeg.symm).toEmbedding).card = r + 1 →
      (S.map (finCongr hdeg.symm).toEmbedding).card = r + 1 := fun h => h
  by_cases hS : S.card = r + 1
  · have hT : (S.map (finCongr hdeg.symm).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    have hSw : (S.map (Fin.succAboveOrderEmb w).toEmbedding).card = r + 1 := by
      rw [Finset.card_map, hS]
    unfold restrictFaceData faceData restrictData
    dsimp only
    rw [dif_pos hT, dif_pos hSw]
    have hcomp : (((σ.comp (castSimplex hdeg)).comp (faceMap v)).comp
        (faceOfSubset (S.map (finCongr hdeg.symm).toEmbedding) hT))
        = σ.comp (faceOfSubset (S.map (Fin.succAboveOrderEmb w).toEmbedding) hSw) := by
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
    rw [dif_neg hT, dif_neg hSw]

private theorem comb_to_coboundary_aux
    (p q K : ℕ) (hK : K ≤ p + q) (n : ℕ) (hn : p + q + K = n + 1)
    (F : (Finset (Fin (p + q + K)) → ZMod 2) ×
        (Finset (Fin (p + q + K)) → ZMod 2) → ZMod 2)
    (hF : ∀ (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
      IsCocycleData p (p + q + K + 1) a →
      IsCocycleData q (p + q + K + 1) b →
        (∑ v : Fin (p + q + K + 1), F (restrictData v a, restrictData v b)) =
          cartanDefectComb p q K hK a b)
    {X : Type} [TopologicalSpace X]
    (α : LinearMap.ker (coboundary X p)) (β : LinearMap.ker (coboundary X q)) :
    ∃ D : SingCochain X n,
      cochainCast (by omega : n + 1 = p + q + K)
        (coboundary X n D) = cartanDefect p q K hK α β := by
  classical
  let hdeg : n + 1 = p + q + K := hn.symm
  let D : SingCochain X n := fun τ =>
    F (restrictFaceData hdeg p α.1 τ, restrictFaceData hdeg q β.1 τ)
  refine ⟨D, ?_⟩
  funext σ
  rw [cochainCast_apply_castSimplex (by omega : n + 1 = p + q + K)]
  change (∑ v : Fin (n + 2),
      D ((σ.comp (castSimplex hdeg)).comp (faceMap v)))
    = cartanDefect p q K hK α β σ
  have hsum_eq :
      (∑ v : Fin (n + 2),
        D ((σ.comp (castSimplex hdeg)).comp (faceMap v)))
        = ∑ w : Fin (p + q + K + 1),
          F (restrictData w (faceData p α.1 σ), restrictData w (faceData q β.1 σ)) := by
    refine Finset.sum_nbij
      (fun v : Fin (n + 2) => finCongr (by omega : n + 2 = p + q + K + 1) v)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro v₁ _ v₂ _ h
      exact (finCongr (by omega : n + 2 = p + q + K + 1)).injective h
    · intro w _
      refine ⟨finCongr (by omega : p + q + K + 1 = n + 2) w, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp only [finCongr_apply]
      rfl
    · intro v _
      dsimp [D]
      rw [← ContinuousMap.comp_assoc]
      have hdata_p := restrictFaceData_face hdeg (φ := α.1) (σ := σ) v
      have hdata_q := restrictFaceData_face hdeg (φ := β.1) (σ := σ) v
      rw [hdata_p, hdata_q]
      simp only [finCongr_apply]
  rw [hsum_eq]
  have hAcyc : IsCocycleData p (p + q + K + 1) (faceData p α.1 σ) :=
    faceData_cocycle α.1 α.2 σ
  have hBcyc : IsCocycleData q (p + q + K + 1) (faceData q β.1 σ) :=
    faceData_cocycle β.1 β.2 σ
  rw [hF (faceData p α.1 σ) (faceData q β.1 σ) hAcyc hBcyc]
  exact (cartanDefect_eval_eq_cartanDefectComb p q K hK α β σ).symm

/-- Analytic translation: a local combinatorial Cartan witness yields the
cochain-level Cartan coboundary statement for Steenrod's cup-`i` products. -/
theorem comb_to_coboundary
    (h : HopfInvariantOne.Specs.SteenrodSquares.CartanComb.CombCartanWitnessStatement) :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCoboundaryStatement := by
  intro hb hc p q K hK hpos X _ α β
  obtain ⟨F, hF⟩ := h p q K hK hpos
  exact comb_to_coboundary_aux p q K hK (p + q + K - 1) (by omega) F hF α β

end

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
