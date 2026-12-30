import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneDef

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA

/-! ## Section 1: Steenrod `∪₁` Product on Simplicial Cochains -/

def cup1LeftHom (m₁ m₂ : ℕ) (i : Fin (m₁ + 1)) :
    SimplexCategory.mk (m₁ + 1) ⟶ SimplexCategory.mk (m₁ + m₂) :=
  SimplexCategory.Hom.mk
    ⟨fun j =>
      if hj : j.1 ≤ i.1 then ⟨j.1, by have hi : i.1 < m₁ + 1 := i.2; change j.1 < (m₁ + m₂) + 1; omega⟩
      else ⟨j.1 + m₂ - 1, by have hj2 : j.1 < m₁ + 2 := j.2; change j.1 + m₂ - 1 < (m₁ + m₂) + 1; omega⟩,
     fun j₁ j₂ h => by
       have hle : j₁.1 ≤ j₂.1 := h
       dsimp only
       by_cases hj₁ : j₁.1 ≤ i.1 <;> by_cases hj₂ : j₂.1 ≤ i.1
       · simp only [dif_pos hj₁, dif_pos hj₂]; exact Fin.le_def.mpr (by dsimp only; omega)
       · simp only [dif_pos hj₁, dif_neg hj₂]; exact Fin.le_def.mpr (by dsimp only; omega)
       · omega
       · simp only [dif_neg hj₁, dif_neg hj₂]; exact Fin.le_def.mpr (by dsimp only; omega)⟩

def cup1RightHom (m₁ m₂ : ℕ) (i : Fin (m₁ + 1)) :
    SimplexCategory.mk m₂ ⟶ SimplexCategory.mk (m₁ + m₂) :=
  SimplexCategory.Hom.mk
    ⟨fun j => ⟨i.1 + j.1, by have hi : i.1 < m₁ + 1 := i.2; have hj : j.1 < m₂ + 1 := j.2; change i.1 + j.1 < (m₁ + m₂) + 1; omega⟩,
     fun _ _ h => Nat.add_le_add_left h i.1⟩

/-- Steenrod `∪₁` product `C^{m₁+1}(S; ℤ₂) × C^{m₂}(S; ℤ₂) → C^{m₁+m₂}(S; ℤ₂)`. -/
def cup1Cochain (S : SimpSet) (m₁ m₂ : ℕ)
    (a : SimpCochain S (m₁ + 1)) (b : SimpCochain S m₂) : SimpCochain S (m₁ + m₂) :=
  fun σ => ∑ i : Fin (m₁ + 1),
    a (S.map (cup1LeftHom m₁ m₂ i) σ) * b (S.map (cup1RightHom m₁ m₂ i) σ)

lemma eqToHom_mk_val {a b : ℕ} (h : SimplexCategory.mk a = SimplexCategory.mk b)
    (x : Fin ((SimplexCategory.mk a).len + 1)) :
    ((eqToHom h).toOrderHom x).1 = x.1 := by
  have hab : a = b := congrArg SimplexCategory.len h
  subst hab; rfl

lemma delta_val {n : ℕ} (r : Fin (n + 2)) (x : Fin ((SimplexCategory.mk n).len + 1)) :
    ((SimplexCategory.δ r).toOrderHom x).1 = if x.1 < r.1 then x.1 else x.1 + 1 := by
  change (r.succAbove x).1 = _
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; rw [Fin.lt_def] at h1; simp only [Fin.coe_castSucc] at h1; omega
  · exfalso; rw [Fin.lt_def] at h1; simp only [Fin.coe_castSucc] at h1; omega
  · rfl

lemma cup1LeftHom_val (m₁ m₂ : ℕ) (i : Fin (m₁ + 1))
    (j : Fin ((SimplexCategory.mk (m₁ + 1)).len + 1)) :
    ((cup1LeftHom m₁ m₂ i).toOrderHom j).1 = if j.1 ≤ i.1 then j.1 else j.1 + m₂ - 1 := by
  dsimp [cup1LeftHom]; split_ifs <;> rfl

lemma cup1RightHom_val (m₁ m₂ : ℕ) (i : Fin (m₁ + 1))
    (j : Fin ((SimplexCategory.mk m₂).len + 1)) :
    ((cup1RightHom m₁ m₂ i).toOrderHom j).1 = i.1 + j.1 := rfl

lemma frontSimplexHom_val (p q : ℕ) (j : Fin ((SimplexCategory.mk p).len + 1)) :
    ((frontSimplexHom p q).toOrderHom j).1 = j.1 := rfl

lemma backSimplexHom_val (p q : ℕ) (j : Fin ((SimplexCategory.mk q).len + 1)) :
    ((backSimplexHom p q).toOrderHom j).1 = p + j.1 := rfl

/-! ## Section 2: Skeletal Filtration Compatibility of `∪₁` -/

lemma cup1Cochain_mem_skelFilt {E B : SimpSet} (f : SimpMap E B) {p₁ p₂ m₁ m₂ : ℕ}
    (a : SimpCochain E (m₁ + 1)) (b : SimpCochain E m₂)
    (ha : a ∈ skelFilt f p₁ (m₁ + 1)) (hb : b ∈ skelFilt f p₂ m₂) :
    cup1Cochain E m₁ m₂ a b ∈ skelFilt f (p₁ + p₂ - 1) (m₁ + m₂) := by
  by_cases hp : p₁ + p₂ ≤ 1
  · have h0 : p₁ + p₂ - 1 = 0 := by omega
    rw [h0]; trivial
  · have hpos : p₁ + p₂ - 1 = (p₁ + p₂ - 2) + 1 := by omega
    rw [hpos]
    intro σ ⟨k, α, τ', hk, hmap⟩
    change ∑ i : Fin (m₁ + 1),
      a (E.map (cup1LeftHom m₁ m₂ i) σ) * b (E.map (cup1RightHom m₁ m₂ i) σ) = 0
    apply Finset.sum_eq_zero; intro i _
    have hi : i.1 < m₁ + 1 := i.2
    let idx1 : Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1) := ⟨i.1, by change i.1 < (m₁ + m₂) + 1; omega⟩
    let idx2 : Fin ((SimplexCategory.mk (m₁ + m₂)).len + 1) := ⟨i.1 + m₂, by change i.1 + m₂ < (m₁ + m₂) + 1; omega⟩
    let u : ℕ := (α.toOrderHom idx1).1
    let v : ℕ := (α.toOrderHom idx2).1
    have huv : u ≤ v := α.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_add_right i.1 m₂))
    have hvk : v ≤ k := Nat.le_of_lt_succ (α.toOrderHom idx2).2
    by_cases h2 : v - u < p₂
    · have hb0 : b (E.map (cup1RightHom m₁ m₂ i) σ) = 0 := by
        cases p₂ with
        | zero => omega
        | succ p₂' =>
          apply hb
          let β : SimplexCategory.mk m₂ ⟶ SimplexCategory.mk (v - u) :=
            SimplexCategory.Hom.mk ⟨fun j =>
              ⟨(α.toOrderHom ((cup1RightHom m₁ m₂ i).toOrderHom j)).1 - u, by
                have hle : (α.toOrderHom ((cup1RightHom m₁ m₂ i).toOrderHom j)).1 ≤ v :=
                  α.toOrderHom.monotone (Fin.le_def.mpr (Nat.add_le_add_left (Nat.le_of_lt_succ j.2) i.1))
                change _ < (v - u) + 1; omega⟩,
              fun _ _ h => Nat.sub_le_sub_right
                (α.toOrderHom.monotone ((cup1RightHom m₁ m₂ i).toOrderHom.monotone h)) u⟩
          let ι : SimplexCategory.mk (v - u) ⟶ SimplexCategory.mk k :=
            SimplexCategory.Hom.mk ⟨fun t => ⟨u + t.1, by
              have ht : t.1 < (v - u) + 1 := t.2; change u + t.1 < k + 1; omega⟩,
              fun _ _ h => Nat.add_le_add_left h u⟩
          refine ⟨v - u, β, B.map ι τ', by omega, ?_⟩
          rw [f.naturality, ← hmap, ← B.map_comp, ← B.map_comp]; congr 1; ext j
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, β, ι]
          have hgeu : u ≤ (α.toOrderHom ((cup1RightHom m₁ m₂ i).toOrderHom j)).1 :=
            α.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_add_right i.1 j.1))
          exact Nat.add_sub_of_le hgeu
      rw [hb0, mul_zero]
    · have h1 : k - (v - u) + 1 < p₁ := by omega
      have ha0 : a (E.map (cup1LeftHom m₁ m₂ i) σ) = 0 := by
        cases p₁ with
        | zero => omega
        | succ p₁' =>
          apply ha
          let d : ℕ := k - (v - u) + 1
          let β : SimplexCategory.mk (m₁ + 1) ⟶ SimplexCategory.mk d :=
            SimplexCategory.Hom.mk ⟨fun j =>
              if hj : j.1 ≤ i.1 then
                ⟨(α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1, by
                  have hle : (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1 ≤ u := by
                    apply α.toOrderHom.monotone
                    change ((cup1LeftHom m₁ m₂ i).toOrderHom j).1 ≤ i.1
                    rw [cup1LeftHom_val, if_pos hj]; exact hj
                  change _ < d + 1; omega⟩
              else
                ⟨(α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1 - (v - u) + 1, by
                  have hle : (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1 ≤ k :=
                    Nat.le_of_lt_succ (α.toOrderHom _).2
                  change _ < d + 1; omega⟩,
              fun j₁ j₂ h => by
                have hle : j₁.1 ≤ j₂.1 := h
                have hmon : (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j₁)).1 ≤
                    (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j₂)).1 :=
                  α.toOrderHom.monotone ((cup1LeftHom m₁ m₂ i).toOrderHom.monotone h)
                dsimp only
                by_cases hj₁ : j₁.1 ≤ i.1 <;> by_cases hj₂ : j₂.1 ≤ i.1
                · simp only [dif_pos hj₁, dif_pos hj₂]; exact Fin.le_def.mpr hmon
                · simp only [dif_pos hj₁, dif_neg hj₂]
                  have h1u : (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j₁)).1 ≤ u := by
                    apply α.toOrderHom.monotone
                    change ((cup1LeftHom m₁ m₂ i).toOrderHom j₁).1 ≤ i.1
                    rw [cup1LeftHom_val, if_pos hj₁]; exact hj₁
                  have h2v : v ≤ (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j₂)).1 := by
                    apply α.toOrderHom.monotone
                    change i.1 + m₂ ≤ ((cup1LeftHom m₁ m₂ i).toOrderHom j₂).1
                    rw [cup1LeftHom_val, if_neg hj₂]; omega
                  exact Fin.le_def.mpr (by dsimp only; omega)
                · omega
                · simp only [dif_neg hj₁, dif_neg hj₂]
                  exact Fin.le_def.mpr (by dsimp only; omega)⟩
          have huk : u ≤ k := le_trans huv hvk
          let ι : SimplexCategory.mk d ⟶ SimplexCategory.mk k :=
            SimplexCategory.Hom.mk ⟨fun t =>
              if ht : t.1 ≤ u then ⟨t.1, by change t.1 < k + 1; omega⟩
              else ⟨t.1 + (v - u) - 1, by
                have ht2 : t.1 < k - (v - u) + 2 := t.2
                change t.1 + (v - u) - 1 < k + 1; omega⟩,
              fun t₁ t₂ h => by
                have hle : t₁.1 ≤ t₂.1 := h
                dsimp only
                by_cases ht₁ : t₁.1 ≤ u <;> by_cases ht₂ : t₂.1 ≤ u
                · simp only [dif_pos ht₁, dif_pos ht₂]; exact Fin.le_def.mpr (by dsimp only; omega)
                · simp only [dif_pos ht₁, dif_neg ht₂]; exact Fin.le_def.mpr (by dsimp only; omega)
                · omega
                · simp only [dif_neg ht₁, dif_neg ht₂]; exact Fin.le_def.mpr (by dsimp only; omega)⟩
          refine ⟨d, β, B.map ι τ', by omega, ?_⟩
          rw [f.naturality, ← hmap, ← B.map_comp, ← B.map_comp]; congr 1; ext j
          change (ι.toOrderHom (β.toOrderHom j)).1 = (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1
          by_cases hj : j.1 ≤ i.1
          · have hβ : (β.toOrderHom j).1 = (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1 := by
              dsimp [β]; rw [dif_pos hj]
            have h1u : (β.toOrderHom j).1 ≤ u := by
              rw [hβ]; apply α.toOrderHom.monotone
              change ((cup1LeftHom m₁ m₂ i).toOrderHom j).1 ≤ i.1
              rw [cup1LeftHom_val, if_pos hj]; exact hj
            have hι : (ι.toOrderHom (β.toOrderHom j)).1 = (β.toOrderHom j).1 := by
              dsimp [ι]; split_ifs <;> [rfl; omega]
            rw [hι, hβ]
          · have hβ : (β.toOrderHom j).1 =
                (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1 - (v - u) + 1 := by
              dsimp [β]; rw [dif_neg hj]
            have h2v : v ≤ (α.toOrderHom ((cup1LeftHom m₁ m₂ i).toOrderHom j)).1 := by
              apply α.toOrderHom.monotone
              change i.1 + m₂ ≤ ((cup1LeftHom m₁ m₂ i).toOrderHom j).1
              rw [cup1LeftHom_val, if_neg hj]; omega
            have hnot : ¬ (β.toOrderHom j).1 ≤ u := by rw [hβ]; omega
            have hι : (ι.toOrderHom (β.toOrderHom j)).1 = (β.toOrderHom j).1 + (v - u) - 1 := by
              dsimp [ι]; split_ifs <;> [omega; rfl]
            rw [hι, hβ]; omega
      rw [ha0, zero_mul]

/-! ## Section 3: Coboundary Formula for `∪₁` -/

theorem simpCoboundary_cup1Cochain (S : SimpSet) (m₁ m₂ : ℕ)
    (a : SimpCochain S (m₁ + 1)) (b : SimpCochain S m₂) (σ : S.obj (m₁ + m₂ + 1)) :
    simpCoboundary S (m₁ + m₂) (cup1Cochain S m₁ m₂ a b) σ +
      cup1Cochain S (m₁ + 1) m₂ (simpCoboundary S (m₁ + 1) a) b
        (S.map (eqToHom (by congr 1; omega)) σ) +
      cup1Cochain S m₁ (m₂ + 1) a (simpCoboundary S m₂ b) σ =
      simpCupCochain S (m₁ + 1) m₂ a b (S.map (eqToHom (by congr 1; omega)) σ) +
      simpCupCochain S m₂ (m₁ + 1) b a (S.map (eqToHom (by congr 1; omega)) σ) := by
  let tD : Fin (m₁ + 1) → Fin (m₁ + m₂ + 2) → ZMod 2 := fun i r =>
    a (S.map (cup1LeftHom m₁ m₂ i ≫ SimplexCategory.δ r) σ) *
    b (S.map (cup1RightHom m₁ m₂ i ≫ SimplexCategory.δ r) σ)
  let tA : Fin (m₁ + 2) → Fin (m₁ + 3) → ZMod 2 := fun i' j =>
    a (S.map (SimplexCategory.δ j ≫ cup1LeftHom (m₁ + 1) m₂ i' ≫ eqToHom (by congr 1; omega)) σ) *
    b (S.map (cup1RightHom (m₁ + 1) m₂ i' ≫ eqToHom (by congr 1; omega)) σ)
  let tB : Fin (m₁ + 1) → Fin (m₂ + 2) → ZMod 2 := fun i k =>
    a (S.map (cup1LeftHom m₁ (m₂ + 1) i) σ) *
    b (S.map (SimplexCategory.δ k ≫ cup1RightHom m₁ (m₂ + 1) i) σ)
  have hS1 : simpCoboundary S (m₁ + m₂) (cup1Cochain S m₁ m₂ a b) σ =
      ∑ i : Fin (m₁ + 1), ∑ r : Fin (m₁ + m₂ + 2), tD i r := by
    change ∑ r : Fin (m₁ + m₂ + 2), ∑ i : Fin (m₁ + 1), _ = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [tD, S.map_comp]
  have hS2 : cup1Cochain S (m₁ + 1) m₂ (simpCoboundary S (m₁ + 1) a) b
      (S.map (eqToHom (by congr 1; omega)) σ) =
      ∑ i' : Fin (m₁ + 2), ∑ j : Fin (m₁ + 3), tA i' j := by
    change ∑ i' : Fin (m₁ + 2), (∑ j : Fin (m₁ + 3), _) * _ = _
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tA, S.map_comp]
  have hS3 : cup1Cochain S m₁ (m₂ + 1) a (simpCoboundary S m₂ b) σ =
      ∑ i : Fin (m₁ + 1), ∑ k : Fin (m₂ + 2), tB i k := by
    change ∑ i : Fin (m₁ + 1), _ * (∑ k : Fin (m₂ + 2), _) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tB, S.map_comp]
  rw [hS1, hS2, hS3]
  have hmap_eq : ∀ {m : ℕ} (f g : SimplexCategory.mk m ⟶ SimplexCategory.mk (m₁ + m₂ + 1)),
      (∀ t, (f.toOrderHom t).1 = (g.toOrderHom t).1) → S.map f σ = S.map g σ := by
    intro m f g h; congr 1; ext t; exact h t
  have hL : ∀ (i : Fin (m₁ + 1)),
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m₁ + m₂ + 2) => r.1 ≤ i.1), tD i r) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => j.1 < i.succ.1), tA i.succ j := by
    intro i
    refine Finset.sum_bij (fun r hr => ⟨r.1, by simp at hr; have := i.2; omega⟩)
      (fun r hr => by simp at hr ⊢; omega)
      (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by simp at hj; exact ⟨⟨j.1, by have := i.2; omega⟩, by simp; omega, by ext; rfl⟩)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [tD, tA]
        congr 2 <;> refine hmap_eq _ _ fun t => by
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
            eqToHom_mk_val, delta_val, cup1LeftHom_val, cup1RightHom_val, Fin.val_succ]
          split_ifs <;> omega)
  have hR : ∀ (i : Fin (m₁ + 1)),
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m₁ + m₂ + 2) => i.1 + m₂ < r.1), tD i r) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => i.castSucc.1 + 1 < j.1), tA i.castSucc j := by
    intro i
    refine Finset.sum_bij (fun r hr => ⟨r.1 - m₂ + 1, by simp at hr; have := r.2; omega⟩)
      (fun r hr => by simp at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by
        simp at hr₁ hr₂; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun j hj => by
        simp at hj
        exact ⟨⟨j.1 + m₂ - 1, by have := j.2; omega⟩, by simp; omega, by ext; dsimp; omega⟩)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [tD, tA]
        congr 2
        · refine hmap_eq _ _ fun t => by
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              eqToHom_mk_val, delta_val, cup1LeftHom_val, Fin.coe_castSucc]
            split_ifs <;> omega
        · refine hmap_eq _ _ fun t => by
            have ht : t.1 < m₂ + 1 := t.2
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              eqToHom_mk_val, delta_val, cup1RightHom_val, Fin.coe_castSucc]
            split_ifs <;> omega)
  have hM : ∀ (i : Fin (m₁ + 1)),
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m₁ + m₂ + 2) => i.1 < r.1 ∧ r.1 ≤ i.1 + m₂), tD i r) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m₂ + 2) => 0 < k.1 ∧ k.1 < m₂ + 1), tB i k := by
    intro i
    refine Finset.sum_bij (fun r hr => ⟨r.1 - i.1, by simp at hr; omega⟩)
      (fun r hr => by simp at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by
        simp at hr₁ hr₂; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun k hk => by
        simp at hk
        exact ⟨⟨i.1 + k.1, by have := i.2; omega⟩, by simp; omega, by ext; dsimp; omega⟩)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [tD, tB]
        congr 2
        · refine hmap_eq _ _ fun t => by
            have hr' := cup1LeftHom_val m₁ (m₂ + 1) i t
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              delta_val, cup1LeftHom_val]
            erw [hr']; split_ifs <;> omega
        · refine hmap_eq _ _ fun t => by
            have hr' := cup1RightHom_val m₁ (m₂ + 1) i ((SimplexCategory.δ ⟨r.1 - i.1, by omega⟩).toOrderHom t)
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
            erw [hr', delta_val, cup1RightHom_val, delta_val]; dsimp only; split_ifs <;> omega)
  have hD_split : ∀ i : Fin (m₁ + 1),
      (∑ r : Fin (m₁ + m₂ + 2), tD i r) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => j.1 < i.succ.1), tA i.succ j) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m₂ + 2) => 0 < k.1 ∧ k.1 < m₂ + 1), tB i k) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => i.castSucc.1 + 1 < j.1), tA i.castSucc j) := by
    intro i
    rw [← hL i, ← hM i, ← hR i, ← Finset.sum_union, ← Finset.sum_union]
    · congr 1; ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    · rw [Finset.disjoint_left]; intro r hr1 hr2; simp at hr1 hr2; omega
    · rw [Finset.disjoint_left]; intro r hr1 hr2; simp at hr1 hr2; omega
  have hB_split : ∀ i : Fin (m₁ + 1),
      (∑ k : Fin (m₂ + 2), tB i k) =
      tB i 0 + tB i (Fin.last (m₂ + 1)) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m₂ + 2) => 0 < k.1 ∧ k.1 < m₂ + 1), tB i k := by
    intro i
    have h0ne : (0 : Fin (m₂ + 2)) ≠ Fin.last (m₂ + 1) := by intro h; have := congrArg Fin.val h; simp at this
    rw [← Finset.sum_pair h0ne, ← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and, true_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      have := k.2; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2; simp [Fin.ext_iff] at hk1 hk2; omega
  have hA_split : ∀ i' : Fin (m₁ + 2),
      (∑ j : Fin (m₁ + 3), tA i' j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => j.1 < i'.1), tA i' j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => i'.1 + 1 < j.1), tA i' j) +
      tA i' i'.castSucc + tA i' i'.succ := by
    intro i'
    have hne : i'.castSucc ≠ i'.succ := by intro h; have := congrArg Fin.val h; simp at this
    rw [add_assoc, ← Finset.sum_pair hne, ← Finset.sum_union, ← Finset.sum_union]
    · congr 1; ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and, true_iff, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ]
      omega
    · rw [Finset.disjoint_left]; intro j hj1 hj2; simp [Fin.ext_iff] at hj1 hj2; omega
    · rw [Finset.disjoint_left]; intro j hj1 hj2; simp [Fin.ext_iff] at hj1 hj2; omega
  have hB0 : ∀ i : Fin (m₁ + 1), tB i 0 = tA i.succ i.succ.castSucc := by
    intro i; simp only [tB, tA]
    congr 2
    · refine hmap_eq _ _ fun t => by
        have h1 := cup1LeftHom_val m₁ (m₂ + 1) i t
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, cup1LeftHom_val, delta_val, Fin.val_succ, Fin.coe_castSucc]
        erw [h1]; split_ifs <;> omega
    · refine hmap_eq _ _ fun t => by
        have h1 := cup1RightHom_val m₁ (m₂ + 1) i ((SimplexCategory.δ 0).toOrderHom t)
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, cup1RightHom_val, Fin.val_succ]
        erw [h1, delta_val, Fin.val_zero]; split_ifs <;> omega
  have hBlast : ∀ i : Fin (m₁ + 1), tB i (Fin.last (m₂ + 1)) = tA i.castSucc i.castSucc.succ := by
    intro i; simp only [tB, tA]
    congr 2
    · refine hmap_eq _ _ fun t => by
        have h1 := cup1LeftHom_val m₁ (m₂ + 1) i t
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, cup1LeftHom_val, delta_val, Fin.coe_castSucc, Fin.val_succ]
        erw [h1]; split_ifs <;> omega
    · refine hmap_eq _ _ fun t => by
        have ht : t.1 < m₂ + 1 := t.2
        have h1 := cup1RightHom_val m₁ (m₂ + 1) i ((SimplexCategory.δ (Fin.last (m₂ + 1))).toOrderHom t)
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, cup1RightHom_val, Fin.coe_castSucc]
        erw [h1, delta_val, Fin.val_last]; split_ifs <;> omega
  have hA_total :
      (∑ i' : Fin (m₁ + 2), ∑ j : Fin (m₁ + 3), tA i' j) =
      (∑ i : Fin (m₁ + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => j.1 < i.succ.1), tA i.succ j) +
      (∑ i : Fin (m₁ + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => i.castSucc.1 + 1 < j.1), tA i.castSucc j) +
      (tA 0 (0 : Fin (m₁ + 2)).castSucc + ∑ i : Fin (m₁ + 1), tA i.succ i.succ.castSucc) +
      ((∑ i : Fin (m₁ + 1), tA i.castSucc i.castSucc.succ) + tA (Fin.last (m₁ + 1)) (Fin.last (m₁ + 1)).succ) := by
    simp_rw [hA_split, Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    · rw [Fin.sum_univ_succ]
      have h0 : Finset.univ.filter (fun j : Fin (m₁ + 3) => j.1 < (0 : Fin (m₁ + 2)).1) = ∅ := by ext j; simp
      rw [h0, Finset.sum_empty, zero_add]
    · rw [Fin.sum_univ_castSucc]
      have hl : Finset.univ.filter (fun j : Fin (m₁ + 3) => (Fin.last (m₁ + 1)).1 + 1 < j.1) = ∅ := by
        ext j; simp; have := j.2; omega
      rw [hl, Finset.sum_empty, add_zero]
    · rw [Fin.sum_univ_succ]
    · rw [Fin.sum_univ_castSucc]
  have hba : tA 0 (0 : Fin (m₁ + 2)).castSucc =
      simpCupCochain S m₂ (m₁ + 1) b a (S.map (eqToHom (by congr 1; omega)) σ) := by
    change a _ * b _ = b (S.map (frontSimplexHom m₂ (m₁ + 1)) (S.map _ σ)) *
      a (S.map (backSimplexHom m₂ (m₁ + 1)) (S.map _ σ))
    rw [mul_comm, ← S.map_comp, ← S.map_comp]
    congr 2
    · refine hmap_eq _ _ fun t => by
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, cup1RightHom_val, frontSimplexHom_val, Fin.val_zero, zero_add]
    · refine hmap_eq _ _ fun t => by
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, delta_val, cup1LeftHom_val, backSimplexHom_val, Fin.val_zero, Fin.coe_castSucc]
        split_ifs <;> omega
  have hab : tA (Fin.last (m₁ + 1)) (Fin.last (m₁ + 1)).succ =
      simpCupCochain S (m₁ + 1) m₂ a b (S.map (eqToHom (by congr 1; omega)) σ) := by
    change a _ * b _ = a (S.map (frontSimplexHom (m₁ + 1) m₂) (S.map _ σ)) *
      b (S.map (backSimplexHom (m₁ + 1) m₂) (S.map _ σ))
    rw [← S.map_comp, ← S.map_comp]
    congr 2
    · refine hmap_eq _ _ fun t => by
        have ht : t.1 < m₁ + 2 := t.2
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToHom_mk_val, delta_val, cup1LeftHom_val, frontSimplexHom_val, Fin.val_last, Fin.val_succ]
        split_ifs <;> omega
  simp_rw [hD_split, hB_split, hB0, hBlast, Finset.sum_add_distrib]
  rw [hA_total, hba, hab]
  generalize (∑ i : Fin (m₁ + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => j.1 < i.succ.1), tA i.succ j) = sL
  generalize (∑ i : Fin (m₁ + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m₁ + 3) => i.castSucc.1 + 1 < j.1), tA i.castSucc j) = sR
  generalize (∑ i : Fin (m₁ + 1), ∑ k ∈ Finset.univ.filter (fun k : Fin (m₂ + 2) => 0 < k.1 ∧ k.1 < m₂ + 1), tB i k) = sM
  generalize (∑ i : Fin (m₁ + 1), tA i.succ i.succ.castSucc) = sB0
  generalize (∑ i : Fin (m₁ + 1), tA i.castSucc i.castSucc.succ) = sBL
  ring_nf
  try simp [CharTwo.two_eq_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.CupOneDef
