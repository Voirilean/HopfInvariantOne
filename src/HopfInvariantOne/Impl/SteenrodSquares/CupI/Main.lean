import HopfInvariantOne.Specs.SteenrodSquaresCupI

/-!
# Steenrod cup-`i` products: basic properties (card `M4A1`)

This file proves `CupIBasicBundle` for the explicit Steenrod cup-`i` construction
`cupI` of `HopfInvariantOne.Specs.SteenrodSquaresCupI`, following Steenrod (1947)
and Medina-Mardones, arXiv:1810.06505, §9.1.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.CupI

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

/-! ### Elementary `Fin` and `SimplexCategory` helpers -/

private lemma eqToHom_simplex_val {m n : ℕ} (h : m = n) (y : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom y : ℕ) = y.val := by
  subst h
  rfl

private lemma comp_toTop_map {X : Type} [TopologicalSpace X] {a b c : SimplexCategory}
    (σ : C(SimplexCategory.toTopObj c, X)) (f : a ⟶ b) (g : b ⟶ c) :
    (σ.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
      σ.comp (SimplexCategory.toTop.map (f ≫ g)) := by
  rw [ContinuousMap.comp_assoc, Functor.map_comp]
  rfl

/-- Every strictly increasing self-map of `Fin (k+1)` is the identity. -/
private lemma strictMono_fin_self {k : ℕ} {f : Fin (k + 1) → Fin (k + 1)}
    (hf : StrictMono f) : f = id := by
  have hinj : Function.Injective f := hf.injective
  have hle : ∀ i : Fin (k + 1), i.val ≤ (f i).val := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
        have hlt : (f i.castSucc).val < (f i.succ).val :=
          Fin.lt_def.mp (hf (Fin.castSucc_lt_succ i))
        have hb : (i.castSucc : Fin (k + 1)).val = i.val := Fin.coe_castSucc i
        have hs : (i.succ : Fin (k + 1)).val = i.val + 1 := Fin.val_succ i
        omega
  have himage : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsum : ∑ i : Fin (k + 1), (f i).val = ∑ i : Fin (k + 1), i.val := by
    calc ∑ i, (f i).val
        = ∑ j ∈ Finset.univ.image f, j.val := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          exact hinj hxy
      _ = ∑ j : Fin (k + 1), j.val := by rw [himage]
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), i.val = (f i).val :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum.symm
  funext i
  exact Fin.ext (heq i (Finset.mem_univ i)).symm

/-- Every strictly increasing map `Fin (n+1) → Fin (m+1)` with `m = n` is the
canonical order-preserving bijection. -/
private lemma strictMono_fin_cast_eq {m n : ℕ} (h : m = n)
    {s : Fin (n + 1) → Fin (m + 1)} (hs : StrictMono s) :
    s = fun i : Fin (n + 1) => (⟨i.val, by omega⟩ : Fin (m + 1)) := by
  let c : Fin (m + 1) → Fin (n + 1) := fun x => ⟨x.val, by omega⟩
  have hc : StrictMono c := by
    intro a b hab
    exact Fin.lt_def.mpr (Fin.lt_def.mp hab)
  have hcs : StrictMono (fun i => c (s i)) := fun a b hab => hc (hs hab)
  have hid : ∀ i, c (s i) = i := by
    intro i
    exact congrFun (strictMono_fin_self hcs) i
  funext i
  apply Fin.ext
  have hval := congrArg Fin.val (hid i)
  simpa [c] using hval

/-! ### The `i = 0` subsets and faces -/

private lemma cupIFirstSet_zero_eq_Iic {n : ℕ} (s : Fin 1 → Fin (n + 1)) :
    cupIFirstSet 0 n s = Finset.Iic (s 0) := by
  ext x
  simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  constructor
  · intro h
    rcases h with h | h | h
    · exact h
    · rcases h with ⟨j, _⟩
      exact Fin.elim0 j
    · rcases h with ⟨hodd, _⟩
      rcases hodd with ⟨k, hk⟩
      omega
  · intro h
    exact Or.inl h

private lemma cupISecondSet_zero_eq_Ici {n : ℕ} (s : Fin 1 → Fin (n + 1)) :
    cupISecondSet 0 n s = Finset.Ici (s 0) := by
  ext x
  simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
  constructor
  · intro h
    rcases h with h | h
    · rcases h with ⟨j, _⟩
      exact Fin.elim0 j
    · exact h.2
  · intro h
    right
    refine ⟨⟨0, rfl⟩, ?_⟩
    simpa using h

private lemma cupIFirstSet_zero_card_eq {n : ℕ} (s : Fin 1 → Fin (n + 1)) :
    (cupIFirstSet 0 n s).card = (s 0).val + 1 := by
  rw [cupIFirstSet_zero_eq_Iic, Fin.card_Iic]

private lemma cupISecondSet_zero_card_eq {n : ℕ} (s : Fin 1 → Fin (n + 1)) :
    (cupISecondSet 0 n s).card = (n + 1) - (s 0).val := by
  rw [cupISecondSet_zero_eq_Ici, Fin.card_Ici]

private lemma faceOfSubset_eq_front {p q : ℕ} (A : Finset (Fin (p + q + 1)))
    (c : Fin (p + q + 1)) (hAeq : A = Finset.Iic c) (hc : c.val = p)
    (hA : A.card = p + 1) :
    faceOfSubset A hA = frontFaceMap p q := by
  let f : Fin (p + 1) → Fin (p + q + 1) := fun i => ⟨i.val, by omega⟩
  have hfs : ∀ i : Fin (p + 1), f i ∈ A := by
    intro i
    rw [hAeq, Finset.mem_Iic]
    apply Fin.le_iff_val_le_val.mpr
    simp only [f, hc]
    have hi := i.isLt
    omega
  have hmono : StrictMono f := by
    intro a b hab
    apply Fin.lt_def.mpr
    simpa [f] using Fin.lt_def.mp hab
  have h := Finset.orderEmbOfFin_unique hA (s := A) (f := f) hfs hmono
  have hval : ∀ i : Fin (p + 1), (A.orderEmbOfFin hA i).val = i.val := by
    intro i
    have hi := congrFun h i
    rw [← hi]
  have hmor : SimplexCategory.mkHom (A.orderEmbOfFin hA).toOrderHom =
      frontSimplexHom p q := by
    ext i
    simpa [frontSimplexHom] using hval i
  simp only [faceOfSubset, frontFaceMap]
  rw [hmor]

private lemma faceOfSubset_eq_back {p q : ℕ} (A : Finset (Fin (p + q + 1)))
    (c : Fin (p + q + 1)) (hAeq : A = Finset.Ici c) (hc : c.val = p)
    (hB : A.card = q + 1) :
    faceOfSubset A hB = backFaceMap p q := by
  let f : Fin (q + 1) → Fin (p + q + 1) := fun j => ⟨p + j.val, by omega⟩
  have hfs : ∀ j : Fin (q + 1), f j ∈ A := by
    intro j
    rw [hAeq, Finset.mem_Ici]
    apply Fin.le_iff_val_le_val.mpr
    simp only [f, hc]
    omega
  have hmono : StrictMono f := by
    intro a b hab
    apply Fin.lt_def.mpr
    simp only [f]
    have := Fin.lt_def.mp hab
    omega
  have h := Finset.orderEmbOfFin_unique hB (s := A) (f := f) hfs hmono
  have hval : ∀ j : Fin (q + 1), (A.orderEmbOfFin hB j).val = p + j.val := by
    intro j
    have hj := congrFun h j
    rw [← hj]
  have hmor : SimplexCategory.mkHom (A.orderEmbOfFin hB).toOrderHom =
      backSimplexHom p q := by
    ext j
    simpa [backSimplexHom] using hval j
  simp only [faceOfSubset, backFaceMap]
  rw [hmor]

/-! ### The `i = n` subsets and faces -/

private lemma cupIFirstSet_id_univ (n m : ℕ) (h : m = n) :
    cupIFirstSet n m (fun i : Fin (n + 1) => (⟨i.val, by omega⟩ : Fin (m + 1))) =
      Finset.univ := by
  ext x
  simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hxle : x.val ≤ n := by
    have hxlt := x.isLt
    omega
  by_cases hx0 : x.val = 0
  · left
    apply Fin.le_iff_val_le_val.mpr
    change x.val ≤ 0
    omega
  · have hxpos : 0 < x.val := Nat.pos_of_ne_zero hx0
    by_cases hlast : x.val = n ∧ Odd n
    · right; right
      refine ⟨hlast.2, ?_⟩
      apply Fin.le_iff_val_le_val.mpr
      change n ≤ x.val
      omega
    · by_cases hvodd : Odd x.val
      · have hvlt : x.val < n := by
          have hne : x.val ≠ n := by
            intro hvn
            exact hlast ⟨hvn, by simpa [hvn] using hvodd⟩
          omega
        refine Or.inr (Or.inl ?_)
        refine ⟨⟨x.val, hvlt⟩, hvodd, ?_, ?_⟩
        · apply Fin.le_iff_val_le_val.mpr
          change x.val ≤ x.val
          exact le_rfl
        · apply Fin.le_iff_val_le_val.mpr
          change x.val ≤ x.val + 1
          omega
      · have hveven : Even x.val := Nat.not_odd_iff_even.mp hvodd
        obtain ⟨r, hr⟩ := hveven
        have hvlt : x.val - 1 < n := by omega
        have hjodd : Odd (x.val - 1) := ⟨r - 1, by omega⟩
        refine Or.inr (Or.inl ?_)
        refine ⟨⟨x.val - 1, hvlt⟩, hjodd, ?_, ?_⟩
        · apply Fin.le_iff_val_le_val.mpr
          change x.val - 1 ≤ x.val
          omega
        · apply Fin.le_iff_val_le_val.mpr
          change x.val ≤ (x.val - 1) + 1
          omega

private lemma cupISecondSet_id_univ (n m : ℕ) (h : m = n) :
    cupISecondSet n m (fun i : Fin (n + 1) => (⟨i.val, by omega⟩ : Fin (m + 1))) =
      Finset.univ := by
  ext x
  simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hxle : x.val ≤ n := by
    have hxlt := x.isLt
    omega
  by_cases hlast : x.val = n ∧ Even n
  · right
    refine ⟨hlast.2, ?_⟩
    apply Fin.le_iff_val_le_val.mpr
    change n ≤ x.val
    omega
  · by_cases hveven : Even x.val
    · have hvlt : x.val < n := by
        have hne : x.val ≠ n := by
          intro hvn
          exact hlast ⟨hvn, by simpa [hvn] using hveven⟩
        omega
      refine Or.inl ?_
      refine ⟨⟨x.val, hvlt⟩, hveven, ?_, ?_⟩
      · apply Fin.le_iff_val_le_val.mpr
        change x.val ≤ x.val
        exact le_rfl
      · apply Fin.le_iff_val_le_val.mpr
        change x.val ≤ x.val + 1
        omega
    · have hvod : Odd x.val := Nat.not_even_iff_odd.mp hveven
      obtain ⟨k, hk⟩ := hvod
      have hvlt : x.val - 1 < n := by omega
      have hjeven : Even (x.val - 1) := ⟨k, by omega⟩
      refine Or.inl ?_
      refine ⟨⟨x.val - 1, hvlt⟩, hjeven, ?_, ?_⟩
      · apply Fin.le_iff_val_le_val.mpr
        change x.val - 1 ≤ x.val
        omega
      · apply Fin.le_iff_val_le_val.mpr
        change x.val ≤ (x.val - 1) + 1
        omega

private lemma faceOfSubset_eq_cast {m n : ℕ} (hm : m = n)
    (A : Finset (Fin (m + 1))) (hAuniv : A = Finset.univ)
    (hA : A.card = n + 1) :
    faceOfSubset A hA =
      SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hm.symm)) := by
  let f : Fin (n + 1) → Fin (m + 1) := fun i => ⟨i.val, by omega⟩
  have hfs : ∀ i : Fin (n + 1), f i ∈ A := by
    intro i
    rw [hAuniv]
    exact Finset.mem_univ _
  have hmono : StrictMono f := by
    intro a b hab
    apply Fin.lt_def.mpr
    simpa [f] using Fin.lt_def.mp hab
  have h := Finset.orderEmbOfFin_unique hA (s := A) (f := f) hfs hmono
  have hval : ∀ i : Fin (n + 1), (A.orderEmbOfFin hA i).val = i.val := by
    intro i
    have hi := congrFun h i
    rw [← hi]
  have hmor : SimplexCategory.mkHom (A.orderEmbOfFin hA).toOrderHom =
      eqToHom (congrArg SimplexCategory.mk hm.symm) := by
    ext i
    rw [eqToHom_simplex_val hm.symm i]
    simpa [SimplexCategory.mkHom] using hval i
  simp only [faceOfSubset]
  rw [hmor]

private lemma square_self_zmod_two (a : ZMod 2) : a * a = a := by
  fin_cases a <;> decide

/-! ### The four basic properties -/

private lemma aw (p q : ℕ) {X : Type} [TopologicalSpace X]
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    cupI 0 p q φ ψ = cupCochain p q φ ψ := by
  ext σ
  change cupICochain 0 p q φ ψ σ =
    φ (σ.comp (frontFaceMap p q)) * ψ (σ.comp (backFaceMap p q))
  unfold cupICochain
  let s₀ : Fin (0 + 1) → Fin (p + q - 0 + 1) := fun _ => ⟨p, by omega⟩
  have hs₀ : StrictMono s₀ := by
    intro a b hab
    have ha := a.isLt
    omega
  have hA₀ : (cupIFirstSet 0 (p + q - 0) s₀).card = p + 1 := by
    rw [cupIFirstSet_zero_card_eq]
  have hB₀ : (cupISecondSet 0 (p + q - 0) s₀).card = q + 1 := by
    rw [cupISecondSet_zero_card_eq]
    change (p + q - 0 + 1) - p = q + 1
    omega
  rw [Finset.sum_eq_single s₀]
  · rw [dif_pos hs₀, dif_pos hA₀, dif_pos hB₀]
    have hcval : (s₀ 0).val = p := rfl
    have hfaceA : faceOfSubset (cupIFirstSet 0 (p + q - 0) s₀) hA₀ =
        frontFaceMap p q :=
      faceOfSubset_eq_front _ (s₀ 0) (cupIFirstSet_zero_eq_Iic s₀) hcval hA₀
    have hfaceB : faceOfSubset (cupISecondSet 0 (p + q - 0) s₀) hB₀ =
        backFaceMap p q :=
      faceOfSubset_eq_back _ (s₀ 0) (cupISecondSet_zero_eq_Ici s₀) hcval hB₀
    rw [hfaceA, hfaceB]
  · intro b _ hne
    by_cases hs : StrictMono b
    · by_cases hA : (cupIFirstSet 0 (p + q - 0) b).card = p + 1
      · exfalso
        have hbval : (b 0).val = p := by
          have hcard := cupIFirstSet_zero_card_eq b
          omega
        have hb0 : b 0 = s₀ 0 := by
          apply Fin.ext
          exact hbval
        have hbeq : b = s₀ := by
          funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          exact hb0
        exact hne hbeq
      · rw [dif_pos hs, dif_neg hA]
    · rw [dif_neg hs]
  · intro hnot
    exact absurd (Finset.mem_univ s₀) hnot

private lemma naturality (i p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (φ : SingCochain Y p) (ψ : SingCochain Y q) :
    cupI i p q (cochainPullback f p φ) (cochainPullback f q ψ) =
      cochainPullback f (p + q - i) (cupI i p q φ ψ) := by
  ext σ
  change cupICochain i p q (cochainPullback f p φ) (cochainPullback f q ψ) σ =
    cupICochain i p q φ ψ (f.comp σ)
  unfold cupICochain
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp [cochainPullback, ContinuousMap.comp_assoc]

private lemma sq_zero_cochain (n : ℕ) {X : Type} [TopologicalSpace X]
    (φ : SingCochain X n) :
    cochainCast (by omega : n + n - n = n) (cupI n n n φ φ) = φ := by
  ext σ
  rw [cochainCast_apply]
  let h : n + n - n = n := Nat.add_sub_cancel n n
  let e : C(StdSimplex (n + n - n), StdSimplex n) :=
    SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h))
  let τ : SingSimplex X (n + n - n) := σ.comp e
  change cupICochain n n n φ φ τ = φ σ
  unfold cupICochain
  let s₀ : Fin (n + 1) → Fin (n + n - n + 1) := fun i => ⟨i.val, by omega⟩
  have hs₀ : StrictMono s₀ := by
    intro a b hab
    apply Fin.lt_def.mpr
    exact Fin.lt_def.mp hab
  have hAset : cupIFirstSet n (n + n - n) s₀ = Finset.univ :=
    cupIFirstSet_id_univ n (n + n - n) h
  have hBset : cupISecondSet n (n + n - n) s₀ = Finset.univ :=
    cupISecondSet_id_univ n (n + n - n) h
  have hA₀ : (cupIFirstSet n (n + n - n) s₀).card = n + 1 := by
    rw [hAset, Finset.card_univ, Fintype.card_fin]
    omega
  have hB₀ : (cupISecondSet n (n + n - n) s₀).card = n + 1 := by
    rw [hBset, Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_eq_single s₀]
  · rw [dif_pos hs₀, dif_pos hA₀, dif_pos hB₀]
    have hfaceA : faceOfSubset (cupIFirstSet n (n + n - n) s₀) hA₀ =
        SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h.symm)) :=
      faceOfSubset_eq_cast h _ hAset hA₀
    have hfaceB : faceOfSubset (cupISecondSet n (n + n - n) s₀) hB₀ =
        SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h.symm)) :=
      faceOfSubset_eq_cast h _ hBset hB₀
    have hcomp : τ.comp (SimplexCategory.toTop.map
        (eqToHom (congrArg SimplexCategory.mk h.symm))) = σ := by
      change (σ.comp e).comp (SimplexCategory.toTop.map
        (eqToHom (congrArg SimplexCategory.mk h.symm))) = σ
      change (σ.comp (SimplexCategory.toTop.map
        (eqToHom (congrArg SimplexCategory.mk h)))).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h.symm))) = σ
      rw [comp_toTop_map σ (eqToHom (congrArg SimplexCategory.mk h.symm))
        (eqToHom (congrArg SimplexCategory.mk h))]
      have hcat : eqToHom (congrArg SimplexCategory.mk h.symm) ≫
          eqToHom (congrArg SimplexCategory.mk h) = 𝟙 (SimplexCategory.mk n) := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      rw [hcat, SimplexCategory.toTop.map_id]
      change σ.comp (ContinuousMap.id _) = σ
      exact ContinuousMap.comp_id σ
    rw [hfaceA, hfaceB, hcomp]
    exact square_self_zmod_two (φ σ)
  · intro b _ hne
    by_cases hs : StrictMono b
    · have hbeq : b = s₀ := strictMono_fin_cast_eq h hs
      exact absurd hbeq hne
    · rw [dif_neg hs]
  · intro hnot
    exact absurd (Finset.mem_univ s₀) hnot

private lemma zero_of_gt (i p q : ℕ) (hgt : p + q < i)
    {X : Type} [TopologicalSpace X] (φ : SingCochain X p) (ψ : SingCochain X q) :
    cupI i p q φ ψ = 0 := by
  ext σ
  change cupICochain i p q φ ψ σ = 0
  unfold cupICochain
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : StrictMono s
  · exfalso
    have h1 : (0 : Fin (i + 1)) < ⟨1, by omega⟩ := by
      apply Fin.lt_def.mpr
      simp
    have hlt := hs h1
    have hv := Fin.lt_def.mp hlt
    have hb := (s ⟨1, by omega⟩).isLt
    omega
  · rw [dif_neg hs]

/-- Card `M4A1`: basic cochain-level properties of Steenrod's cup-`i` products. -/
theorem cupIBasicBundle : CupIBasicBundle where
  aw := aw
  natural := naturality
  sq_zero_cochain := sq_zero_cochain
  zero_of_gt := zero_of_gt

end HopfInvariantOne.Impl.SteenrodSquares.CupI
