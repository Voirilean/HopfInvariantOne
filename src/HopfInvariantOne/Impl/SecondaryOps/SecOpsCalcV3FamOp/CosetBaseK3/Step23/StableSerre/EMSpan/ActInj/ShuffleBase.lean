import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain

/-!
# Eilenberg–Zilber Shuffle Product and Cup-Shuffle Orthogonality

Defines `(p, q)`-shuffles, the Eilenberg–Zilber shuffle product `shuffleChain`, and proves
cup-product orthogonality against normalized cocycles.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain

noncomputable section

/-- A `(p, q)`-shuffle is a boolean sequence of length `p + q` with exactly `p` `false` entries. -/
def IsShuffle (p q : ℕ) (π : Fin (p + q) → Bool) : Prop :=
  (Finset.univ.filter (fun k : Fin (p + q) => π k = false)).card = p

instance (p q : ℕ) (π : Fin (p + q) → Bool) : Decidable (IsShuffle p q π) :=
  inferInstanceAs (Decidable (_ = _))

/-- Number of indices `k < m` where `π k = b`. -/
def shufCount {n : ℕ} (π : Fin n → Bool) (b : Bool) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k.1 < m ∧ π k = b)).card

lemma shufCount_zero {n : ℕ} (π : Fin n → Bool) (b : Bool) : shufCount π b 0 = 0 := by
  simp [shufCount]

lemma shufCount_mono {n : ℕ} (π : Fin n → Bool) (b : Bool) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    shufCount π b m₁ ≤ shufCount π b m₂ := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 h, hk.2⟩

lemma shufCount_le_card {n : ℕ} (π : Fin n → Bool) (b : Bool) (m : ℕ) :
    shufCount π b m ≤ (Finset.univ.filter (fun k : Fin n => π k = b)).card := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.2

lemma shufCount_succ {n : ℕ} (π : Fin n → Bool) (b : Bool) (m : ℕ) (hm : m < n) :
    shufCount π b (m + 1) = shufCount π b m + if π ⟨m, hm⟩ = b then 1 else 0 := by
  let S₁ := Finset.univ.filter (fun k : Fin n => k.1 < m ∧ π k = b)
  let S₂ := Finset.univ.filter (fun k : Fin n => k.1 < m + 1 ∧ π k = b)
  change S₂.card = S₁.card + _
  by_cases hmb : π ⟨m, hm⟩ = b
  · rw [if_pos hmb]
    have hEq : S₂ = insert ⟨m, hm⟩ S₁ := by
      ext k
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · rintro ⟨hk, hpk⟩
        by_cases hkm : k.1 = m
        · exact Or.inl hkm
        · exact Or.inr ⟨by omega, hpk⟩
      · rintro (hkm | ⟨hk, hpk⟩)
        · exact ⟨by omega, by rw [show k = ⟨m, hm⟩ from Fin.ext hkm]; exact hmb⟩
        · exact ⟨by omega, hpk⟩
    have hnotmem : (⟨m, hm⟩ : Fin n) ∉ S₁ := by simp [S₁]
    rw [hEq, Finset.card_insert_of_not_mem hnotmem]
  · rw [if_neg hmb, add_zero]
    congr 1
    ext k
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hk, hpk⟩
      refine ⟨?_, hpk⟩
      by_contra hge
      have hkm : k.1 = m := by omega
      have hkf : k = ⟨m, hm⟩ := Fin.ext hkm
      rw [hkf] at hpk
      exact hmb hpk
    · rintro ⟨hk, hpk⟩
      exact ⟨by omega, hpk⟩

lemma isShuffle_true_card {p q : ℕ} {π : Fin (p + q) → Bool} (hπ : IsShuffle p q π) :
    (Finset.univ.filter (fun k : Fin (p + q) => π k = true)).card = q := by
  have hsum := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin (p + q)))) (p := fun k => π k = false)
  have hfilt : Finset.univ.filter (fun k : Fin (p + q) => ¬ π k = false) =
      Finset.univ.filter (fun k : Fin (p + q) => π k = true) := by
    ext k; simp
  rw [hπ, hfilt, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Left simplicial projection `[p + q] ⟶ [p]` associated to a `(p, q)`-shuffle `π`. -/
def shufMapL {p q : ℕ} (π : Fin (p + q) → Bool) (hπ : IsShuffle p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨shufCount π false m.1, by
      have hle := shufCount_le_card π false m.1
      rw [hπ] at hle; omega⟩,
     fun _ _ h => shufCount_mono π false h⟩

/-- Right simplicial projection `[p + q] ⟶ [q]` associated to a `(p, q)`-shuffle `π`. -/
def shufMapR {p q : ℕ} (π : Fin (p + q) → Bool) (hπ : IsShuffle p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨shufCount π true m.1, by
      have hle := shufCount_le_card π true m.1
      rw [isShuffle_true_card hπ] at hle; omega⟩,
     fun _ _ h => shufCount_mono π true h⟩

/-- The `(p + q)`-simplex in `X × Y` associated to a `(p, q)`-shuffle `π` and `(σ, τ)`. -/
def shufSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}
    (π : Fin (p + q) → Bool) (hπ : IsShuffle p q π)
    (σ : SingSimplex X p) (τ : SingSimplex Y q) : SingSimplex (X × Y) (p + q) :=
  (σ.comp (SimplexCategory.toTop.map (shufMapL π hπ))).prodMk
    (τ.comp (SimplexCategory.toTop.map (shufMapR π hπ)))

/-- The Eilenberg–Zilber shuffle product on mod 2 singular chains. -/
def shuffleChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) :
    SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q) :=
  Finsupp.linearCombination (ZMod 2) fun σ : SingSimplex X p =>
    Finsupp.linearCombination (ZMod 2) fun τ : SingSimplex Y q =>
      ∑ π : Fin (p + q) → Bool,
        if hπ : IsShuffle p q π then Finsupp.single (shufSimplex π hπ σ τ) (1 : ZMod 2) else 0

lemma shuffleChain_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ)
    (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    shuffleChain p q (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ π : Fin (p + q) → Bool,
        if hπ : IsShuffle p q π then Finsupp.single (shufSimplex π hπ σ τ) (1 : ZMod 2) else 0 := by
  simp [shuffleChain]

/-- The canonical identity `(p, q)`-shuffle: `p` `false`s followed by `q` `true`s. -/
def idShuffle (p q : ℕ) : Fin (p + q) → Bool :=
  fun k => decide (p ≤ k.1)

lemma isShuffle_idShuffle (p q : ℕ) : IsShuffle p q (idShuffle p q) := by
  unfold IsShuffle idShuffle
  have hEq : Finset.univ.filter (fun k : Fin (p + q) => decide (p ≤ k.1) = false) =
      (Finset.univ : Finset (Fin p)).map
        ⟨fun i : Fin p => (⟨i.1, by omega⟩ : Fin (p + q)),
          fun _ _ h => Fin.ext (Fin.mk.inj h)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_le,
      Finset.mem_map, Function.Embedding.coeFn_mk, Fin.ext_iff]
    constructor
    · intro hk; exact ⟨⟨k.1, hk⟩, rfl⟩
    · rintro ⟨i, hi⟩; rw [← hi]; exact i.2
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma shufCount_idShuffle_false (p q : ℕ) (m : ℕ) (hm : m ≤ p) :
    shufCount (idShuffle p q) false m = m := by
  induction m with
  | zero => exact shufCount_zero _ _
  | succ m ih =>
    rw [shufCount_succ _ _ m (by omega), ih (by omega)]
    simp [idShuffle, show ¬ p ≤ m by omega]

lemma shufCount_idShuffle_true (p q : ℕ) (m : ℕ) (hm : m ≤ q) :
    shufCount (idShuffle p q) true (p + m) = m := by
  induction m with
  | zero =>
    have h0 : shufCount (idShuffle p q) true p = 0 := by
      simp only [shufCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ ⟨hk, hpk⟩
      simp [idShuffle, show ¬ p ≤ k.1 by omega] at hpk
    simpa using h0
  | succ m ih =>
    rw [show p + (m + 1) = (p + m) + 1 by omega, shufCount_succ _ _ (p + m) (by omega),
      ih (by omega)]
    simp [idShuffle]

/-- Cup-shuffle orthogonality on generators: for normalized cocycles `φ` (when `a ≥ 1`) and `ψ`
(when `b ≥ 1`) with `a + b = p + q`, `⟨π₁* φ ⌣ π₂* ψ, shuffle(σ, τ)⟩ = δ_{a,p} φ(σ) ψ(τ)`. -/
lemma evalCochain_cup_shuffle_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b p q : ℕ} (h : a + b = p + q)
    (φ : SingCochain X a) (ψ : SingCochain Y b)
    (hφ : 1 ≤ a → ∀ {r : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk r),
      ¬ Function.Injective α.toOrderHom → ∀ σ : SingSimplex X r,
        φ (σ.comp (SimplexCategory.toTop.map α)) = 0)
    (hψ : 1 ≤ b → ∀ {r : ℕ} (α : SimplexCategory.mk b ⟶ SimplexCategory.mk r),
      ¬ Function.Injective α.toOrderHom → ∀ τ : SingSimplex Y r,
        ψ (τ.comp (SimplexCategory.toTop.map α)) = 0)
    (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    evalCochain
      (cochainCast h (cupCochain a b (cochainPullback ContinuousMap.fst a φ)
        (cochainPullback ContinuousMap.snd b ψ)))
      (shuffleChain p q (Finsupp.single σ 1) (Finsupp.single τ 1)) =
      if hap : a = p then
        φ (hap ▸ σ) * ψ ((by omega : b = q) ▸ τ)
      else 0 := by
  rw [shuffleChain_single, map_sum]
  have hcomp_toTop : ∀ {Z : Type} [TopologicalSpace Z] {u v w : ℕ}
      (f : SimplexCategory.mk u ⟶ SimplexCategory.mk v)
      (g : SimplexCategory.mk v ⟶ SimplexCategory.mk w) (s : SingSimplex Z w),
      (s.comp (SimplexCategory.toTop.map g)).comp (SimplexCategory.toTop.map f) =
        s.comp (SimplexCategory.toTop.map (f ≫ g)) := by
    intro Z _ u v w f g s
    ext t
    change s ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t)) =
      s ((SimplexCategory.toTop.map (f ≫ g)) t)
    rw [SimplexCategory.toTop.map_comp]; rfl
  have hterm : ∀ (π : Fin (p + q) → Bool) (hπ : IsShuffle p q π),
      evalCochain
        (cochainCast h (cupCochain a b (cochainPullback ContinuousMap.fst a φ)
          (cochainPullback ContinuousMap.snd b ψ)))
        (Finsupp.single (shufSimplex π hπ σ τ) 1) =
      φ (σ.comp (SimplexCategory.toTop.map
        (frontSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk h) ≫ shufMapL π hπ))) *
      ψ (τ.comp (SimplexCategory.toTop.map
        (backSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk h) ≫ shufMapR π hπ))) := by
    intro π hπ
    rw [evalCochain_single, cochainCast_apply]
    change φ (((σ.comp (SimplexCategory.toTop.map (shufMapL π hπ))).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)))).comp
        (SimplexCategory.toTop.map (frontSimplexHom a b))) *
      ψ (((τ.comp (SimplexCategory.toTop.map (shufMapR π hπ))).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk h)))).comp
        (SimplexCategory.toTop.map (backSimplexHom a b))) = _
    rw [hcomp_toTop, hcomp_toTop, hcomp_toTop, hcomp_toTop, Category.assoc, Category.assoc]
  by_cases hap : a = p
  · rw [dif_pos hap]
    subst hap
    have hbq : b = q := by omega
    subst hbq
    rw [Finset.sum_eq_single (idShuffle a b)]
    · rw [dif_pos (isShuffle_idShuffle a b), hterm]
      have hL : frontSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk rfl) ≫
          shufMapL (idShuffle a b) (isShuffle_idShuffle a b) = 𝟙 (SimplexCategory.mk a) := by
        ext x
        change shufCount (idShuffle a b) false x.1 = x.1
        exact shufCount_idShuffle_false a b x.1 (Nat.lt_succ_iff.mp x.2)
      have hR : backSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk rfl) ≫
          shufMapR (idShuffle a b) (isShuffle_idShuffle a b) = 𝟙 (SimplexCategory.mk b) := by
        ext x
        change shufCount (idShuffle a b) true (a + x.1) = x.1
        exact shufCount_idShuffle_true a b x.1 (Nat.lt_succ_iff.mp x.2)
      rw [hL, hR]
      have hid : ∀ {Z : Type} [TopologicalSpace Z] {m : ℕ} (s : SingSimplex Z m),
          s.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk m))) = s := by
        intro Z _ m s; ext t
        change s ((SimplexCategory.toTop.map (𝟙 _)) t) = s t
        rw [SimplexCategory.toTop.map_id]; rfl
      rw [hid σ, hid τ]
    · intro π _ hne
      split_ifs with hπ
      · rw [hterm]
        have hex : ∃ k : Fin (a + b), k.1 < a ∧ π k = true := by
          by_contra hall
          push_neg at hall
          have hsub : (Finset.univ.filter (fun k : Fin (a + b) => k.1 < a)) ⊆
              Finset.univ.filter (fun k : Fin (a + b) => π k = false) := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpk : π k
            · rfl
            · exact absurd hpk (hall k hk)
          have hcard : (Finset.univ.filter (fun k : Fin (a + b) => k.1 < a)).card = a := by
            have := isShuffle_idShuffle a b
            unfold IsShuffle idShuffle at this
            convert this using 2
            ext k; simp
          have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hπ, hcard])
          apply hne
          funext k
          by_cases hk : k.1 < a
          · have hmem : k ∈ Finset.univ.filter (fun k : Fin (a + b) => π k = false) := by
              rw [← hEq]; simp [hk]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            simp [idShuffle, hmem, show ¬ a ≤ k.1 by omega]
          · have hnotmem : k ∉ Finset.univ.filter (fun k : Fin (a + b) => π k = false) := by
              rw [← hEq]; simp [hk]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
            have htrue : π k = true := by cases hpk : π k <;> simp_all
            simp [idShuffle, htrue, show a ≤ k.1 by omega]
        obtain ⟨k, hka, hkt⟩ := hex
        have ha1 : 1 ≤ a := by omega
        have hnotinj : ¬ Function.Injective
            (frontSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk rfl) ≫ shufMapL π hπ).toOrderHom := by
          intro hinj
          let x₁ : Fin ((SimplexCategory.mk a).len + 1) := ⟨k.1, by simp [SimplexCategory.len_mk]; omega⟩
          let x₂ : Fin ((SimplexCategory.mk a).len + 1) := ⟨k.1 + 1, by simp [SimplexCategory.len_mk]; omega⟩
          have hEq := hinj (a₁ := x₁) (a₂ := x₂) (by
            ext
            change shufCount π false k.1 = shufCount π false (k.1 + 1)
            rw [shufCount_succ π false k.1 k.2]
            simp [hkt])
          have := congrArg Fin.val hEq
          simp [x₁, x₂] at this
        rw [hφ ha1 _ hnotinj σ, zero_mul]
      · exact map_zero _
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hap]
    apply Finset.sum_eq_zero
    intro π _
    split_ifs with hπ
    · rw [hterm]
      by_cases hgt : p < a
      · have hnotinj : ¬ Function.Injective
            (frontSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk h) ≫ shufMapL π hπ).toOrderHom := by
          intro hinj
          have := Fintype.card_le_of_injective _ hinj
          simp at this; omega
        rw [hφ (by omega) _ hnotinj σ, zero_mul]
      · have hgt' : q < b := by omega
        have hnotinj : ¬ Function.Injective
            (backSimplexHom a b ≫ eqToHom (congrArg SimplexCategory.mk h) ≫ shufMapR π hπ).toOrderHom := by
          intro hinj
          have := Fintype.card_le_of_injective _ hinj
          simp at this; omega
        rw [hψ (by omega) _ hnotinj τ, mul_zero]
    · exact map_zero _

/-- Bilinear lift of cup-shuffle orthogonality to arbitrary chains `z₁` and `z₂`. -/
theorem evalCochain_cup_shuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b p q : ℕ} (h : a + b = p + q)
    (φ : SingCochain X a) (ψ : SingCochain Y b)
    (hφ : 1 ≤ a → ∀ {r : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk r),
      ¬ Function.Injective α.toOrderHom → ∀ σ : SingSimplex X r,
        φ (σ.comp (SimplexCategory.toTop.map α)) = 0)
    (hψ : 1 ≤ b → ∀ {r : ℕ} (α : SimplexCategory.mk b ⟶ SimplexCategory.mk r),
      ¬ Function.Injective α.toOrderHom → ∀ τ : SingSimplex Y r,
        ψ (τ.comp (SimplexCategory.toTop.map α)) = 0)
    (z₁ : SingChain X p) (z₂ : SingChain Y q) :
    evalCochain
      (cochainCast h (cupCochain a b (cochainPullback ContinuousMap.fst a φ)
        (cochainPullback ContinuousMap.snd b ψ)))
      (shuffleChain p q z₁ z₂) =
      if hap : a = p then
        evalCochain φ (hap ▸ z₁) * evalCochain ψ ((by omega : b = q) ▸ z₂)
      else 0 := by
  let L₁ : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.llcomp (ZMod 2) _ _ _ (evalCochain
      (cochainCast h (cupCochain a b (cochainPullback ContinuousMap.fst a φ)
        (cochainPullback ContinuousMap.snd b ψ))))).comp (shuffleChain p q)
  by_cases hap : a = p
  · rw [dif_pos hap]
    subst hap
    have hbq : b = q := by omega
    subst hbq
    let L₂ : SingChain X a →ₗ[ZMod 2] SingChain Y b →ₗ[ZMod 2] ZMod 2 :=
      LinearMap.mk₂ (ZMod 2)
        (fun w₁ w₂ => evalCochain φ w₁ * evalCochain ψ w₂)
        (fun _ _ _ => by simp [add_mul])
        (fun _ _ _ => by simp; ring)
        (fun _ _ _ => by simp [mul_add])
        (fun _ _ _ => by simp; ring)
    have hEq : L₁ = L₂ := by
      apply Finsupp.lhom_ext'
      intro σ
      apply LinearMap.ext_ring
      apply Finsupp.lhom_ext'
      intro τ
      apply LinearMap.ext_ring
      change evalCochain _ (shuffleChain a b (Finsupp.single σ 1) (Finsupp.single τ 1)) = _
      rw [evalCochain_cup_shuffle_single h φ ψ hφ hψ σ τ, dif_pos rfl]
      simp [L₂]
    exact LinearMap.congr_fun (LinearMap.congr_fun hEq z₁) z₂
  · rw [dif_neg hap]
    have hEq : L₁ = 0 := by
      apply Finsupp.lhom_ext'
      intro σ
      apply LinearMap.ext_ring
      apply Finsupp.lhom_ext'
      intro τ
      apply LinearMap.ext_ring
      change evalCochain _ (shuffleChain p q (Finsupp.single σ 1) (Finsupp.single τ 1)) = 0
      rw [evalCochain_cup_shuffle_single h φ ψ hφ hψ σ τ, dif_neg hap]
    exact LinearMap.congr_fun (LinearMap.congr_fun hEq z₁) z₂

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
