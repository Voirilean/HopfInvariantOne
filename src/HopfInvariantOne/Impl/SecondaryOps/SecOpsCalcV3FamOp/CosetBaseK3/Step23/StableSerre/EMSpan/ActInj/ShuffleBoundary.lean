import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleLeftFace

/-!
# Boundary Formula for the Shuffle Product and Cohomology–Cycle Cup Pairing

Proves the mod 2 Eilenberg–Zilber Leibniz rule `isCycle_shuffleChain` and lifts
cup-shuffle orthogonality to mod 2 singular cohomology (`evalCohomLinear_cup_shuffle`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleLeftFace

noncomputable section

private lemma involution_sum_zero {α M : Type*} [DecidableEq α] [AddCommGroup M]
    (h2 : ∀ m : M, m + m = 0) (S : Finset α) (f : α → α) (g : α → M)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) (hg : ∀ x ∈ S, g (f x) = g x) :
    ∑ x ∈ S, g x = 0 := by
  generalize hcard : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      have hfx : f x ∈ S := hmem x hx
      have hneq : f x ≠ x := hne x hx
      have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hneq, hfx⟩
      let S' := (S.erase x).erase (f x)
      have hS'_card : S'.card < k := by
        rw [← hcard]
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx'
        have h3 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hsum_eq : ∑ y ∈ S, g y = g x + g (f x) + ∑ y ∈ S', g y := by
        rw [← Finset.add_sum_erase S g hx, ← Finset.add_sum_erase (S.erase x) g hfx', ← add_assoc]
      rw [hsum_eq, hg x hx, h2 (g x), zero_add]
      apply ih S'.card hS'_card S'
      · intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro h; apply hy2.1; rw [← hinv y hy2.2, h, hinv x hx]
        · intro h; apply hy1.1; rw [← hinv y hy2.2, h]
      · intro y hy; exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      · intro y hy; exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      · intro y hy; exact hg y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      · rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.sum_empty]

private lemma shufCount_swap {m : ℕ} (π : Fin m → Bool) (i : Fin (m + 1))
    (h0 : 0 < i.1) (hn : i.1 < m) (b : Bool) (r : ℕ) (hr : r ≠ i.1) :
    shufCount (π ∘ Equiv.swap (⟨i.1 - 1, by omega⟩ : Fin m) ⟨i.1, hn⟩) b r =
      shufCount π b r := by
  let a : Fin m := ⟨i.1 - 1, by omega⟩
  let c : Fin m := ⟨i.1, hn⟩
  let e := Equiv.swap a c
  have ha : a.1 = i.1 - 1 := rfl
  have hc : c.1 = i.1 := rfl
  have he_inv : ∀ k, e (e k) = k := fun k => by simp [e]
  change (Finset.univ.filter (fun k : Fin m => k.1 < r ∧ π (e k) = b)).card =
    (Finset.univ.filter (fun k : Fin m => k.1 < r ∧ π k = b)).card
  refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨?_, hk.2⟩
    by_cases h1 : k = a
    · rw [h1]; simp only [e, Equiv.swap_apply_left, hc]
      have hka : a.1 < r := h1 ▸ hk.1; omega
    · by_cases h2 : k = c
      · rw [h2]; simp only [e, Equiv.swap_apply_right, ha]
        have hkc : c.1 < r := h2 ▸ hk.1; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hk.1
  · intro _ _ _ _ h; exact e.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨e k, ?_, he_inv k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_inv]
    refine ⟨?_, hk.2⟩
    by_cases h1 : k = a
    · rw [h1]; simp only [e, Equiv.swap_apply_left, hc]
      have hka : a.1 < r := h1 ▸ hk.1; omega
    · by_cases h2 : k = c
      · rw [h2]; simp only [e, Equiv.swap_apply_right, ha]
        have hkc : c.1 < r := h2 ▸ hk.1; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hk.1

private lemma isShuffle_swap {p q : ℕ} (π : Fin (p + q) → Bool)
    (a b : Fin (p + q)) (hπ : IsShuffle p q π) :
    IsShuffle p q (π ∘ Equiv.swap a b) := by
  unfold IsShuffle at hπ ⊢
  trans (Finset.univ.filter (fun k : Fin (p + q) => π k = false)).card
  · refine Finset.card_bij (fun k _ => Equiv.swap a b k) ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro _ _ _ _ h; exact (Equiv.swap a b).injective h
    · intro k hk; exact ⟨Equiv.swap a b k, by simpa using hk, by simp⟩
  · exact hπ

private def flipShuf {p q : ℕ} (π : Fin (p + q) → Bool) : Fin (q + p) → Bool :=
  fun k => !(π ⟨k.1, by omega⟩)

private lemma shufCount_flip {p q : ℕ} (π : Fin (p + q) → Bool) (b : Bool) (m : ℕ) :
    shufCount (flipShuf π) b m = shufCount π (!b) m := by
  unfold shufCount flipShuf
  refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, by rw [← hk.2, Bool.not_not]⟩
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk.1, by rw [hk.2, Bool.not_not]⟩, Fin.ext rfl⟩

private lemma isShuffle_flip {p q : ℕ} (π : Fin (p + q) → Bool) :
    IsShuffle q p (flipShuf π) ↔ IsShuffle p q π := by
  have h1 : (Finset.univ.filter (fun k : Fin (q + p) => flipShuf π k = false)).card =
      (Finset.univ.filter (fun k : Fin (p + q) => π k = true)).card := by
    have hsf := shufCount_flip π false (q + p)
    rw [shufCount_eq_total] at hsf
    have h2 : shufCount π (!false) (q + p) = shufCount π true (p + q) := by
      unfold shufCount; simp [show q + p = p + q by omega]
    rw [h2, shufCount_eq_total] at hsf
    exact hsf
  constructor
  · intro h
    have hq : (Finset.univ.filter (fun k : Fin (p + q) => π k = true)).card = q := by rw [← h1]; exact h
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin (p + q)))) (p := fun k => π k = false)
    have hfilt : Finset.univ.filter (fun k : Fin (p + q) => ¬ π k = false) =
        Finset.univ.filter (fun k : Fin (p + q) => π k = true) := by ext k; simp
    rw [hfilt, hq, Finset.card_univ, Fintype.card_fin] at hsum; unfold IsShuffle; omega
  · intro h; unfold IsShuffle; rw [h1]; exact isShuffle_true_card h

private lemma castChain_id {Z : Type} [TopologicalSpace Z] (m : ℕ) (h : m = m) (z : SingChain Z m) :
    Finsupp.linearCombination (ZMod 2)
      (fun η : SingSimplex Z m => Finsupp.single (η.comp (SimplexCategory.toTop.map
        (eqToHom (congrArg SimplexCategory.mk h)))) (1 : ZMod 2)) z = z := by
  have hl : Finsupp.linearCombination (ZMod 2)
      (fun η : SingSimplex Z m => Finsupp.single (η.comp (SimplexCategory.toTop.map
        (eqToHom (congrArg SimplexCategory.mk h)))) (1 : ZMod 2)) = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro η
    apply LinearMap.ext; intro r
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      LinearMap.id_apply, eqToHom_refl]
    have hη : η.comp (SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk m))) = η := by
      rw [CategoryTheory.Functor.map_id]; apply ContinuousMap.ext; intro t; rfl
    rw [hη, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
  exact LinearMap.congr_fun hl z

private lemma cast_eq_castChain {Z : Type} [TopologicalSpace Z] {m n : ℕ} (h : m = n)
    (w : SingChain Z m) :
    (h ▸ w) = Finsupp.linearCombination (ZMod 2)
      (fun η => Finsupp.single (η.comp (SimplexCategory.toTop.map
        (eqToHom (congrArg SimplexCategory.mk h.symm)))) (1 : ZMod 2)) w := by
  subst h; exact (castChain_id m rfl w).symm

private lemma succAbove_eqToHom {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (i : Fin (m₁ + 2)) (k : Fin (m₁ + 1)) :
    ((⟨i.1, by omega⟩ : Fin (m₂ + 2)).succAbove
      ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom k)).1 = (i.succAbove k).1 := by
  subst h; rfl

private lemma leftFace_sum_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p' q : ℕ) (σ : SingSimplex X (p' + 1)) (τ : SingSimplex Y q)
    (SL : Finset ((Fin (p' + 1 + q) → Bool) × Fin (p' + 1 + q + 1)))
    (hSL : ∀ x, x ∈ SL ↔ IsLeftFace p' q (fun k => x.1 ⟨k.1, by omega⟩, ⟨x.2.1, by omega⟩)) :
    (∑ x ∈ SL,
      if hπ : IsShuffle (p' + 1) q x.1 then
        Finsupp.single ((shufSimplex x.1 hπ σ τ).comp
          (faceMapCast (by omega : p' + 1 + q = p' + q + 1) x.2)) (1 : ZMod 2)
      else 0) =
      shuffleChain p' q (chainBoundary X p' (Finsupp.single σ 1)) (Finsupp.single τ 1) := by
  rw [chainBoundary_single, map_sum, LinearMap.sum_apply]
  simp_rw [shuffleChain_single]
  rw [← Fintype.sum_prod_type']
  let T : Finset ((Fin (p' + q) → Bool) × Fin (p' + 2)) :=
    Finset.univ.filter (fun y => IsShuffle p' q y.1)
  have hRHS :
      (∑ y : Fin (p' + 2) × (Fin (p' + q) → Bool),
        if hπ : IsShuffle p' q y.2 then
          Finsupp.single (shufSimplex y.2 hπ (σ.comp (faceMap y.1)) τ) (1 : ZMod 2)
        else 0) =
      ∑ y ∈ T,
        if hπ : IsShuffle p' q y.1 then
          Finsupp.single (shufSimplex y.1 hπ (σ.comp (faceMap y.2)) τ) (1 : ZMod 2)
        else 0 := by
    rw [Finset.sum_filter]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun y => by by_cases h : IsShuffle p' q y.2 <;> simp [h])
  rw [hRHS]
  let castPair : (Fin (p' + 1 + q) → Bool) × Fin (p' + 1 + q + 1) →
      (Fin (p' + q + 1) → Bool) × Fin (p' + q + 2) :=
    fun x => (fun k => x.1 ⟨k.1, by omega⟩, ⟨x.2.1, by omega⟩)
  let toF : ∀ x ∈ SL, (Fin (p' + q) → Bool) × Fin (p' + 2) := fun x hx =>
    have hlf := (hSL x).mp hx
    let y := castPair x
    (delShuf y.1 y.2, ⟨shufCount y.1 false y.2.1, by
      have hle := shufCount_le_card y.1 false y.2.1; rw [hlf.1] at hle; omega⟩)
  refine Finset.sum_bij toF ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isLeftFace_del_isShuffle ((hSL x).mp hx)⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hcp := isLeftFace_inj ((hSL x₁).mp hx₁) ((hSL x₂).mp hx₂)
      (congrArg Prod.fst heq) (congrArg (fun z => z.2.1) heq)
    rcases Prod.mk.inj hcp with ⟨h1, h2⟩
    ext k
    · exact congrFun h1 ⟨k.1, by omega⟩
    · exact Fin.mk.inj h2
  · intro y hy
    have hπ' : IsShuffle p' q y.1 := (Finset.mem_filter.mp hy).2
    obtain ⟨z, hzlf, hzdel, hzcnt⟩ := isLeftFace_surj y.1 hπ' y.2
    let x : (Fin (p' + 1 + q) → Bool) × Fin (p' + 1 + q + 1) :=
      (fun k => z.1 ⟨k.1, by omega⟩, ⟨z.2.1, by omega⟩)
    have hx_mem : x ∈ SL := (hSL x).mpr (by convert hzlf)
    refine ⟨x, hx_mem, ?_⟩
    ext k
    · exact congrFun hzdel k
    · exact hzcnt
  · intro x hx
    have hlf := (hSL x).mp hx
    have hπ : IsShuffle (p' + 1) q x.1 := by
      unfold IsShuffle
      trans (Finset.univ.filter (fun k : Fin (p' + q + 1) => x.1 ⟨k.1, by omega⟩ = false)).card
      · refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
        · intro k hk; simpa using hk
        · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro k hk; exact ⟨⟨k.1, by omega⟩, by simpa using hk, Fin.ext rfl⟩
      · exact hlf.1
    have hπ' := isLeftFace_del_isShuffle hlf
    rw [dif_pos hπ, dif_pos hπ']
    congr 1
    exact isLeftFace_simplex_eq σ τ x.1 hπ x.2 hlf

set_option maxHeartbeats 800000 in
/-- Boundary of a single shuffle product `shuffleChain p q (single σ 1) (single τ 1)`
along `p + q = n + 1`. -/
private lemma rightFace_sum_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q' : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y (q' + 1))
    (SR : Finset ((Fin (p + (q' + 1)) → Bool) × Fin (p + (q' + 1) + 1)))
    (hSR : ∀ x, x ∈ SR ↔ IsLeftFace q' p (fun k => (!x.1 ⟨k.1, by omega⟩), ⟨x.2.1, by omega⟩)) :
    (∑ x ∈ SR,
      if hπ : IsShuffle p (q' + 1) x.1 then
        Finsupp.single ((shufSimplex x.1 hπ σ τ).comp
          (faceMapCast (by omega : p + (q' + 1) = p + q' + 1) x.2)) (1 : ZMod 2)
      else 0) =
    shuffleChain p q' (Finsupp.single σ 1) (chainBoundary Y q' (Finsupp.single τ 1)) := by
  classical
  let swapPush : SingChain (Y × X) (q' + p) →ₗ[ZMod 2] SingChain (X × Y) (p + q') :=
    Finsupp.linearCombination (ZMod 2) fun η =>
      Finsupp.single ((ContinuousMap.prodSwap.comp η).comp
        (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))))) (1 : ZMod 2)
  let SL_rev : Finset ((Fin (q' + 1 + p) → Bool) × Fin (q' + 1 + p + 1)) :=
    Finset.univ.filter fun y => IsLeftFace q' p (fun k => y.1 ⟨k.1, by omega⟩, ⟨y.2.1, by omega⟩)
  have hSR_swap :
      (∑ x ∈ SR, if hπ : IsShuffle p (q' + 1) x.1 then
        Finsupp.single ((shufSimplex x.1 hπ σ τ).comp
          (faceMapCast (by omega : p + (q' + 1) = p + q' + 1) x.2)) (1 : ZMod 2) else 0) =
      swapPush (∑ y ∈ SL_rev, if hπ : IsShuffle (q' + 1) p y.1 then
        Finsupp.single ((shufSimplex y.1 hπ τ σ).comp
          (faceMapCast (by omega : q' + 1 + p = q' + p + 1) y.2)) (1 : ZMod 2) else 0) := by
    rw [map_sum]
    refine Finset.sum_bij (fun x _ => (flipShuf x.1, ⟨x.2.1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hSR] at hx
      simp only [SL_rev, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
    · intro x₁ _ x₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      ext k
      · have hk := congrFun h1 ⟨k.1, by omega⟩
        simp only [flipShuf, Bool.not_inj_iff] at hk; exact hk
      · exact Fin.mk.inj h2
    · intro y hy
      simp only [SL_rev, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let π : Fin (p + (q' + 1)) → Bool := fun k => (!y.1 ⟨k.1, by omega⟩)
      refine ⟨(π, ⟨y.2.1, by omega⟩), ?_, ?_⟩
      · rw [hSR]
        simpa [π] using hy
      · ext k <;> [simp [flipShuf, π]; rfl]
    · intro x hx
      have hfl_card : (Finset.univ.filter (fun k : Fin (q' + p + 1) => (!x.1 ⟨k.1, by omega⟩) = false)).card = q' + 1 :=
        ((hSR x).mp hx).1
      have hπ' : IsShuffle (q' + 1) p (flipShuf x.1) := by
        unfold IsShuffle
        trans (Finset.univ.filter (fun k : Fin (q' + p + 1) => (!x.1 ⟨k.1, by omega⟩) = false)).card
        · refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
          · intro k hk; simpa [flipShuf] using hk
          · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro k hk; exact ⟨⟨k.1, by omega⟩, by simpa [flipShuf] using hk, Fin.ext rfl⟩
        · exact hfl_card
      have hπ : IsShuffle p (q' + 1) x.1 := (isShuffle_flip x.1).mp hπ'
      rw [dif_pos hπ, dif_pos hπ']
      simp only [swapPush, Finsupp.linearCombination_single, one_smul]
      congr 1
      have hL : (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk (by omega : p + q' + 1 = p + (q' + 1)))) ≫
          shufMapL x.1 hπ =
          (eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p)) ≫
            SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫
            eqToHom (congrArg SimplexCategory.mk (by omega : q' + p + 1 = q' + 1 + p))) ≫
          shufMapR (flipShuf x.1) hπ' := by
        ext m
        change shufCount x.1 false
            ((eqToHom (congrArg SimplexCategory.mk (by omega : p + q' + 1 = p + (q' + 1)))).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (p + q' + 2)).succAbove m)).1 =
          shufCount (flipShuf x.1) true
            ((eqToHom (congrArg SimplexCategory.mk (by omega : q' + p + 1 = q' + 1 + p))).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (q' + p + 2)).succAbove
                ((eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))).toOrderHom m))).1
        rw [eqToHom_toOrderHom_val (by omega : p + q' + 1 = p + (q' + 1)),
            eqToHom_toOrderHom_val (by omega : q' + p + 1 = q' + 1 + p),
            shufCount_flip, Bool.not_true,
            succAbove_eqToHom (by omega : p + q' = q' + p) ⟨x.2.1, by omega⟩ m]
      have hR : (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk (by omega : p + q' + 1 = p + (q' + 1)))) ≫
          shufMapR x.1 hπ =
          (eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p)) ≫
            SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫
            eqToHom (congrArg SimplexCategory.mk (by omega : q' + p + 1 = q' + 1 + p))) ≫
          shufMapL (flipShuf x.1) hπ' := by
        ext m
        change shufCount x.1 true
            ((eqToHom (congrArg SimplexCategory.mk (by omega : p + q' + 1 = p + (q' + 1)))).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (p + q' + 2)).succAbove m)).1 =
          shufCount (flipShuf x.1) false
            ((eqToHom (congrArg SimplexCategory.mk (by omega : q' + p + 1 = q' + 1 + p))).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (q' + p + 2)).succAbove
                ((eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))).toOrderHom m))).1
        rw [eqToHom_toOrderHom_val (by omega : p + q' + 1 = p + (q' + 1)),
            eqToHom_toOrderHom_val (by omega : q' + p + 1 = q' + 1 + p),
            shufCount_flip, Bool.not_false,
            succAbove_eqToHom (by omega : p + q' = q' + p) ⟨x.2.1, by omega⟩ m]
      have hL_top := congrArg SimplexCategory.toTop.map hL
      have hR_top := congrArg SimplexCategory.toTop.map hR
      simp only [CategoryTheory.Functor.map_comp] at hL_top hR_top
      ext t
      · simpa only [faceMapCast, CategoryTheory.Functor.map_comp, TopCat.coe_comp,
          Function.comp_apply] using congrArg σ (congrFun (congrArg DFunLike.coe hL_top) t)
      · simpa only [faceMapCast, CategoryTheory.Functor.map_comp, TopCat.coe_comp,
          Function.comp_apply] using congrArg τ (congrFun (congrArg DFunLike.coe hR_top) t)
  have hSL_rev : ∀ x, x ∈ SL_rev ↔ IsLeftFace q' p (fun k => x.1 ⟨k.1, by omega⟩, ⟨x.2.1, by omega⟩) :=
    fun _ => by simp [SL_rev]
  rw [hSR_swap, leftFace_sum_succ q' p τ σ SL_rev hSL_rev]
  rw [chainBoundary_single]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shuffleChain_single, shuffleChain_single, map_sum]
  refine Fintype.sum_equiv
    { toFun := flipShuf, invFun := flipShuf,
      left_inv := fun π => by ext k; simp [flipShuf],
      right_inv := fun π => by ext k; simp [flipShuf] } _ _ fun π => ?_
  simp only [Equiv.coe_fn_mk]
  by_cases hπ : IsShuffle q' p π
  · have hπ' : IsShuffle p q' (flipShuf π) := (isShuffle_flip π).mpr hπ
    rw [dif_pos hπ, dif_pos hπ']
    simp only [swapPush, Finsupp.linearCombination_single, one_smul]
    congr 1
    have hL : eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p)) ≫
        shufMapR π hπ = shufMapL (flipShuf π) hπ' := by
      ext m
      change shufCount π true ((eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))).toOrderHom m).1 =
        shufCount (flipShuf π) false m.1
      rw [eqToHom_toOrderHom_val (by omega : p + q' = q' + p), shufCount_flip, Bool.not_false]
    have hR : eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p)) ≫
        shufMapL π hπ = shufMapR (flipShuf π) hπ' := by
      ext m
      change shufCount π false ((eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))).toOrderHom m).1 =
        shufCount (flipShuf π) true m.1
      rw [eqToHom_toOrderHom_val (by omega : p + q' = q' + p), shufCount_flip, Bool.not_true]
    ext t
    · change σ ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))) ≫
          SimplexCategory.toTop.map (shufMapR π hπ)) t) =
        σ (SimplexCategory.toTop.map (shufMapL (flipShuf π) hπ') t)
      rw [← CategoryTheory.Functor.map_comp, hL]
    · change (τ.comp (faceMap j)) ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk (by omega : p + q' = q' + p))) ≫
          SimplexCategory.toTop.map (shufMapL π hπ)) t) =
        (τ.comp (faceMap j)) (SimplexCategory.toTop.map (shufMapR (flipShuf π) hπ') t)
      rw [← CategoryTheory.Functor.map_comp, hR]
  · have hπ' : ¬ IsShuffle p q' (flipShuf π) := fun h => hπ ((isShuffle_flip π).mp h)
    rw [dif_neg hπ, dif_neg hπ', map_zero]

set_option maxHeartbeats 800000 in
private lemma chainBoundary_shuffleChain_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (hpq : p + q = n + 1) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    chainBoundary (X × Y) n
      (Finsupp.linearCombination (ZMod 2)
        (fun η => Finsupp.single (η.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk hpq.symm)))) (1 : ZMod 2))
        (shuffleChain p q (Finsupp.single σ 1) (Finsupp.single τ 1))) =
      (match p, σ, hpq with
       | 0, _, _ => 0
       | p' + 1, σ, _ =>
         Finsupp.linearCombination (ZMod 2)
           (fun η => Finsupp.single (η.comp (SimplexCategory.toTop.map
             (eqToHom (congrArg SimplexCategory.mk (by omega : n = p' + q))))) (1 : ZMod 2))
           (shuffleChain p' q (chainBoundary X p' (Finsupp.single σ 1)) (Finsupp.single τ 1))) +
      (match q, τ, hpq with
       | 0, _, _ => 0
       | q' + 1, τ, _ =>
         Finsupp.linearCombination (ZMod 2)
           (fun η => Finsupp.single (η.comp (SimplexCategory.toTop.map
             (eqToHom (congrArg SimplexCategory.mk (by omega : n = p + q'))))) (1 : ZMod 2))
           (shuffleChain p q' (Finsupp.single σ 1) (chainBoundary Y q' (Finsupp.single τ 1)))) := by
  have hface_cast : ∀ (η : SingSimplex (X × Y) (p + q)) (i : Fin (n + 2)),
      (η.comp (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hpq.symm)))).comp
        (faceMap i) = η.comp (faceMapCast hpq ⟨i.1, by omega⟩) := by
    intro η i; apply ContinuousMap.ext; intro t
    change η ((SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
        SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hpq.symm))) t) =
      η (SimplexCategory.toTop.map (SimplexCategory.δ ⟨i.1, by omega⟩ ≫
        eqToHom (congrArg SimplexCategory.mk hpq.symm)) t)
    rw [← Functor.map_comp]
  rw [shuffleChain_single, map_sum, map_sum]
  simp_rw [apply_dite (Finsupp.linearCombination (ZMod 2) _), map_zero,
    Finsupp.linearCombination_single, one_smul, apply_dite (chainBoundary (X × Y) n), map_zero,
    chainBoundary_single, hface_cast]
  have hprod :
      (∑ π : Fin (p + q) → Bool,
        if hπ : IsShuffle p q π then
          ∑ i : Fin (n + 2),
            Finsupp.single ((shufSimplex π hπ σ τ).comp (faceMapCast hpq ⟨i.1, by omega⟩)) (1 : ZMod 2)
        else 0) =
      ∑ x : (Fin (p + q) → Bool) × Fin (p + q + 1),
        if hπ : IsShuffle p q x.1 then
          Finsupp.single ((shufSimplex x.1 hπ σ τ).comp (faceMapCast hpq x.2)) (1 : ZMod 2)
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => rfl
    · simp
  rw [hprod]
  let P_cancel : (Fin (p + q) → Bool) × Fin (p + q + 1) → Prop := fun x =>
    IsShuffle p q x.1 ∧ ∃ (h0 : 0 < x.2.1) (hn : x.2.1 < p + q),
      x.1 ⟨x.2.1 - 1, by omega⟩ ≠ x.1 ⟨x.2.1, hn⟩
  let P_L : (Fin (p + q) → Bool) × Fin (p + q + 1) → Prop := fun x =>
    IsShuffle p q x.1 ∧
    ((x.2.1 = 0 ∧ x.1 ⟨0, by omega⟩ = false) ∨
     (x.2.1 = p + q ∧ x.1 ⟨p + q - 1, by omega⟩ = false) ∨
     (∃ (h0 : 0 < x.2.1) (hn : x.2.1 < p + q),
       x.1 ⟨x.2.1 - 1, by omega⟩ = false ∧ x.1 ⟨x.2.1, hn⟩ = false))
  let P_R : (Fin (p + q) → Bool) × Fin (p + q + 1) → Prop := fun x =>
    IsShuffle p q x.1 ∧
    ((x.2.1 = 0 ∧ x.1 ⟨0, by omega⟩ = true) ∨
     (x.2.1 = p + q ∧ x.1 ⟨p + q - 1, by omega⟩ = true) ∨
     (∃ (h0 : 0 < x.2.1) (hn : x.2.1 < p + q),
       x.1 ⟨x.2.1 - 1, by omega⟩ = true ∧ x.1 ⟨x.2.1, hn⟩ = true))
  classical
  let Sc := Finset.univ.filter P_cancel
  let SL := Finset.univ.filter P_L
  let SR := Finset.univ.filter P_R
  have hpart :
      (∑ x : (Fin (p + q) → Bool) × Fin (p + q + 1),
        if hπ : IsShuffle p q x.1 then
          Finsupp.single ((shufSimplex x.1 hπ σ τ).comp (faceMapCast hpq x.2)) (1 : ZMod 2)
        else 0) =
      (∑ x ∈ Sc, if hπ : IsShuffle p q x.1 then
        Finsupp.single ((shufSimplex x.1 hπ σ τ).comp (faceMapCast hpq x.2)) (1 : ZMod 2) else 0) +
      (∑ x ∈ SL, if hπ : IsShuffle p q x.1 then
        Finsupp.single ((shufSimplex x.1 hπ σ τ).comp (faceMapCast hpq x.2)) (1 : ZMod 2) else 0) +
      (∑ x ∈ SR, if hπ : IsShuffle p q x.1 then
        Finsupp.single ((shufSimplex x.1 hπ σ τ).comp (faceMapCast hpq x.2)) (1 : ZMod 2) else 0) := by
    have hd1 : Disjoint Sc SL := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Sc, SL, Finset.mem_filter, Finset.mem_univ, true_and, P_cancel, P_L] at hx1 hx2
      rcases hx1.2 with ⟨h0, hn, hne⟩
      rcases hx2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hf1, hf2⟩
      · omega
      · omega
      · exact hne (hf1.trans hf2.symm)
    have hd2 : Disjoint (Sc ∪ SL) SR := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Sc, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and,
        P_cancel, P_L, P_R] at hx1 hx2
      rcases hx1 with hx1 | hx1
      · rcases hx1.2 with ⟨h0, hn, hne⟩
        rcases hx2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ht1, ht2⟩ <;> [omega; omega; exact hne (ht1.trans ht2.symm)]
      · rcases hx1.2 with ⟨h0, hf⟩ | ⟨hn, hf⟩ | ⟨h0, hn, _, hf⟩ <;>
          rcases hx2.2 with ⟨h0', ht⟩ | ⟨hn', ht⟩ | ⟨h0', hn', _, ht⟩ <;>
          first | omega | (rw [hf] at ht; exact Bool.false_ne_true ht)
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    by_cases hπ : IsShuffle p q x.1
    · exfalso; apply hx
      simp only [Finset.mem_union, Sc, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and,
        P_cancel, P_L, P_R]
      by_cases h0 : x.2.1 = 0
      · cases hval : x.1 ⟨0, by omega⟩
        · exact Or.inl (Or.inr ⟨hπ, Or.inl ⟨h0, rfl⟩⟩)
        · exact Or.inr ⟨hπ, Or.inl ⟨h0, rfl⟩⟩
      · by_cases hn : x.2.1 = p + q
        · cases hval : x.1 ⟨p + q - 1, by omega⟩
          · exact Or.inl (Or.inr ⟨hπ, Or.inr (Or.inl ⟨hn, rfl⟩)⟩)
          · exact Or.inr ⟨hπ, Or.inr (Or.inl ⟨hn, rfl⟩)⟩
        · have hgt : 0 < x.2.1 := by omega
          have hlt : x.2.1 < p + q := by have := x.2.2; omega
          cases hv1 : x.1 ⟨x.2.1 - 1, by omega⟩ <;> cases hv2 : x.1 ⟨x.2.1, hlt⟩
          · exact Or.inl (Or.inr ⟨hπ, Or.inr (Or.inr ⟨hgt, hlt, hv1, hv2⟩)⟩)
          · exact Or.inl (Or.inl ⟨hπ, hgt, hlt, by rw [hv1, hv2]; decide⟩)
          · exact Or.inl (Or.inl ⟨hπ, hgt, hlt, by rw [hv1, hv2]; decide⟩)
          · exact Or.inr ⟨hπ, Or.inr (Or.inr ⟨hgt, hlt, hv1, hv2⟩)⟩
    · exact dif_neg hπ
  rw [hpart]
  -- 1. Sc sums to 0
  have hSc : (∑ x ∈ Sc, if hπ : IsShuffle p q x.1 then
      Finsupp.single ((shufSimplex x.1 hπ σ τ).comp (faceMapCast hpq x.2)) (1 : ZMod 2) else 0) = 0 := by
    let f : (Fin (p + q) → Bool) × Fin (p + q + 1) → (Fin (p + q) → Bool) × Fin (p + q + 1) :=
      fun x => if hc : 0 < x.2.1 ∧ x.2.1 < p + q then
        (x.1 ∘ Equiv.swap ⟨x.2.1 - 1, by omega⟩ ⟨x.2.1, hc.2⟩, x.2) else x
    refine involution_sum_zero (fun m => by ext η; simp [CharTwo.add_self_eq_zero]) Sc f _ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, P_cancel] at hx ⊢
      rcases hx.2 with ⟨h0, hn, hne⟩
      simp only [f, dif_pos (And.intro h0 hn)]
      refine ⟨isShuffle_swap x.1 _ _ hx.1, h0, hn, ?_⟩
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hne.symm
    · intro x hx
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, P_cancel] at hx
      rcases hx.2 with ⟨h0, hn, _⟩
      simp only [f, dif_pos (And.intro h0 hn)]
      apply Prod.ext
      · ext k; simp
      · rfl
    · intro x hx hfx
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, P_cancel] at hx
      rcases hx.2 with ⟨h0, hn, hne⟩
      simp only [f, dif_pos (And.intro h0 hn)] at hfx
      have h1 := congrFun (congrArg Prod.fst hfx) ⟨x.2.1 - 1, by omega⟩
      simp only [Function.comp_apply, Equiv.swap_apply_left] at h1; exact hne h1.symm
    · intro x hx
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, P_cancel] at hx
      rcases hx.2 with ⟨h0, hn, _⟩
      have hπ' := isShuffle_swap x.1 ⟨x.2.1 - 1, by omega⟩ ⟨x.2.1, hn⟩ hx.1
      simp only [f, dif_pos (And.intro h0 hn), dif_pos hx.1, dif_pos hπ']
      congr 1
      have hL : (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫
          shufMapL _ hπ' =
          (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫
          shufMapL x.1 hx.1 := by
        ext m
        change shufCount (x.1 ∘ Equiv.swap ⟨x.2.1 - 1, by omega⟩ ⟨x.2.1, hn⟩) false
            ((eqToHom (congrArg SimplexCategory.mk hpq.symm)).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (n + 2)).succAbove m)).1 =
          shufCount x.1 false
            ((eqToHom (congrArg SimplexCategory.mk hpq.symm)).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (n + 2)).succAbove m)).1
        rw [eqToHom_toOrderHom_val hpq.symm]
        exact shufCount_swap x.1 x.2 h0 hn false _ (Fin.val_ne_of_ne (Fin.succAbove_ne (⟨x.2.1, by omega⟩ : Fin (n + 2)) m))
      have hR : (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫
          shufMapR _ hπ' =
          (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫ eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫
          shufMapR x.1 hx.1 := by
        ext m
        change shufCount (x.1 ∘ Equiv.swap ⟨x.2.1 - 1, by omega⟩ ⟨x.2.1, hn⟩) true
            ((eqToHom (congrArg SimplexCategory.mk hpq.symm)).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (n + 2)).succAbove m)).1 =
          shufCount x.1 true
            ((eqToHom (congrArg SimplexCategory.mk hpq.symm)).toOrderHom
              ((⟨x.2.1, by omega⟩ : Fin (n + 2)).succAbove m)).1
        rw [eqToHom_toOrderHom_val hpq.symm]
        exact shufCount_swap x.1 x.2 h0 hn true _ (Fin.val_ne_of_ne (Fin.succAbove_ne (⟨x.2.1, by omega⟩ : Fin (n + 2)) m))
      ext t
      · change σ ((SimplexCategory.toTop.map (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫
            eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫ SimplexCategory.toTop.map (shufMapL _ hπ')) t) =
          σ ((SimplexCategory.toTop.map (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫
            eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫ SimplexCategory.toTop.map (shufMapL x.1 hx.1)) t)
        rw [← Functor.map_comp, ← Functor.map_comp, hL]
      · change τ ((SimplexCategory.toTop.map (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫
            eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫ SimplexCategory.toTop.map (shufMapR _ hπ')) t) =
          τ ((SimplexCategory.toTop.map (SimplexCategory.δ ⟨x.2.1, by omega⟩ ≫
            eqToHom (congrArg SimplexCategory.mk hpq.symm)) ≫ SimplexCategory.toTop.map (shufMapR x.1 hx.1)) t)
        rw [← Functor.map_comp, ← Functor.map_comp, hR]
  rw [hSc, zero_add]
  -- 2. SL matches left boundary term; SR matches right boundary term
  congr 1
  · cases p with
    | zero =>
      apply Finset.sum_eq_zero; intro x hx
      simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and, P_L] at hx
      have h0 : ∀ k : Fin (0 + q), x.1 k ≠ false := fun k hk => by
        have hpos : 0 < (Finset.univ.filter (fun k : Fin (0 + q) => x.1 k = false)).card :=
          Finset.card_pos.mpr ⟨k, by simpa using hk⟩
        rw [hx.1] at hpos; omega
      rcases hx.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact absurd h (h0 _)
    | succ p' =>
      have hnq : n = p' + q := by omega
      subst hnq
      have hcb : (∑ i : Fin (p' + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2)) =
          chainBoundary X p' (Finsupp.single σ 1) := by
        simp [chainBoundary]
      change _ = Finsupp.linearCombination (ZMod 2)
        (fun η : SingSimplex (X × Y) (p' + q) => Finsupp.single (η.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (rfl : p' + q = p' + q))))) (1 : ZMod 2))
        (shuffleChain p' q (∑ i : Fin (p' + 2), Finsupp.single (σ.comp (faceMap i)) 1) (Finsupp.single τ 1))
      rw [castChain_id (p' + q) rfl, hcb]
      refine leftFace_sum_succ p' q σ τ SL fun x => ?_
      simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and, P_L, IsLeftFace]
      constructor
      · rintro ⟨hπ, hcond⟩
        refine ⟨?_, ?_⟩
        · trans (Finset.univ.filter (fun k : Fin (p' + 1 + q) => x.1 k = false)).card
          · refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
            · intro k hk; simpa using hk
            · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro k hk; exact ⟨⟨k.1, by omega⟩, by simpa using hk, Fin.ext rfl⟩
          · exact hπ
        · rcases hcond with ⟨h0, hf⟩ | ⟨hn, hf⟩ | ⟨h0, hn, hf1, hf2⟩
          · exact Or.inl ⟨h0, hf⟩
          · exact Or.inr (Or.inl ⟨by omega, by convert hf using 2; exact Fin.ext (by dsimp only; omega)⟩)
          · exact Or.inr (Or.inr ⟨h0, by omega, hf1, hf2⟩)
      · rintro ⟨hcard, hcond⟩
        refine ⟨?_, ?_⟩
        · unfold IsShuffle
          trans (Finset.univ.filter (fun k : Fin (p' + q + 1) => x.1 ⟨k.1, by omega⟩ = false)).card
          · refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
            · intro k hk; simpa using hk
            · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro k hk; exact ⟨⟨k.1, by omega⟩, by simpa using hk, Fin.ext rfl⟩
          · exact hcard
        · rcases hcond with ⟨h0, hf⟩ | ⟨hn, hf⟩ | ⟨h0, hn, hf1, hf2⟩
          · exact Or.inl ⟨h0, hf⟩
          · exact Or.inr (Or.inl ⟨by omega, by convert hf using 2; exact Fin.ext (by dsimp only; omega)⟩)
          · exact Or.inr (Or.inr ⟨h0, by omega, hf1, hf2⟩)
  · cases q with
    | zero =>
      apply Finset.sum_eq_zero; intro x hx
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, P_R] at hx
      have h0 : ∀ k : Fin (p + 0), x.1 k ≠ true := fun k hk => by
        have hpos : 0 < (Finset.univ.filter (fun k : Fin (p + 0) => x.1 k = true)).card :=
          Finset.card_pos.mpr ⟨k, by simpa using hk⟩
        rw [isShuffle_true_card hx.1] at hpos; omega
      rcases hx.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact absurd h (h0 _)
    | succ q' =>
      have hnp : n = p + q' := by omega
      subst hnp
      have hcb : (∑ i : Fin (q' + 2), Finsupp.single (τ.comp (faceMap i)) (1 : ZMod 2)) =
          chainBoundary Y q' (Finsupp.single τ 1) :=
        (chainBoundary_single q' τ).symm
      change _ = Finsupp.linearCombination (ZMod 2)
        (fun η : SingSimplex (X × Y) (p + q') => Finsupp.single (η.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk (rfl : p + q' = p + q'))))) (1 : ZMod 2))
        (shuffleChain p q' (Finsupp.single σ 1) (∑ i : Fin (q' + 2), Finsupp.single (τ.comp (faceMap i)) 1))
      rw [castChain_id (p + q') rfl, hcb]
      refine rightFace_sum_succ p q' σ τ SR fun x => ?_
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, P_R, IsLeftFace]
      constructor
      · rintro ⟨hπ, hcond⟩
        refine ⟨?_, ?_⟩
        · trans (Finset.univ.filter (fun k : Fin (p + (q' + 1)) => x.1 k = true)).card
          · refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
            · intro k hk; simpa using hk
            · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro k hk; exact ⟨⟨k.1, by omega⟩, by simpa using hk, Fin.ext rfl⟩
          · exact isShuffle_true_card hπ
        · rcases hcond with ⟨h0, ht⟩ | ⟨hn, ht⟩ | ⟨h0, hn, ht1, ht2⟩
          · exact Or.inl ⟨h0, by simp only [Bool.not_eq_false']; exact ht⟩
          · exact Or.inr (Or.inl ⟨by omega, by
              have ht' : x.1 ⟨q' + p, by omega⟩ = true := by convert ht using 2; exact Fin.ext (by dsimp only; omega)
              simp [ht']⟩)
          · exact Or.inr (Or.inr ⟨h0, by omega, by simp [ht1], by simp [ht2]⟩)
      · rintro ⟨hcard, hcond⟩
        refine ⟨?_, ?_⟩
        · refine (isShuffle_flip x.1).mp ?_
          unfold IsShuffle
          trans (Finset.univ.filter (fun k : Fin (q' + p + 1) => (!x.1 ⟨k.1, by omega⟩) = false)).card
          · refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
            · intro k hk; simpa [flipShuf] using hk
            · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro k hk; exact ⟨⟨k.1, by omega⟩, by simpa [flipShuf] using hk, Fin.ext rfl⟩
          · exact hcard
        · rcases hcond with ⟨h0, hf⟩ | ⟨hn, hf⟩ | ⟨h0, hn, hf1, hf2⟩
          · exact Or.inl ⟨h0, by simpa using hf⟩
          · exact Or.inr (Or.inl ⟨by omega, by
              have hf' : x.1 ⟨q' + p, by omega⟩ = true := by simpa using hf
              convert hf' using 2; exact Fin.ext (by dsimp only; omega)⟩)
          · exact Or.inr (Or.inr ⟨h0, by omega, by simpa using hf1, by simpa using hf2⟩)

private lemma isCycle_shuffleChain_aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q m : ℕ} (h : p + q = m) {z₁ : SingChain X p} {z₂ : SingChain Y q}
    (hz₁ : IsCycle z₁) (hz₂ : IsCycle z₂) :
    IsCycle (h ▸ shuffleChain p q z₁ z₂) := by
  cases m with
  | zero => trivial
  | succ n =>
    change chainBoundary (X × Y) n (h ▸ shuffleChain p q z₁ z₂) = 0
    rw [cast_eq_castChain h]
    let castChain : SingChain (X × Y) (p + q) →ₗ[ZMod 2] SingChain (X × Y) (n + 1) :=
      Finsupp.linearCombination (ZMod 2) fun η =>
        Finsupp.single (η.comp (SimplexCategory.toTop.map
          (eqToHom (congrArg SimplexCategory.mk h.symm)))) (1 : ZMod 2)
    let LHS : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) n :=
      (LinearMap.llcomp (ZMod 2) _ _ _ ((chainBoundary (X × Y) n).comp castChain)).comp (shuffleChain p q)
    let RHS₁ : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) n :=
      match p, h with
      | 0, _ => 0
      | p' + 1, _ =>
        let cL : SingChain (X × Y) (p' + q) →ₗ[ZMod 2] SingChain (X × Y) n :=
          Finsupp.linearCombination (ZMod 2) fun η =>
            Finsupp.single (η.comp (SimplexCategory.toTop.map
              (eqToHom (congrArg SimplexCategory.mk (by omega : n = p' + q))))) (1 : ZMod 2)
        ((LinearMap.llcomp (ZMod 2) _ _ _ cL).comp (shuffleChain p' q)).comp (chainBoundary X p')
    let RHS₂ : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) n :=
      match q, h with
      | 0, _ => 0
      | q' + 1, _ =>
        let cR : SingChain (X × Y) (p + q') →ₗ[ZMod 2] SingChain (X × Y) n :=
          Finsupp.linearCombination (ZMod 2) fun η =>
            Finsupp.single (η.comp (SimplexCategory.toTop.map
              (eqToHom (congrArg SimplexCategory.mk (by omega : n = p + q'))))) (1 : ZMod 2)
        LinearMap.mk₂ (ZMod 2) (fun w₁ w₂ => cR (shuffleChain p q' w₁ (chainBoundary Y q' w₂)))
          (fun _ _ _ => by simp) (fun _ _ _ => by simp)
          (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    have hEq : LHS = RHS₁ + RHS₂ := by
      apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
      apply Finsupp.lhom_ext'; intro τ; apply LinearMap.ext_ring
      cases p <;> cases q <;> exact chainBoundary_shuffleChain_single h σ τ
    have hres := LinearMap.congr_fun (LinearMap.congr_fun hEq z₁) z₂
    change (chainBoundary (X × Y) n) (castChain (shuffleChain p q z₁ z₂)) =
      RHS₁ z₁ z₂ + RHS₂ z₁ z₂ at hres
    change (chainBoundary (X × Y) n) (castChain (shuffleChain p q z₁ z₂)) = 0
    rw [hres]
    have h1 : RHS₁ z₁ z₂ = 0 := by
      cases p with
      | zero => rfl
      | succ p' =>
        dsimp only [RHS₁]
        simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
        rw [hz₁, map_zero, LinearMap.zero_apply, map_zero]
    have h2 : RHS₂ z₁ z₂ = 0 := by
      cases q with
      | zero => rfl
      | succ q' =>
        dsimp only [RHS₂]
        simp only [LinearMap.mk₂_apply]
        rw [hz₂, map_zero, map_zero]
    rw [h1, h2, add_zero]

/-- The shuffle product of two mod 2 singular cycles is a cycle. -/
theorem isCycle_shuffleChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} {z₁ : SingChain X p} {z₂ : SingChain Y q}
    (hz₁ : IsCycle z₁) (hz₂ : IsCycle z₂) :
    IsCycle (shuffleChain p q z₁ z₂) :=
  isCycle_shuffleChain_aux rfl hz₁ hz₂

/-- Cohomology-level cup-shuffle orthogonality: evaluating `π₁* u ⌣ π₂* v` on the shuffle
product of cycles `z₁ ∇ z₂` yields `δ_{a, p} · ⟨u, z₁⟩ · ⟨v, z₂⟩`. -/
theorem evalCohomLinear_cup_shuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b p q : ℕ} (h : a + b = p + q)
    (u : SingCohomology X a) (v : SingCohomology Y b)
    (z₁ : SingChain X p) (hz₁ : IsCycle z₁)
    (z₂ : SingChain Y q) (hz₂ : IsCycle z₂) :
    evalCohomLinear (shuffleChain p q z₁ z₂) (isCycle_shuffleChain hz₁ hz₂)
      (cohomologyCast h (cupProduct a b (cohomologyMap ContinuousMap.fst a u)
        (cohomologyMap ContinuousMap.snd b v))) =
      if hap : a = p then
        evalCohomLinear z₁ hz₁ (cohomologyCast hap u) *
          evalCohomLinear z₂ hz₂ (cohomologyCast (by omega : b = q) v)
      else 0 := by
  have hrep : ∀ {Z : Type} [TopologicalSpace Z] (n : ℕ) (w : SingCohomology Z n),
      ∃ φ : LinearMap.ker (coboundary Z n), toCohomologyClass n φ = w ∧
        (1 ≤ n → ∀ {r : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk r),
          ¬ Function.Injective α.toOrderHom → ∀ σ : SingSimplex Z r,
            φ.1 (σ.comp (SimplexCategory.toTop.map α)) = 0) := by
    intro Z _ n w
    cases n with
    | zero => exact ⟨w, rfl, fun h0 => by omega⟩
    | succ m =>
      obtain ⟨φ, hφ, hnorm⟩ := exists_normalized_cocycle (by omega : 1 ≤ m + 1) w
      exact ⟨φ, hφ, fun _ => hnorm⟩
  obtain ⟨φ, rfl, hφ⟩ := hrep a u
  obtain ⟨ψ, rfl, hψ⟩ := hrep b v
  have hpull : ∀ {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W))
      (n : ℕ) (η : LinearMap.ker (coboundary W n)),
      cohomologyMap f n (toCohomologyClass n η) =
        toCohomologyClass n ⟨cochainPullback f n η.1, by
          change coboundary Z n (cochainPullback f n η.1) = 0
          rw [coboundary_pullback, η.2, map_zero]⟩ := by
    intro Z W _ _ f n η; cases n <;> rfl
  rw [hpull, hpull]
  have hφ' : cochainPullback ContinuousMap.fst a φ.1 ∈ LinearMap.ker (coboundary (X × Y) a) := by
    change coboundary (X × Y) a (cochainPullback ContinuousMap.fst a φ.1) = 0
    rw [coboundary_pullback, φ.2, map_zero]
  have hψ' : cochainPullback ContinuousMap.snd b ψ.1 ∈ LinearMap.ker (coboundary (X × Y) b) := by
    change coboundary (X × Y) b (cochainPullback ContinuousMap.snd b ψ.1) = 0
    rw [coboundary_pullback, ψ.2, map_zero]
  have hcup_cls :
      cupProduct a b
        (toCohomologyClass a ⟨cochainPullback ContinuousMap.fst a φ.1, hφ'⟩)
        (toCohomologyClass b ⟨cochainPullback ContinuousMap.snd b ψ.1, hψ'⟩) =
      toCohomologyClass (a + b) ⟨cupCochain a b (cochainPullback ContinuousMap.fst a φ.1)
        (cochainPullback ContinuousMap.snd b ψ.1), by
          change coboundary (X × Y) (a + b) _ = 0
          rw [coboundary_cupCochain, coboundary_pullback, φ.2, map_zero,
            coboundary_pullback, ψ.2, map_zero]
          ext σ; simp [cupCochain]⟩ := by
    cases a <;> cases b <;> rfl
  rw [hcup_cls]
  have hcast_cls : ∀ {m n : ℕ} (hmn : m = n) (η : LinearMap.ker (coboundary (X × Y) m)),
      cohomologyCast hmn (toCohomologyClass m η) =
        toCohomologyClass n ⟨cochainCast hmn η.1, by subst hmn; exact η.2⟩ := by
    intro m n hmn η; subst hmn; rfl
  rw [hcast_cls, evalCohomLinear_toCohomologyClass]
  rw [evalCochain_cup_shuffle h φ.1 ψ.1 hφ hψ z₁ z₂]
  split_ifs with hap
  · subst hap
    have hbq : b = q := by omega
    subst hbq
    simp [cohomologyCast, evalCohomLinear_toCohomologyClass]
  · rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
