import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic

/-!
# First-Quadrant Bigraded DGA over `ZMod 2`

Core definitions for a first-quadrant associative bigraded DGA `(T, piece, dh, dv)`
over `ZMod 2`, its column filtration `F`, total-degree projection `totProj`, and the
total-complex acyclicity lemma from horizontal acyclicity.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

open scoped DirectSum Classical

/-- A first-quadrant associative bigraded DGA over `ZMod 2`. -/
structure BigradedDGA where
  T : Type
  ring : Ring T
  alg : Algebra (ZMod 2) T
  piece : ℕ → ℕ → Submodule (ZMod 2) T
  decomp : DirectSum.Decomposition (fun pq : ℕ × ℕ => piece pq.1 pq.2)
  one_mem : (1 : T) ∈ piece 0 0
  mul_mem : ∀ {p₁ q₁ p₂ q₂ : ℕ} {x y : T},
    x ∈ piece p₁ q₁ → y ∈ piece p₂ q₂ → x * y ∈ piece (p₁ + p₂) (q₁ + q₂)
  dh : T →ₗ[ZMod 2] T
  dv : T →ₗ[ZMod 2] T
  dh_mem : ∀ {p q : ℕ} {x : T}, x ∈ piece p q → dh x ∈ piece (p + 1) q
  dv_mem : ∀ {p q : ℕ} {x : T}, x ∈ piece p q → dv x ∈ piece p (q + 1)
  dh_sq : ∀ x : T, dh (dh x) = 0
  dv_sq : ∀ x : T, dv (dv x) = 0
  dh_dv : ∀ x : T, dh (dv x) = dv (dh x)
  dh_leibniz : ∀ x y : T, dh (x * y) = dh x * y + x * dh y
  dv_leibniz : ∀ x y : T, dv (x * y) = dv x * y + x * dv y

namespace BigradedDGA

variable (D : BigradedDGA)

attribute [instance] BigradedDGA.ring BigradedDGA.alg BigradedDGA.decomp

lemma add_self_eq_zero (x : D.T) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = (0 : ZMod 2) • x := by congr 1
  rw [add_smul, one_smul, zero_smul] at h
  exact h

lemma sub_eq_add_zmod2 (x y : D.T) : x - y = x + y := by
  have h : -y = y := neg_eq_of_add_eq_zero_left (D.add_self_eq_zero y)
  rw [sub_eq_add_neg, h]

/-- Total differential `d = dh + dv`. -/
def d : D.T →ₗ[ZMod 2] D.T := D.dh + D.dv

lemma d_apply (x : D.T) : D.d x = D.dh x + D.dv x := rfl

lemma d_sq (x : D.T) : D.d (D.d x) = 0 := by
  simp only [d_apply, map_add, D.dh_sq, D.dv_sq, D.dh_dv, zero_add, add_zero]
  exact D.add_self_eq_zero _

lemma d_leibniz (x y : D.T) : D.d (x * y) = D.d x * y + x * D.d y := by
  simp only [d_apply, D.dh_leibniz, D.dv_leibniz, add_mul, mul_add]
  abel

/-- Projection onto the `(p, q)` homogeneous piece. -/
noncomputable def comp (p q : ℕ) : D.T →ₗ[ZMod 2] D.T :=
  (D.piece p q).subtype.comp
    ((DirectSum.component (ZMod 2) (ℕ × ℕ) (fun pq => D.piece pq.1 pq.2) (p, q)).comp
      (DirectSum.decomposeLinearEquiv (fun pq : ℕ × ℕ => D.piece pq.1 pq.2)).toLinearMap)

lemma comp_mem (p q : ℕ) (x : D.T) : D.comp p q x ∈ D.piece p q :=
  (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x (p, q)).2

lemma comp_of_mem {p q : ℕ} (p' q' : ℕ) {x : D.T} (hx : x ∈ D.piece p q) :
    D.comp p' q' x = if (p', q') = (p, q) then x else 0 := by
  dsimp only [comp, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
  change (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x (p', q') : D.T) = _
  rw [DirectSum.decompose_of_mem (ℳ := fun pq : ℕ × ℕ => D.piece pq.1 pq.2) (i := (p, q)) hx]
  by_cases h : (p', q') = (p, q)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [DirectSum.of_eq_same]
  · rw [if_neg h]
    have h0 := DirectSum.of_eq_of_ne (β := fun pq : ℕ × ℕ => D.piece pq.1 pq.2)
      (p, q) (p', q') ⟨x, hx⟩ (Ne.symm h)
    rw [h0]; rfl

lemma sum_comp (x : D.T) :
    ∑ pq ∈ (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x).support,
      D.comp pq.1 pq.2 x = x := by
  have h := DirectSum.sum_support_decompose (ℳ := fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x
  simpa [comp] using h

lemma eq_zero_of_comp_eq_zero {x : D.T} (h : ∀ p q, D.comp p q x = 0) : x = 0 := by
  rw [← D.sum_comp x]
  exact Finset.sum_eq_zero fun pq _ => h pq.1 pq.2

lemma ext_comp {x y : D.T} (h : ∀ p q, D.comp p q x = D.comp p q y) : x = y := by
  rw [← sub_eq_zero]
  apply D.eq_zero_of_comp_eq_zero
  intro p q
  rw [map_sub, h p q, sub_self]

lemma comp_dh (p q : ℕ) (x : D.T) :
    D.comp p q (D.dh x) = if 0 < p then D.dh (D.comp (p - 1) q x) else 0 := by
  conv_lhs => rw [← D.sum_comp x]
  rw [map_sum, map_sum]
  split_ifs with hp
  · have hstep : ∀ pq ∈ (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x).support,
        D.comp p q (D.dh (D.comp pq.1 pq.2 x)) =
          if pq = (p - 1, q) then D.dh (D.comp (p - 1) q x) else 0 := by
      intro pq _
      rw [D.comp_of_mem p q (D.dh_mem (D.comp_mem pq.1 pq.2 x))]
      by_cases h : pq = (p - 1, q)
      · subst h
        have h1 : (p, q) = (p - 1 + 1, q) := by ext <;> simp; omega
        simp [h1]
      · have h2 : (p, q) ≠ (pq.1 + 1, pq.2) := by
          intro heq; apply h; ext
          · have := congrArg Prod.fst heq; dsimp at this; omega
          · exact (congrArg Prod.snd heq).symm
        simp [h, h2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have h0 : D.comp (p - 1) q x = 0 := by
        simp only [DFinsupp.mem_support_iff, ne_eq, not_not] at hmem
        change (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x (p - 1, q) : D.T) = 0
        rw [hmem]; rfl
      rw [h0, map_zero]
  · apply Finset.sum_eq_zero; intro pq _
    rw [D.comp_of_mem p q (D.dh_mem (D.comp_mem pq.1 pq.2 x))]
    have h2 : (p, q) ≠ (pq.1 + 1, pq.2) := by
      intro heq; have := congrArg Prod.fst heq; dsimp at this; omega
    simp [h2]

lemma comp_dv (p q : ℕ) (x : D.T) :
    D.comp p q (D.dv x) = if 0 < q then D.dv (D.comp p (q - 1) x) else 0 := by
  conv_lhs => rw [← D.sum_comp x]
  rw [map_sum, map_sum]
  split_ifs with hq
  · have hstep : ∀ pq ∈ (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x).support,
        D.comp p q (D.dv (D.comp pq.1 pq.2 x)) =
          if pq = (p, q - 1) then D.dv (D.comp p (q - 1) x) else 0 := by
      intro pq _
      rw [D.comp_of_mem p q (D.dv_mem (D.comp_mem pq.1 pq.2 x))]
      by_cases h : pq = (p, q - 1)
      · subst h
        have h1 : (p, q) = (p, q - 1 + 1) := by ext <;> simp; omega
        simp [h1]
      · have h2 : (p, q) ≠ (pq.1, pq.2 + 1) := by
          intro heq; apply h; ext
          · exact (congrArg Prod.fst heq).symm
          · have := congrArg Prod.snd heq; dsimp at this; omega
        simp [h, h2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have h0 : D.comp p (q - 1) x = 0 := by
        simp only [DFinsupp.mem_support_iff, ne_eq, not_not] at hmem
        change (DirectSum.decompose (fun pq : ℕ × ℕ => D.piece pq.1 pq.2) x (p, q - 1) : D.T) = 0
        rw [hmem]; rfl
      rw [h0, map_zero]
  · apply Finset.sum_eq_zero; intro pq _
    rw [D.comp_of_mem p q (D.dv_mem (D.comp_mem pq.1 pq.2 x))]
    have h2 : (p, q) ≠ (pq.1, pq.2 + 1) := by
      intro heq; have := congrArg Prod.snd heq; dsimp at this; omega
    simp [h2]

/-- Column filtration `F k = { x | ∀ p < k, ∀ q, comp p q x = 0 }`. -/
def F (k : ℕ) : Submodule (ZMod 2) D.T where
  carrier := { x | ∀ p q, p < k → D.comp p q x = 0 }
  zero_mem' p q _ := map_zero _
  add_mem' hx hy p q hp := by rw [map_add, hx p q hp, hy p q hp, add_zero]
  smul_mem' c x hx p q hp := by rw [map_smul, hx p q hp, smul_zero]

/-- Total-degree homogeneous submodule `totPiece m = { x | ∀ p + q ≠ m, comp p q x = 0 }`. -/
def totPiece (m : ℕ) : Submodule (ZMod 2) D.T where
  carrier := { x | ∀ p q, p + q ≠ m → D.comp p q x = 0 }
  zero_mem' p q _ := map_zero _
  add_mem' hx hy p q h := by rw [map_add, hx p q h, hy p q h, add_zero]
  smul_mem' c x hx p q h := by rw [map_smul, hx p q h, smul_zero]

/-- Projection onto total degree `m`. -/
noncomputable def totProj (m : ℕ) : D.T →ₗ[ZMod 2] D.T :=
  ∑ i : Fin (m + 1), D.comp i.1 (m - i.1)

lemma comp_totProj (m p q : ℕ) (x : D.T) :
    D.comp p q (D.totProj m x) = if p + q = m then D.comp p q x else 0 := by
  dsimp only [totProj]
  rw [LinearMap.sum_apply, map_sum]
  have hterm : ∀ i : Fin (m + 1),
      D.comp p q (D.comp i.1 (m - i.1) x) =
        if (p, q) = (i.1, m - i.1) then D.comp i.1 (m - i.1) x else 0 := fun i =>
    D.comp_of_mem p q (D.comp_mem i.1 (m - i.1) x)
  simp_rw [hterm]
  split_ifs with h
  · have hp : p < m + 1 := by omega
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · have hq : m - p = q := by omega
      simp [hq]
    · intro i _ hne
      have hne' : (p, q) ≠ (i.1, m - i.1) := by
        intro heq; apply hne; ext; exact (congrArg Prod.fst heq).symm
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero; intro i _
    have hne : (p, q) ≠ (i.1, m - i.1) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2; omega
    simp [hne]

lemma totProj_mem (m : ℕ) (x : D.T) : D.totProj m x ∈ D.totPiece m := by
  intro p q h; rw [D.comp_totProj, if_neg h]

lemma totProj_of_mem {m : ℕ} {x : D.T} (hx : x ∈ D.totPiece m) : D.totProj m x = x := by
  apply D.ext_comp; intro p q
  rw [D.comp_totProj]
  split_ifs with h
  · rfl
  · exact (hx p q h).symm

lemma totProj_mem_F {m k : ℕ} {x : D.T} (hx : x ∈ D.F k) : D.totProj m x ∈ D.F k := by
  intro p q hp
  rw [D.comp_totProj]
  split_ifs
  · exact hx p q hp
  · rfl

lemma d_totProj (m : ℕ) (x : D.T) : D.d (D.totProj m x) = D.totProj (m + 1) (D.d x) := by
  apply D.ext_comp; intro p q
  rw [D.comp_totProj, d_apply, map_add, D.comp_dh, D.comp_dv,
    d_apply, map_add, D.comp_dh, D.comp_dv, D.comp_totProj, D.comp_totProj]
  by_cases hsum : p + q = m + 1
  · rw [if_pos hsum]
    congr 1
    · split_ifs with hp hm
      · rfl
      · omega
      · rfl
    · split_ifs with hq hm
      · rfl
      · omega
      · rfl
  · rw [if_neg hsum]
    have h1 : (if 0 < p then D.dh (if p - 1 + q = m then D.comp (p - 1) q x else 0) else 0) = 0 := by
      split_ifs with hp hm
      · omega
      · exact map_zero _
      · rfl
    have h2 : (if 0 < q then D.dv (if p + (q - 1) = m then D.comp p (q - 1) x else 0) else 0) = 0 := by
      split_ifs with hq hm
      · omega
      · exact map_zero _
      · rfl
    rw [h1, h2, add_zero]

lemma comp_d_zero_of_zero {x : D.T} : D.totProj 0 (D.d x) = 0 := by
  apply D.ext_comp; intro p q
  rw [D.comp_totProj, map_zero]
  split_ifs with h
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [d_apply, map_add, D.comp_dh, D.comp_dv]
    simp
  · rfl

lemma F_antitone {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : D.F k₂ ≤ D.F k₁ :=
  fun _ hx p q hp => hx p q (lt_of_lt_of_le hp h)

lemma F_zero : D.F 0 = ⊤ :=
  top_unique fun _ _ _ _ hp => (Nat.not_lt_zero _ hp).elim

lemma piece_le_F (p q : ℕ) : D.piece p q ≤ D.F p := by
  intro x hx p' q' hp'
  rw [D.comp_of_mem p' q' hx]
  have : (p', q') ≠ (p, q) := fun heq => by have := congrArg Prod.fst heq; dsimp at this; omega
  simp [this]

lemma piece_le_totPiece (p q : ℕ) : D.piece p q ≤ D.totPiece (p + q) := by
  intro x hx p' q' hne
  rw [D.comp_of_mem p' q' hx]
  have : (p', q') ≠ (p, q) := fun heq => hne (by
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2; omega)
  simp [this]

lemma F_mul_F {k₁ k₂ : ℕ} {x y : D.T} (hx : x ∈ D.F k₁) (hy : y ∈ D.F k₂) :
    x * y ∈ D.F (k₁ + k₂) := by
  rw [← D.sum_comp x, ← D.sum_comp y, Finset.sum_mul]
  refine Submodule.sum_mem _ fun pq₁ _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun pq₂ _ => ?_
  by_cases h1 : pq₁.1 < k₁
  · rw [hx pq₁.1 pq₁.2 h1, zero_mul]; exact Submodule.zero_mem _
  · by_cases h2 : pq₂.1 < k₂
    · rw [hy pq₂.1 pq₂.2 h2, mul_zero]; exact Submodule.zero_mem _
    · have hm := D.mul_mem (D.comp_mem pq₁.1 pq₁.2 x) (D.comp_mem pq₂.1 pq₂.2 y)
      exact D.F_antitone (by omega) (D.piece_le_F _ _ hm)

lemma totPiece_mul_totPiece {m₁ m₂ : ℕ} {x y : D.T}
    (hx : x ∈ D.totPiece m₁) (hy : y ∈ D.totPiece m₂) : x * y ∈ D.totPiece (m₁ + m₂) := by
  rw [← D.sum_comp x, ← D.sum_comp y, Finset.sum_mul]
  refine Submodule.sum_mem _ fun pq₁ _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun pq₂ _ => ?_
  by_cases h1 : pq₁.1 + pq₁.2 ≠ m₁
  · rw [hx pq₁.1 pq₁.2 h1, zero_mul]; exact Submodule.zero_mem _
  · by_cases h2 : pq₂.1 + pq₂.2 ≠ m₂
    · rw [hy pq₂.1 pq₂.2 h2, mul_zero]; exact Submodule.zero_mem _
    · push_neg at h1 h2
      have hm := D.mul_mem (D.comp_mem pq₁.1 pq₁.2 x) (D.comp_mem pq₂.1 pq₂.2 y)
      have heq : pq₁.1 + pq₂.1 + (pq₁.2 + pq₂.2) = m₁ + m₂ := by omega
      rw [← heq]; exact D.piece_le_totPiece _ _ hm

lemma d_mem_F {k : ℕ} {x : D.T} (hx : x ∈ D.F k) : D.d x ∈ D.F k := by
  intro p q hp
  rw [d_apply, map_add, D.comp_dh, D.comp_dv]
  have h1 : (if 0 < p then D.dh (D.comp (p - 1) q x) else 0) = 0 := by
    split_ifs with h
    · rw [hx (p - 1) q (by omega), map_zero]
    · rfl
  have h2 : (if 0 < q then D.dv (D.comp p (q - 1) x) else 0) = 0 := by
    split_ifs with h
    · rw [hx p (q - 1) hp, map_zero]
    · rfl
  rw [h1, h2, add_zero]

lemma d_mem_totPiece {m : ℕ} {x : D.T} (hx : x ∈ D.totPiece m) : D.d x ∈ D.totPiece (m + 1) := by
  intro p q hne
  rw [d_apply, map_add, D.comp_dh, D.comp_dv]
  have h1 : (if 0 < p then D.dh (D.comp (p - 1) q x) else 0) = 0 := by
    split_ifs with h
    · rw [hx (p - 1) q (by omega), map_zero]
    · rfl
  have h2 : (if 0 < q then D.dv (D.comp p (q - 1) x) else 0) = 0 := by
    split_ifs with h
    · rw [hx p (q - 1) (by omega), map_zero]
    · rfl
  rw [h1, h2, add_zero]

lemma F_inf_totPiece_eq_bot {k m : ℕ} (h : m < k) : D.F k ⊓ D.totPiece m = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxF, hxT⟩
  change x = 0
  apply D.eq_zero_of_comp_eq_zero; intro p q
  by_cases hp : p < k
  · exact hxF p q hp
  · exact hxT p q (by omega)

/-- If every row `p ≥ 1` is `dh`-acyclic and the `dh`-kernel in column `0` is `dv`-acyclic
in degrees `q ≥ 1`, then the total complex `(D.T, D.d)` is acyclic in positive total degrees. -/
theorem tot_acyclic_of_horiz_acyclic
    (hHoriz : ∀ p q : ℕ, 1 ≤ p → ∀ x : D.T, x ∈ D.piece p q → D.dh x = 0 →
      ∃ y : D.T, y ∈ D.piece (p - 1) q ∧ D.dh y = x)
    (hCol0 : ∀ q : ℕ, 1 ≤ q → ∀ x : D.T, x ∈ D.piece 0 q → D.dh x = 0 → D.dv x = 0 →
      ∃ y : D.T, y ∈ D.piece 0 (q - 1) ∧ D.dh y = 0 ∧ D.dv y = x)
    {m : ℕ} (hm : 1 ≤ m) {x : D.T} (hxm : x ∈ D.totPiece m) (hdx : D.d x = 0) :
    ∃ y : D.T, D.d y = x := by
  suffices h : ∀ k : ℕ, k ≤ m → ∀ z : D.T, z ∈ D.totPiece m →
      (∀ p q, k < p → D.comp p q z = 0) → D.d z = 0 → ∃ y : D.T, D.d y = z by
    exact h m le_rfl x hxm (fun p q hp => hxm p q (by omega)) hdx
  intro k
  induction k with
  | zero =>
    intro _ z hzm htop hdz
    have hz0 : z = D.comp 0 m z := by
      apply D.ext_comp; intro p q
      rw [D.comp_of_mem p q (D.comp_mem 0 m z)]
      split_ifs with h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · by_cases hp : 0 < p
        · exact htop p q hp
        · exact hzm p q (by intro heq; apply h; ext <;> omega)
    have hdhz : D.dh z = 0 := by
      have h1 := congrArg (D.comp 1 m) hdz
      rw [map_zero, d_apply, map_add, D.comp_dh, D.comp_dv] at h1
      simp only [Nat.zero_lt_one, ↓reduceIte, Nat.sub_self, ← hz0] at h1
      have h2 : (if 0 < m then D.dv (D.comp 1 (m - 1) z) else 0) = 0 := by
        split_ifs with hq
        · rw [htop 1 (m - 1) (by omega), map_zero]
        · rfl
      rw [h2, add_zero] at h1; exact h1
    have hdvz : D.dv z = 0 := by
      rw [d_apply, hdhz, zero_add] at hdz; exact hdz
    have hzmem : z ∈ D.piece 0 m := by rw [hz0]; exact D.comp_mem 0 m z
    obtain ⟨y, _, hdhy, hdvy⟩ := hCol0 m hm z hzmem hdhz hdvz
    exact ⟨y, by rw [d_apply, hdhy, zero_add, hdvy]⟩
  | succ k ih =>
    intro hk z hzm htop hdz
    set p := k + 1
    set q := m - p
    have hpq : p + q = m := by omega
    have hdh_top : D.dh (D.comp p q z) = 0 := by
      have h1 := congrArg (D.comp (p + 1) q) hdz
      rw [map_zero, d_apply, map_add, D.comp_dh, D.comp_dv] at h1
      have h2 : (if 0 < q then D.dv (D.comp (p + 1) (q - 1) z) else 0) = 0 := by
        split_ifs with hq
        · rw [htop (p + 1) (q - 1) (by omega), map_zero]
        · rfl
      rw [h2, add_zero] at h1
      simpa using h1
    obtain ⟨y₀, hy₀mem, hdhy₀⟩ := hHoriz p q (by omega) (D.comp p q z) (D.comp_mem p q z) hdh_top
    have hy₀tot : y₀ ∈ D.totPiece (m - 1) := by
      have heq : (p - 1) + q = m - 1 := by omega
      rw [← heq]; exact D.piece_le_totPiece (p - 1) q hy₀mem
    let z' := z + D.d y₀
    have hz'm : z' ∈ D.totPiece m := by
      have hdy₀ := D.d_mem_totPiece hy₀tot
      have heq : m - 1 + 1 = m := by omega
      rw [heq] at hdy₀
      exact Submodule.add_mem _ hzm hdy₀
    have hz'top : ∀ p' q', k < p' → D.comp p' q' z' = 0 := by
      intro p' q' hp'
      by_cases hsum : p' + q' ≠ m
      · exact hz'm p' q' hsum
      · push_neg at hsum
        by_cases hgt : p < p'
        · rw [map_add, htop p' q' hgt, zero_add, d_apply, map_add,
            D.comp_of_mem p' q' (D.dh_mem hy₀mem), D.comp_of_mem p' q' (D.dv_mem hy₀mem)]
          have hne1 : (p', q') ≠ (p - 1 + 1, q) := fun heq => by
            have := congrArg Prod.fst heq; dsimp at this; omega
          have hne2 : (p', q') ≠ (p - 1, q + 1) := fun heq => by
            have := congrArg Prod.fst heq; dsimp at this; omega
          simp [hne1, hne2]
        · have hp'eq : p' = p := by omega
          have hq'eq : q' = q := by omega
          subst hp'eq; subst hq'eq
          rw [map_add, d_apply, map_add,
            D.comp_of_mem p q (D.dh_mem hy₀mem), D.comp_of_mem p q (D.dv_mem hy₀mem)]
          have heq1 : (p, q) = (p - 1 + 1, q) := by ext <;> simp; omega
          have hne2 : (p, q) ≠ (p - 1, q + 1) := fun heq => by
            have := congrArg Prod.fst heq; dsimp at this; omega
          rw [if_pos heq1, if_neg hne2, add_zero, hdhy₀, D.add_self_eq_zero]
    have hdz' : D.d z' = 0 := by rw [map_add, hdz, D.d_sq, add_zero]
    obtain ⟨y₁, hy₁⟩ := ih (by omega) z' hz'm hz'top hdz'
    refine ⟨y₀ + y₁, ?_⟩
    rw [map_add, hy₁, add_comm (D.d y₀), add_assoc, D.add_self_eq_zero, add_zero]

end BigradedDGA

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS
