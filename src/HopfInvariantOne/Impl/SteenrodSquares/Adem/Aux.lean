import HopfInvariantOne.Specs.SteenrodSquaresCupI
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Shared Definitions for the Cochain-Level Proof of Adem Relations (`M4D`)

Implements the combinatorial structures from
G. Brumfiel, A. M. Medina-Mardones, and J. Morgan,
*A Cochain Level Proof of Adem Relations in the Mod 2 Steenrod Algebra*
(J. Homotopy Relat. Struct. 16 (2021) 517–562, arXiv:2006.09354):

1. `BMMTheorem03 S`: the cohomology-level symmetric Adem identity (Theorem 0.3 & §5.3.1).
2. `NormBarE r d`, `normBarDiff`, `normBarAction`, `tildeX`, `barComp22`,
   `bmmSymCycle`, and `IsCoinvariantBoundary`: the normalized Barratt–Eccles
   chain complex `N_*(EΣ_r)` over `ℤ₂` and the symmetric cycle of Formula (3.6).
3. `BarE4ActionBundle`: the `Σ₄`-coinvariant chain action of `NormBarE 4` on
   mod 2 singular cocycles extending iterated Steenrod `cupI` products.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

/-- Cohomology-level symmetric Adem identity (BMM 2021, Theorem 0.3 & §5.3.1). -/
def BMMTheorem03 (S : SteenrodSquareOperations) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (n p q : ℕ)
    (_hp : p ≤ n) (_hq : q ≤ 2 * n) (x : SingCohomology X n),
    (∑ ℓ ∈ Finset.range (q / 2 + 1),
      if hℓ : q ≤ n + ℓ ∧ p + ℓ ≤ 2 * n then
        ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
          cohomologyCast (by omega : (n + (n + ℓ - q)) + (2 * n - p - ℓ) = 4 * n - p - q)
            (S.sq (2 * n - p - ℓ) (n + (n + ℓ - q)) (S.sq (n + ℓ - q) n x))
      else 0) +
    (∑ ℓ ∈ Finset.range (p / 2 + 1),
      if hℓ : q + ℓ ≤ 2 * n then
        ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) •
          cohomologyCast (by omega : (n + (n - p + ℓ)) + (2 * n - q - ℓ) = 4 * n - p - q)
            (S.sq (2 * n - q - ℓ) (n + (n - p + ℓ)) (S.sq (n - p + ℓ) n x))
      else 0) = 0

/-- An ordered `(d + 1)`-tuple of permutations in `Σ_r`. -/
abbrev BarTuple (r d : ℕ) : Type := Fin (d + 1) → Equiv.Perm (Fin r)

/-- Non-degeneracy predicate: no two adjacent permutations are equal. -/
def IsNonDegen {r d : ℕ} (t : BarTuple r d) : Prop :=
  ∀ i : Fin d, t i.castSucc ≠ t i.succ

instance {r d : ℕ} (t : BarTuple r d) : Decidable (IsNonDegen t) :=
  inferInstanceAs (Decidable (∀ i : Fin d, t i.castSucc ≠ t i.succ))

/-- Non-degenerate `(d + 1)`-tuples of permutations in `Σ_r`, forming a basis of `N_d(EΣ_r)`. -/
abbrev NormBarTuple (r d : ℕ) : Type := { t : BarTuple r d // IsNonDegen t }

/-- Normalized mod 2 bar chains `N_d(EΣ_r; ℤ₂)`. -/
abbrev NormBarE (r d : ℕ) : Type := NormBarTuple r d →₀ ZMod 2

/-- Cast a `NormBarE 4` chain along a degree equality. -/
noncomputable def barE4Cast {d₁ d₂ : ℕ} (h : d₁ = d₂) : NormBarE 4 d₁ ≃ₗ[ZMod 2] NormBarE 4 d₂ :=
  h ▸ LinearEquiv.refl (ZMod 2) (NormBarE 4 d₁)

/-- Left `Σ_r`-action on non-degenerate bar tuples. -/
def permActTuple {r d : ℕ} (σ : Equiv.Perm (Fin r)) (t : NormBarTuple r d) :
    NormBarTuple r d :=
  ⟨fun i => σ * t.1 i, fun i h => t.2 i (mul_left_cancel h)⟩

/-- Left `Σ_r`-action on `NormBarE r d`. -/
noncomputable def normBarAction (r d : ℕ) (σ : Equiv.Perm (Fin r)) :
    NormBarE r d →ₗ[ZMod 2] NormBarE r d :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTuple r d =>
    Finsupp.single (permActTuple σ t) (1 : ZMod 2)

/-- Mod 2 boundary operator `∂ : N_{d+1}(EΣ_r) → N_d(EΣ_r)`. -/
noncomputable def normBarDiff (r d : ℕ) :
    NormBarE r (d + 1) →ₗ[ZMod 2] NormBarE r d :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTuple r (d + 1) =>
    ∑ i : Fin (d + 2),
      if h : IsNonDegen (t.1 ∘ i.succAbove) then
        Finsupp.single ⟨t.1 ∘ i.succAbove, h⟩ (1 : ZMod 2)
      else 0

/-- The canonical non-degenerate generator `~x_d = (1, T, 1, T, ...)` in `N_d(EΣ₂)`. -/
def tildeX (d : ℕ) : NormBarTuple 2 d :=
  ⟨fun i => if Even i.1 then 1 else Equiv.swap 0 1, by
    intro i h
    simp only [Fin.coe_castSucc, Fin.val_succ] at h
    by_cases he : Even i.1
    · have ho : ¬ Even (i.1 + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp only [he, ho, ↓reduceIte] at h
      exact absurd h (by decide)
    · have ho : Even (i.1 + 1) := by rw [Nat.even_add_one]; exact he
      simp only [he, ho, ↓reduceIte] at h
      exact absurd h (by decide)⟩

/-- Parity bit of a permutation in `Σ₂`. -/
def perm2Bit (σ : Equiv.Perm (Fin 2)) : Bool := decide (σ 0 = 1)

/-- Symmetric group operad composition `Σ₂ × (Σ₂ × Σ₂) → D₈ ⊂ Σ₄` (BMM 2021, §4.1.3). -/
def operadMul22 (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 4) :=
  (if perm2Bit σ₂ then Equiv.swap 2 3 else 1) *
  (if perm2Bit σ₁ then Equiv.swap 0 1 else 1) *
  (if perm2Bit σ₀ then Equiv.swap 0 2 * Equiv.swap 1 3 else 1)

private lemma perm2Bit_injective : Function.Injective perm2Bit := by
  intro σ τ h
  have h01 : σ 0 = 1 ↔ τ 0 = 1 := by simpa [perm2Bit] using h
  have h0 : σ 0 = τ 0 := by
    ext
    have hσ := (σ 0).isLt
    have hτ := (τ 0).isLt
    have hσ1 : σ 0 = 1 ↔ (σ 0).1 = 1 := Fin.ext_iff
    have hτ1 : τ 0 = 1 ↔ (τ 0).1 = 1 := Fin.ext_iff
    omega
  ext x
  have hx := x.isLt
  by_cases hx0 : x.1 = 0
  · have : x = 0 := Fin.ext hx0
    subst this; exact congrArg Fin.val h0
  · have : x = 1 := Fin.ext (by omega)
    subst this
    have hne1 : (σ 1).1 ≠ (σ 0).1 := fun he => σ.injective.ne (by decide : (1 : Fin 2) ≠ 0) (Fin.ext he)
    have hne2 : (τ 1).1 ≠ (τ 0).1 := fun he => τ.injective.ne (by decide : (1 : Fin 2) ≠ 0) (Fin.ext he)
    have h0v : (σ 0).1 = (τ 0).1 := congrArg Fin.val h0
    have hσ1 := (σ 1).isLt
    have hτ1 := (τ 1).isLt
    have hτ0 := (τ 0).isLt
    omega

theorem operadMul22_injective {σ₀ σ₁ σ₂ τ₀ τ₁ τ₂ : Equiv.Perm (Fin 2)}
    (h : operadMul22 σ₀ σ₁ σ₂ = operadMul22 τ₀ τ₁ τ₂) :
    σ₀ = τ₀ ∧ σ₁ = τ₁ ∧ σ₂ = τ₂ := by
  have hb : perm2Bit σ₀ = perm2Bit τ₀ ∧ perm2Bit σ₁ = perm2Bit τ₁ ∧ perm2Bit σ₂ = perm2Bit τ₂ := by
    revert h
    unfold operadMul22
    generalize perm2Bit σ₀ = a₀
    generalize perm2Bit σ₁ = a₁
    generalize perm2Bit σ₂ = a₂
    generalize perm2Bit τ₀ = b₀
    generalize perm2Bit τ₁ = b₁
    generalize perm2Bit τ₂ = b₂
    cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      intro h <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; revert h; decide)
  exact ⟨perm2Bit_injective hb.1, perm2Bit_injective hb.2.1, perm2Bit_injective hb.2.2⟩

/-- An `(r, s, t)`-shuffle represented as a map `Fin (r + s + t) → Fin 3`. -/
def IsShuffle3 (r s t : ℕ) (π : Fin (r + s + t) → Fin 3) : Prop :=
  (Finset.univ.filter (fun k => π k = 0)).card = r ∧
  (Finset.univ.filter (fun k => π k = 1)).card = s ∧
  (Finset.univ.filter (fun k => π k = 2)).card = t

instance (r s t : ℕ) (π : Fin (r + s + t) → Fin 3) : Decidable (IsShuffle3 r s t π) := by
  unfold IsShuffle3; infer_instance

/-- Coordinate index `i_c(m)` along a 3-way shuffle `π` at step `m`. -/
def shuffleIdx {n : ℕ} (π : Fin n → Fin 3) (c : Fin 3) (m : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k.1 < m.1 ∧ π k = c)).card

private lemma shuffleIdx_le {n : ℕ} (π : Fin n → Fin 3) (c : Fin 3) (m : Fin (n + 1)) :
    shuffleIdx π c m ≤ (Finset.univ.filter (fun k : Fin n => π k = c)).card := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.2

private lemma shuffleIdx_succ_eq {n : ℕ} (π : Fin n → Fin 3) (m : Fin n) :
    shuffleIdx π (π m) m.succ = shuffleIdx π (π m) m.castSucc + 1 := by
  unfold shuffleIdx
  have hset : Finset.univ.filter (fun k : Fin n => k.1 < m.succ.1 ∧ π k = π m) =
      insert m (Finset.univ.filter (fun k : Fin n => k.1 < m.castSucc.1 ∧ π k = π m)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.coe_castSucc]
    constructor
    · intro ⟨hlt, hπ⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr ⟨h, hπ⟩
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | ⟨hlt, hπ⟩)
      · exact ⟨Nat.lt_succ_self _, rfl⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hπ⟩
  rw [hset, Finset.card_insert_of_not_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc, lt_irrefl, false_and,
    not_false_eq_true]

/-- The non-degenerate `EΣ₄` simplex obtained by applying `operadMul22` along a 3-way shuffle. -/
def shuffleTuple (r s t : ℕ) (x : NormBarTuple 2 r) (y : NormBarTuple 2 s)
    (z : NormBarTuple 2 t) (π : Fin (r + s + t) → Fin 3) (hπ : IsShuffle3 r s t π) :
    NormBarTuple 4 (r + s + t) :=
  ⟨fun m =>
    operadMul22
      (x.1 ⟨shuffleIdx π 0 m, Nat.lt_succ_of_le ((shuffleIdx_le π 0 m).trans hπ.1.le)⟩)
      (y.1 ⟨shuffleIdx π 1 m, Nat.lt_succ_of_le ((shuffleIdx_le π 1 m).trans hπ.2.1.le)⟩)
      (z.1 ⟨shuffleIdx π 2 m, Nat.lt_succ_of_le ((shuffleIdx_le π 2 m).trans hπ.2.2.le)⟩),
   by
    intro m heq
    have hmul := operadMul22_injective heq
    have hstep := shuffleIdx_succ_eq π m
    generalize hpm : π m = c
    rw [hpm] at hstep
    fin_cases c
    · change shuffleIdx π 0 m.succ = shuffleIdx π 0 m.castSucc + 1 at hstep
      have hlt : shuffleIdx π 0 m.castSucc < r := by
        have hle := (shuffleIdx_le π 0 m.succ).trans hπ.1.le
        omega
      let idx : Fin r := ⟨shuffleIdx π 0 m.castSucc, hlt⟩
      have heq1 : (⟨shuffleIdx π 0 m.castSucc, Nat.lt_succ_of_le ((shuffleIdx_le π 0 m.castSucc).trans hπ.1.le)⟩ : Fin (r + 1)) = idx.castSucc := rfl
      have heq2 : (⟨shuffleIdx π 0 m.succ, Nat.lt_succ_of_le ((shuffleIdx_le π 0 m.succ).trans hπ.1.le)⟩ : Fin (r + 1)) = idx.succ := Fin.ext hstep
      exact x.2 idx (by simpa only [heq1, heq2] using hmul.1)
    · change shuffleIdx π 1 m.succ = shuffleIdx π 1 m.castSucc + 1 at hstep
      have hlt : shuffleIdx π 1 m.castSucc < s := by
        have hle := (shuffleIdx_le π 1 m.succ).trans hπ.2.1.le
        omega
      let idx : Fin s := ⟨shuffleIdx π 1 m.castSucc, hlt⟩
      have heq1 : (⟨shuffleIdx π 1 m.castSucc, Nat.lt_succ_of_le ((shuffleIdx_le π 1 m.castSucc).trans hπ.2.1.le)⟩ : Fin (s + 1)) = idx.castSucc := rfl
      have heq2 : (⟨shuffleIdx π 1 m.succ, Nat.lt_succ_of_le ((shuffleIdx_le π 1 m.succ).trans hπ.2.1.le)⟩ : Fin (s + 1)) = idx.succ := Fin.ext hstep
      exact y.2 idx (by simpa only [heq1, heq2] using hmul.2.1)
    · change shuffleIdx π 2 m.succ = shuffleIdx π 2 m.castSucc + 1 at hstep
      have hlt : shuffleIdx π 2 m.castSucc < t := by
        have hle := (shuffleIdx_le π 2 m.succ).trans hπ.2.2.le
        omega
      let idx : Fin t := ⟨shuffleIdx π 2 m.castSucc, hlt⟩
      have heq1 : (⟨shuffleIdx π 2 m.castSucc, Nat.lt_succ_of_le ((shuffleIdx_le π 2 m.castSucc).trans hπ.2.2.le)⟩ : Fin (t + 1)) = idx.castSucc := rfl
      have heq2 : (⟨shuffleIdx π 2 m.succ, Nat.lt_succ_of_le ((shuffleIdx_le π 2 m.succ).trans hπ.2.2.le)⟩ : Fin (t + 1)) = idx.succ := Fin.ext hstep
      exact z.2 idx (by simpa only [heq1, heq2] using hmul.2.2)⟩

/-- Barratt–Eccles operad composition `N_r(EΣ₂) × N_s(EΣ₂) × N_t(EΣ₂) → N_{r+s+t}(EΣ₄)`
(BMM 2021, §4.4.1–4.4.2). -/
noncomputable def barComp22 (r s t : ℕ) (x : NormBarTuple 2 r) (y : NormBarTuple 2 s)
    (z : NormBarTuple 2 t) : NormBarE 4 (r + s + t) :=
  ∑ π : Fin (r + s + t) → Fin 3,
    if hπ : IsShuffle3 r s t π then
      Finsupp.single (shuffleTuple r s t x y z π hπ) (1 : ZMod 2)
    else 0

/-- The symmetric Adem cycle in `N_{p+q}(EΣ₄)` from BMM 2021, Corollary 3.3 & Formula (3.6). -/
noncomputable def bmmSymCycle (p q : ℕ) : NormBarE 4 (p + q) :=
  (∑ ℓ ∈ Finset.range (q / 2 + 1),
    if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
      ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
        barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
          (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
            (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))
    else 0) +
  (∑ ℓ ∈ Finset.range (p / 2 + 1),
    if hℓ : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p then
      ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) •
        barE4Cast (by omega : (q + 2 * ℓ - p) + (p - ℓ) + (p - ℓ) = p + q)
          (barComp22 (q + 2 * ℓ - p) (p - ℓ) (p - ℓ)
            (tildeX (q + 2 * ℓ - p)) (tildeX (p - ℓ)) (tildeX (p - ℓ)))
    else 0)

/-- A chain `c ∈ N_d(EΣ₄)` is a boundary in the `Σ₄`-coinvariant complex `N_*(BΣ₄)`. -/
def IsCoinvariantBoundary {d : ℕ} (c : NormBarE 4 d) : Prop :=
  ∃ (z : NormBarE 4 (d + 1)) (w : Equiv.Perm (Fin 4) → NormBarE 4 d),
    c = normBarDiff 4 d z + ∑ σ : Equiv.Perm (Fin 4), (normBarAction 4 d σ (w σ) + w σ)

/-- The Barratt–Eccles `E₄` operad action on mod 2 singular cocycles (BMM 2021, §4, Lemma 4.1). -/
def BarE4ActionBundle : Prop :=
  ∃ act : ∀ {X : Type} [TopologicalSpace X] (n d : ℕ), d ≤ 4 * n →
      NormBarE 4 d →ₗ[ZMod 2] (LinearMap.ker (coboundary X n) → SingCochain X (4 * n - d)),
    (∀ {X : Type} [TopologicalSpace X] (n d : ℕ) (hd : d ≤ 4 * n)
      (σ : Equiv.Perm (Fin 4)) (c : NormBarE 4 d) (α : LinearMap.ker (coboundary X n)),
      act n d hd (normBarAction 4 d σ c) α = act n d hd c α) ∧
    (∀ {X : Type} [TopologicalSpace X] (n d : ℕ) (hd1 : d + 1 ≤ 4 * n)
      (z : NormBarE 4 (d + 1)) (α : LinearMap.ker (coboundary X n)),
      act n d (by omega) (normBarDiff 4 d z) α =
        cochainCast (by omega : 4 * n - (d + 1) + 1 = 4 * n - d)
          (coboundary X (4 * n - (d + 1)) (act n (d + 1) hd1 z α))) ∧
    (∀ {X : Type} [TopologicalSpace X] (n r s t : ℕ) (h : r + s + t ≤ 4 * n)
      (α : LinearMap.ker (coboundary X n)),
      act n (r + s + t) h (barComp22 r s t (tildeX r) (tildeX s) (tildeX t)) α =
        if hs : s ≤ n then
          if ht : t ≤ n then
            cochainCast (by omega : (n + n - s) + (n + n - t) - r = 4 * n - (r + s + t))
              (cupI r (n + n - s) (n + n - t) (cupI s n n α.1 α.1) (cupI t n n α.1 α.1))
          else 0
        else 0)

end HopfInvariantOne.Impl.SteenrodSquares.Adem
