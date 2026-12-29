import HopfInvariantOne.Impl.SteenrodSquares.Adem.BarComplex

/-!
# Eilenberg–Zilber, Alexander–Whitney, and `V₄` Symmetry Maps (`M4D`)

Implements the combinatorial chain maps of BMM (2021) §3 between `N_*(EΣ₂) ⊗ N_*(EΣ₂)`,
`N_*(E(Σ₂ × Σ₂))`, `N_*(EΣ₂)^{⊗ 3}`, and `N_*(EΣ₄)`:

1. `Σ₂` and `V₄ ⊂ D₈ ⊂ Σ₄` group identities (`e2Tuple`, `v4Mul`, `swap12`).
2. Injective homomorphism pushforward `mapBarG` and `joinHomotopy_coinvariantBoundary`.
3. 2-way Eilenberg–Zilber shuffle map `ezV4` and its `V₄`-equivariant boundary formula.
4. `barCompV4_sym_coinv`: `barCompV4 q p + barCompV4 p q` is a `Σ₄`-coinvariant boundary
   (BMM §3.1, Application 1 of the canonical join homotopy `J_{(1 2)}`).
5. Alexander–Whitney map `awV4` with `awV4 ∘ ezV4 = id`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

/-! ### Part 1: `Σ₂`, `V₄`, and `D₈ ⊂ Σ₄` Group Identities -/

/-- The non-trivial transposition `T = (0 1) ∈ Σ₂`. -/
abbrev perm2Swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Convert a `Bool` parity bit to an element of `Σ₂`. -/
def perm2OfBool (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then perm2Swap else 1

lemma perm2Bit_perm2OfBool (b : Bool) : perm2Bit (perm2OfBool b) = b := by
  cases b <;> decide

lemma perm2OfBool_perm2Bit (σ : Equiv.Perm (Fin 2)) : perm2OfBool (perm2Bit σ) = σ := by
  have h : σ = 1 ∨ σ = perm2Swap := by
    by_cases h0 : σ 0 = 0
    · left
      ext x; fin_cases x
      · exact congrArg Fin.val h0
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        have hlt := (σ 1).isLt
        have hne0 : (σ 1).1 ≠ 0 := fun hz => hne (Fin.ext hz)
        change (σ 1).1 = ((1 : Equiv.Perm (Fin 2)) 1).1
        simp only [Equiv.Perm.one_apply, Fin.val_one]
        omega
    · right
      have h01 : σ 0 = 1 := by
        have hlt := (σ 0).isLt
        have : (σ 0).1 ≠ 0 := fun hz => h0 (Fin.ext hz)
        exact Fin.ext (by omega)
      ext x; fin_cases x
      · exact congrArg Fin.val h01
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h01] at hne
        have hlt := (σ 1).isLt
        have hne1 : (σ 1).1 ≠ 1 := fun hz => hne (Fin.ext hz)
        change (σ 1).1 = (perm2Swap 1).1
        have hp1 : (perm2Swap 1).1 = 0 := by decide
        omega
  rcases h with rfl | rfl <;> decide

lemma perm2Bit_mul (σ τ : Equiv.Perm (Fin 2)) :
    perm2Bit (σ * τ) = xor (perm2Bit σ) (perm2Bit τ) := by
  rw [← perm2OfBool_perm2Bit σ, ← perm2OfBool_perm2Bit τ]
  cases perm2Bit σ <;> cases perm2Bit τ <;> decide

lemma perm2OfBool_xor (a b : Bool) :
    perm2OfBool (xor a b) = perm2OfBool a * perm2OfBool b := by
  cases a <;> cases b <;> decide

/-- Canonical basis element `T^b ~x_d ∈ N_d(EΣ₂)`. -/
def e2Tuple (d : ℕ) (b : Bool) : NormBarTuple 2 d :=
  permActTuple (perm2OfBool b) (tildeX d)

lemma e2Tuple_apply (d : ℕ) (b : Bool) (i : Fin (d + 1)) :
    (e2Tuple d b).1 i = perm2OfBool (xor b (decide (¬ Even i.1))) := by
  simp only [e2Tuple, permActTuple, tildeX]
  by_cases he : Even i.1
  · simp only [he, not_true_eq_false, decide_false, Bool.xor_false, ↓reduceIte, mul_one]
  · simp only [he, not_false_eq_true, decide_true, ↓reduceIte]
    cases b <;> decide

lemma e2Tuple_zero_bit (d : ℕ) (b : Bool) :
    perm2Bit ((e2Tuple d b).1 0) = b := by
  rw [e2Tuple_apply]
  simp only [Fin.val_zero, Even.zero, not_true_eq_false, decide_false, Bool.xor_false,
    perm2Bit_perm2OfBool]

lemma e2Tuple_act (d : ℕ) (σ : Equiv.Perm (Fin 2)) (b : Bool) :
    permActTuple σ (e2Tuple d b) = e2Tuple d (xor (perm2Bit σ) b) := by
  apply Subtype.ext; funext i
  simp only [permActTuple, e2Tuple_apply]
  conv_lhs => rw [← perm2OfBool_perm2Bit σ]
  rw [← perm2OfBool_xor, Bool.xor_assoc]

/-- Every non-degenerate tuple in `N_d(EΣ₂)` is `e2Tuple d (perm2Bit (t.1 0))`. -/
lemma normBarTuple2_eq_e2Tuple {d : ℕ} (t : NormBarTuple 2 d) :
    t = e2Tuple d (perm2Bit (t.1 0)) := by
  apply Subtype.ext; funext i
  induction i using Fin.induction with
  | zero =>
    rw [e2Tuple_apply]
    simp only [Fin.val_zero, Even.zero, not_true_eq_false, decide_false, Bool.xor_false,
      perm2OfBool_perm2Bit]
  | succ j ih =>
    have hne : t.1 j.castSucc ≠ t.1 j.succ := t.2 j
    rw [ih, e2Tuple_apply] at hne
    rw [e2Tuple_apply]
    have hbit : perm2Bit (t.1 j.succ) ≠ xor (perm2Bit (t.1 0)) (decide (¬ Even j.1)) := by
      intro heq
      apply hne
      rw [← perm2OfBool_perm2Bit (t.1 j.succ), heq, Fin.coe_castSucc]
    have hparity : decide (¬ Even j.succ.1) = !(decide (¬ Even j.1)) := by
      simp only [Fin.val_succ, Nat.even_add_one]
      by_cases he : Even j.1 <;> simp [he]
    rw [hparity, ← perm2OfBool_perm2Bit (t.1 j.succ)]
    congr 1
    generalize perm2Bit (t.1 j.succ) = x at hbit ⊢
    generalize perm2Bit (t.1 0) = y at hbit ⊢
    generalize decide (¬ Even j.1) = p at hbit ⊢
    cases x <;> cases y <;> cases p <;> simp_all

lemma e2Tuple_injective (d : ℕ) : Function.Injective (e2Tuple d) := by
  intro a b h
  have := congrArg (fun u => perm2Bit (u.1 0)) h
  simpa only [e2Tuple_zero_bit] using this

/-- The Klein four-subgroup embedding `V₄ = Σ₂ × Σ₂ ↪ D₈ ⊂ Σ₄`
sending `(σ₁, σ₂) ↦ operadMul22 σ₁ σ₂ σ₂`. -/
def v4Mul (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 4) :=
  operadMul22 p.1 p.2 p.2

lemma v4Mul_one : v4Mul 1 = 1 := by
  unfold v4Mul operadMul22
  decide

lemma v4Mul_mul (p q : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    v4Mul (p * q) = v4Mul p * v4Mul q := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  change operadMul22 (p₁ * q₁) (p₂ * q₂) (p₂ * q₂) =
    operadMul22 p₁ p₂ p₂ * operadMul22 q₁ q₂ q₂
  unfold operadMul22
  simp only [perm2Bit_mul]
  cases perm2Bit p₁ <;> cases perm2Bit p₂ <;> cases perm2Bit q₁ <;> cases perm2Bit q₂ <;> decide

/-- `v4Mul` as a group homomorphism `Σ₂ × Σ₂ →* Σ₄`. -/
def v4MulHom : (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) →* Equiv.Perm (Fin 4) where
  toFun := v4Mul
  map_one' := v4Mul_one
  map_mul' := v4Mul_mul

lemma v4Mul_injective : Function.Injective v4Mul := by
  rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ h
  have h' := operadMul22_injective h
  exact Prod.ext h'.1 h'.2.1

/-- The transposition `(1 2) ∈ Σ₄` (1-indexed `(2 3)` in BMM §3.1) that swaps the two factors of `V₄`. -/
abbrev swap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

lemma swap12_mul_self : swap12 * swap12 = 1 := by decide

lemma swap12_conj_v4Mul (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    swap12 * v4Mul p * swap12 = v4Mul (p.2, p.1) := by
  rcases p with ⟨p₁, p₂⟩
  change swap12 * operadMul22 p₁ p₂ p₂ * swap12 = operadMul22 p₂ p₁ p₁
  unfold operadMul22
  cases perm2Bit p₁ <;> cases perm2Bit p₂ <;> decide

lemma v4Mul_operadMul22 (τ₁ τ₂ σ₀ σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    v4Mul (τ₁, τ₂) * operadMul22 σ₀ σ₁ σ₂ =
      operadMul22 (τ₁ * σ₀)
        (τ₂ * (if perm2Bit τ₁ then σ₂ else σ₁))
        (τ₂ * (if perm2Bit τ₁ then σ₁ else σ₂)) := by
  rw [← perm2OfBool_perm2Bit τ₁, ← perm2OfBool_perm2Bit τ₂, ← perm2OfBool_perm2Bit σ₀,
    ← perm2OfBool_perm2Bit σ₁, ← perm2OfBool_perm2Bit σ₂]
  cases perm2Bit τ₁ <;> cases perm2Bit τ₂ <;>
    cases perm2Bit σ₀ <;> cases perm2Bit σ₁ <;> cases perm2Bit σ₂ <;> decide

lemma operadMul22_act_a (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    operadMul22 perm2Swap 1 1 * operadMul22 σ₀ σ₁ σ₂ =
      operadMul22 (perm2Swap * σ₀) σ₂ σ₁ := by
  have h := v4Mul_operadMul22 perm2Swap 1 σ₀ σ₁ σ₂
  simpa only [v4Mul, show perm2Bit perm2Swap = true by decide, ↓reduceIte, one_mul] using h

lemma operadMul22_act_b (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    operadMul22 1 perm2Swap 1 * operadMul22 σ₀ σ₁ σ₂ =
      operadMul22 σ₀ (perm2Swap * σ₁) σ₂ := by
  unfold operadMul22
  simp only [perm2Bit_mul, show perm2Bit (1 : Equiv.Perm (Fin 2)) = false by decide,
    show perm2Bit perm2Swap = true by decide, ↓reduceIte]
  cases perm2Bit σ₀ <;> cases perm2Bit σ₁ <;> cases perm2Bit σ₂ <;> decide

lemma operadMul22_act_c (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    operadMul22 1 1 perm2Swap * operadMul22 σ₀ σ₁ σ₂ =
      operadMul22 σ₀ σ₁ (perm2Swap * σ₂) := by
  unfold operadMul22
  simp only [perm2Bit_mul, show perm2Bit (1 : Equiv.Perm (Fin 2)) = false by decide,
    show perm2Bit perm2Swap = true by decide, ↓reduceIte]
  cases perm2Bit σ₀ <;> cases perm2Bit σ₁ <;> cases perm2Bit σ₂ <;> decide

/-! ### Part 2: Pushforward Along Injective Maps & Coinvariant Homotopy Lemma -/

/-- Push forward a non-degenerate bar tuple along an injective map `f : G → H`. -/
def mapBarTupleG {G H : Type} (f : G → H) (hf : Function.Injective f) {d : ℕ}
    (t : NormBarTupleG G d) : NormBarTupleG H d :=
  ⟨fun i => f (t.1 i), fun i h => t.2 i (hf h)⟩

/-- Push forward a normalized bar chain along an injective map `f : G → H`. -/
noncomputable def mapBarG {G H : Type} [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : Function.Injective f) (d : ℕ) :
    NormBarG G d →ₗ[ZMod 2] NormBarG H d :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTupleG G d =>
    Finsupp.single (mapBarTupleG f hf t) (1 : ZMod 2)

lemma mapBarG_single {G H : Type} [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : Function.Injective f) (d : ℕ) (t : NormBarTupleG G d) :
    mapBarG f hf d (Finsupp.single t 1) = Finsupp.single (mapBarTupleG f hf t) 1 := by
  simp only [mapBarG, Finsupp.linearCombination_single, one_smul]

lemma mapBarG_diff {G H : Type} [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : Function.Injective f) (d : ℕ) (x : NormBarG G (d + 1)) :
    normBarDiffG H d (mapBarG f hf (d + 1) x) = mapBarG f hf d (normBarDiffG G d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul]; congr 1
    simp only [mapBarG_single, normBarDiffG, Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : IsNonDegenG ((mapBarTupleG f hf t).1 ∘ i.succAbove) ↔ IsNonDegenG (t.1 ∘ i.succAbove) := by
      constructor
      · intro h j heq; exact h j (congrArg f heq)
      · intro h j heq; exact h j (hf heq)
    by_cases hnd : IsNonDegenG (t.1 ∘ i.succAbove)
    · rw [dif_pos (hiff.mpr hnd), dif_pos hnd, mapBarG_single]
      rfl
    · rw [dif_neg (fun h => hnd (hiff.mp h)), dif_neg hnd, map_zero]

lemma mapBarG_aug4 {G : Type} [DecidableEq G]
    (f : G → Equiv.Perm (Fin 4)) (hf : Function.Injective f) (t : NormBarTupleG G 0) :
    normBarAug4 (mapBarG f hf 0 (Finsupp.single t 1)) = 1 := by
  rw [mapBarG_single]
  simp only [normBarAug4, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

lemma mapBarG_action {G H : Type} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    (f : G →* H) (hf : Function.Injective f) (d : ℕ) (g : G) (x : NormBarG G d) :
    mapBarG f hf d (normBarActionG G d g x) = normBarActionG H d (f g) (mapBarG f hf d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul]; congr 1
    simp only [normBarActionG, mapBarG_single, Finsupp.linearCombination_single, one_smul]
    congr 1
    apply Subtype.ext; funext i
    simp only [mapBarTupleG, permActTupleG, map_mul]

/-- Right multiplication by `g ∈ Σ₄` on `N_d(EΣ₄)`: a `Σ₄`-equivariant chain automorphism. -/
noncomputable def rightMulE4 (g : Equiv.Perm (Fin 4)) (d : ℕ) :
    NormBarE 4 d →ₗ[ZMod 2] NormBarE 4 d :=
  mapBarG (fun σ => σ * g) (mul_left_injective g) d

lemma rightMulE4_single (g : Equiv.Perm (Fin 4)) (d : ℕ) (t : NormBarTuple 4 d) :
    rightMulE4 g d (Finsupp.single t (1 : ZMod 2)) =
      Finsupp.single (mapBarTupleG (fun σ => σ * g) (mul_left_injective g) t) (1 : ZMod 2) :=
  mapBarG_single (fun σ => σ * g) (mul_left_injective g) d t

lemma rightMulE4_equivariant (g : Equiv.Perm (Fin 4)) (d : ℕ)
    (τ : Equiv.Perm (Fin 4)) (x : NormBarE 4 d) :
    rightMulE4 g d (normBarAction 4 d τ x) = normBarAction 4 d τ (rightMulE4 g d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul]; congr 1
    rw [normBarAction_single, rightMulE4_single, rightMulE4_single, normBarAction_single]
    apply congrArg (fun u => Finsupp.single u (1 : ZMod 2))
    apply Subtype.ext; funext i
    exact mul_assoc _ _ _

lemma rightMulE4_diff (g : Equiv.Perm (Fin 4)) (d : ℕ) (x : NormBarE 4 (d + 1)) :
    normBarDiff 4 d (rightMulE4 g (d + 1) x) = rightMulE4 g d (normBarDiff 4 d x) :=
  mapBarG_diff (fun σ => σ * g) (mul_left_injective g) d x

lemma rightMulE4_aug (g : Equiv.Perm (Fin 4)) (t : NormBarTuple 4 0) :
    normBarAug4 (rightMulE4 g 0 (Finsupp.single t 1)) = 1 :=
  mapBarG_aug4 (fun σ => σ * g) (mul_left_injective g) t

/-- Pushforward `v4ToE4 : N_d(E(Σ₂ × Σ₂)) → N_d(EΣ₄)` along `v4Mul`. -/
noncomputable def v4ToE4 (d : ℕ) :
    NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d →ₗ[ZMod 2] NormBarE 4 d :=
  mapBarG v4Mul v4Mul_injective d

lemma v4ToE4_single (d : ℕ) (t : NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d) :
    v4ToE4 d (Finsupp.single t (1 : ZMod 2)) =
      Finsupp.single (mapBarTupleG v4Mul v4Mul_injective t) (1 : ZMod 2) :=
  mapBarG_single v4Mul v4Mul_injective d t

lemma v4ToE4_equivariant (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (x : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d) :
    v4ToE4 d (normBarActionG _ d g x) = normBarAction 4 d (v4MulHom g) (v4ToE4 d x) :=
  mapBarG_action v4MulHom v4Mul_injective d g x

lemma v4ToE4_diff (d : ℕ) (x : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (d + 1)) :
    normBarDiff 4 d (v4ToE4 (d + 1) x) = v4ToE4 d (normBarDiffG _ d x) :=
  mapBarG_diff v4Mul v4Mul_injective d x

lemma v4ToE4_aug (t : NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) 0) :
    normBarAug4 (v4ToE4 0 (Finsupp.single t 1)) = 1 :=
  mapBarG_aug4 v4Mul v4Mul_injective t

/-- Fundamental coinvariant boundary principle from `joinHomotopy`:
if `φ₀, φ₁ : N_*(EG) → N_*(EΣ₄)` are `ι`-equivariant augmentation-preserving chain maps
and `x ∈ N_d(EG)` is a `G`-coinvariant cycle, then `φ₁(x) + φ₀(x)` is a `Σ₄`-coinvariant boundary. -/
theorem joinHomotopy_coinvariantBoundary
    {G : Type} [Group G] [DecidableEq G]
    (ι : G →* Equiv.Perm (Fin 4))
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (h0_eq : ∀ d g x, φ₀ d (normBarActionG G d g x) = normBarAction 4 d (ι g) (φ₀ d x))
    (h1_eq : ∀ d g x, φ₁ d (normBarActionG G d g x) = normBarAction 4 d (ι g) (φ₁ d x))
    (h0_diff : ∀ d x, normBarDiff 4 d (φ₀ (d + 1) x) = φ₀ d (normBarDiffG G d x))
    (h1_diff : ∀ d x, normBarDiff 4 d (φ₁ (d + 1) x) = φ₁ d (normBarDiffG G d x))
    (h0_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₀ 0 (Finsupp.single t 1)) = 1)
    (h1_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₁ 0 (Finsupp.single t 1)) = 1)
    (d : ℕ) (x : NormBarG G d)
    (hcyc : ∀ d' (hd : d = d' + 1),
      ∃ (S : Finset G) (w : G → NormBarG G d'),
        normBarDiffG G d' (hd ▸ x) = ∑ g ∈ S, (normBarActionG G d' g (w g) + w g)) :
    IsCoinvariantBoundary (φ₁ d x + φ₀ d x) := by
  cases d with
  | zero =>
    rw [← joinHomotopy_boundary_zero φ₀ φ₁ h0_aug h1_aug x]
    exact IsCoinvariantBoundary.of_diff _
  | succ d' =>
    obtain ⟨S, w, hw⟩ := hcyc d' rfl
    rw [← joinHomotopy_boundary_succ φ₀ φ₁ h0_diff h1_diff h0_aug h1_aug d' x]
    apply IsCoinvariantBoundary.add (IsCoinvariantBoundary.of_diff _)
    rw [hw, map_sum]
    apply IsCoinvariantBoundary.sum
    intro g _
    rw [map_add, joinHomotopy_equivariant ι φ₀ φ₁ h0_eq h1_eq d' g (w g)]
    exact IsCoinvariantBoundary.of_action_diff (ι g) _

/-! ### Part 3: 2-Way Eilenberg–Zilber Shuffle Map `ezV4` -/

/-- A 2-way `(r, s)`-shuffle represented as `π : Fin (r + s) → Bool`
(`false` steps the first factor, `true` steps the second). -/
def IsShuffle2 (r s : ℕ) (π : Fin (r + s) → Bool) : Prop :=
  (Finset.univ.filter (fun k => π k = false)).card = r ∧
  (Finset.univ.filter (fun k => π k = true)).card = s

instance (r s : ℕ) (π : Fin (r + s) → Bool) : Decidable (IsShuffle2 r s π) := by
  unfold IsShuffle2; infer_instance

/-- Coordinate index along a 2-way shuffle `π` at step `m`. -/
def shuffle2Idx {n : ℕ} (π : Fin n → Bool) (c : Bool) (m : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k.1 < m.1 ∧ π k = c)).card

lemma shuffle2Idx_le {n : ℕ} (π : Fin n → Bool) (c : Bool) (m : Fin (n + 1)) :
    shuffle2Idx π c m ≤ (Finset.univ.filter (fun k : Fin n => π k = c)).card := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.2

lemma shuffle2Idx_zero {n : ℕ} (π : Fin n → Bool) (c : Bool) :
    shuffle2Idx π c 0 = 0 := by
  unfold shuffle2Idx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  simp only [Fin.val_zero, Nat.not_lt_zero, false_and, not_false_eq_true]

lemma shuffle2Idx_last {n : ℕ} (π : Fin n → Bool) (c : Bool) :
    shuffle2Idx π c (Fin.last n) = (Finset.univ.filter (fun k : Fin n => π k = c)).card := by
  unfold shuffle2Idx
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, k.isLt]

lemma shuffle2Idx_succ_eq {n : ℕ} (π : Fin n → Bool) (m : Fin n) :
    shuffle2Idx π (π m) m.succ = shuffle2Idx π (π m) m.castSucc + 1 := by
  unfold shuffle2Idx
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

lemma shuffle2Idx_succ_ne {n : ℕ} (π : Fin n → Bool) (c : Bool) (m : Fin n) (hne : π m ≠ c) :
    shuffle2Idx π c m.succ = shuffle2Idx π c m.castSucc := by
  unfold shuffle2Idx
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.coe_castSucc]
  constructor
  · intro ⟨hlt, hπ⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact ⟨h, hπ⟩
    · have : k = m := Fin.ext h
      subst this; exact absurd hπ hne
  · intro ⟨hlt, hπ⟩
    exact ⟨Nat.lt_succ_of_lt hlt, hπ⟩

lemma shuffle2Idx_add {n : ℕ} (π : Fin n → Bool) (m : Fin (n + 1)) :
    shuffle2Idx π false m + shuffle2Idx π true m = m.1 := by
  unfold shuffle2Idx
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin n => k.1 < m.1 ∧ π k = false))
      (Finset.univ.filter (fun k : Fin n => k.1 < m.1 ∧ π k = true)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; rw [h1.2] at h2; cases h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter (fun k : Fin n => k.1 < m.1 ∧ π k = false)) ∪
      (Finset.univ.filter (fun k : Fin n => k.1 < m.1 ∧ π k = true)) =
      Finset.univ.filter (fun k : Fin n => k.1 < m.1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases π k <;> simp
  rw [hunion]
  have hcard : (Finset.univ.filter (fun k : Fin n => k.1 < m.1)).card = (Finset.range m.1).card := by
    refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
  rw [hcard, Finset.card_range]

/-- The non-degenerate `E(Σ₂ × Σ₂)` simplex along a 2-way shuffle `π`. -/
def shuffle2Tuple (r s : ℕ) (x : NormBarTuple 2 r) (y : NormBarTuple 2 s)
    (π : Fin (r + s) → Bool) (hπ : IsShuffle2 r s π) :
    NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (r + s) :=
  ⟨fun m =>
    (x.1 ⟨shuffle2Idx π false m, Nat.lt_succ_of_le ((shuffle2Idx_le π false m).trans hπ.1.le)⟩,
     y.1 ⟨shuffle2Idx π true m, Nat.lt_succ_of_le ((shuffle2Idx_le π true m).trans hπ.2.le)⟩),
   by
    intro m heq
    have hstep := shuffle2Idx_succ_eq π m
    generalize hpm : π m = c
    rw [hpm] at hstep
    cases c
    · change shuffle2Idx π false m.succ = shuffle2Idx π false m.castSucc + 1 at hstep
      have hlt : shuffle2Idx π false m.castSucc < r := by
        have hle := (shuffle2Idx_le π false m.succ).trans hπ.1.le; omega
      let idx : Fin r := ⟨shuffle2Idx π false m.castSucc, hlt⟩
      have h1 := congrArg Prod.fst heq
      have heq1 : (⟨shuffle2Idx π false m.castSucc, Nat.lt_succ_of_le ((shuffle2Idx_le π false m.castSucc).trans hπ.1.le)⟩ : Fin (r + 1)) = idx.castSucc := rfl
      have heq2 : (⟨shuffle2Idx π false m.succ, Nat.lt_succ_of_le ((shuffle2Idx_le π false m.succ).trans hπ.1.le)⟩ : Fin (r + 1)) = idx.succ := Fin.ext hstep
      exact x.2 idx (by simpa only [heq1, heq2] using h1)
    · change shuffle2Idx π true m.succ = shuffle2Idx π true m.castSucc + 1 at hstep
      have hlt : shuffle2Idx π true m.castSucc < s := by
        have hle := (shuffle2Idx_le π true m.succ).trans hπ.2.le; omega
      let idx : Fin s := ⟨shuffle2Idx π true m.castSucc, hlt⟩
      have h2 := congrArg Prod.snd heq
      have heq1 : (⟨shuffle2Idx π true m.castSucc, Nat.lt_succ_of_le ((shuffle2Idx_le π true m.castSucc).trans hπ.2.le)⟩ : Fin (s + 1)) = idx.castSucc := rfl
      have heq2 : (⟨shuffle2Idx π true m.succ, Nat.lt_succ_of_le ((shuffle2Idx_le π true m.succ).trans hπ.2.le)⟩ : Fin (s + 1)) = idx.succ := Fin.ext hstep
      exact y.2 idx (by simpa only [heq1, heq2] using h2)⟩

/-- Eilenberg–Zilber shuffle product `N_r(EΣ₂) × N_s(EΣ₂) → N_{r+s}(E(Σ₂ × Σ₂))`. -/
noncomputable def ezV4Tuple (r s : ℕ) (x : NormBarTuple 2 r) (y : NormBarTuple 2 s) :
    NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (r + s) :=
  ∑ π : Fin (r + s) → Bool,
    if hπ : IsShuffle2 r s π then
      Finsupp.single (shuffle2Tuple r s x y π hπ) (1 : ZMod 2)
    else 0

/-- `V₄`-composition in `N_{r+s}(EΣ₄)` via `v4Mul`. -/
noncomputable def barCompV4 (r s : ℕ) (x : NormBarTuple 2 r) (y : NormBarTuple 2 s) :
    NormBarE 4 (r + s) :=
  v4ToE4 (r + s) (ezV4Tuple r s x y)

lemma ezV4Tuple_action (r s : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin 2))
    (x : NormBarTuple 2 r) (y : NormBarTuple 2 s) :
    normBarActionG _ (r + s) (σ₁, σ₂) (ezV4Tuple r s x y) =
      ezV4Tuple r s (permActTuple σ₁ x) (permActTuple σ₂ y) := by
  unfold ezV4Tuple
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsShuffle2 r s π
  · rw [dif_pos hπ, dif_pos hπ]
    simp only [normBarActionG, Finsupp.linearCombination_single, one_smul]
    congr 1
  · rw [dif_neg hπ, dif_neg hπ, map_zero]

/-- Conjugating `barCompV4 r s x y` by `swap12` swaps the two factors! -/
lemma swap12_rightMul_barCompV4 (r s : ℕ) (x : NormBarTuple 2 r) (y : NormBarTuple 2 s) :
    normBarAction 4 (r + s) swap12 (rightMulE4 swap12 (r + s) (barCompV4 r s x y)) =
      barE4Cast (Nat.add_comm s r) (barCompV4 s r y x) := by
  unfold barCompV4 ezV4Tuple
  simp only [map_sum]
  let boolNotEquiv : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  let e : (Fin (s + r) → Bool) ≃ (Fin (r + s) → Bool) :=
    (Equiv.arrowCongr (finCongr (Nat.add_comm s r)) (Equiv.refl Bool)).trans
      (Equiv.arrowCongr (Equiv.refl _) boolNotEquiv)
  have he_apply : ∀ (π : Fin (s + r) → Bool) (k : Fin (r + s)),
      e π k = !(π (finCongr (Nat.add_comm r s) k)) := fun _ _ => rfl
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hshuf : IsShuffle2 r s (e π) ↔ IsShuffle2 s r π := by
    unfold IsShuffle2
    have hcard : ∀ c : Bool,
        (Finset.univ.filter (fun k : Fin (r + s) => e π k = c)).card =
        (Finset.univ.filter (fun k : Fin (s + r) => π k = !c)).card := by
      intro c
      refine Finset.card_bij (fun k _ => finCongr (Nat.add_comm r s) k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        cases hval : π (finCongr (Nat.add_comm r s) k) <;> cases c <;> simp_all
      · intro a _ b _ h; exact (finCongr (Nat.add_comm r s)).injective h
      · intro k hk
        refine ⟨finCongr (Nat.add_comm s r) k, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        have hkk : finCongr (Nat.add_comm r s) (finCongr (Nat.add_comm s r) k) = k := by ext; simp
        rw [hkk, hk]; cases c <;> rfl
    rw [hcard false, hcard true]
    simp only [Bool.not_false, Bool.not_true, and_comm]
  by_cases hπ : IsShuffle2 s r π
  · rw [dif_pos (hshuf.mpr hπ), dif_pos hπ]
    rw [v4ToE4_single, v4ToE4_single, rightMulE4_single, normBarAction_single]
    have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (u : NormBarTuple 4 n₁) (v : NormBarTuple 4 n₂)
        (huv : ∀ m : Fin (n₂ + 1), u.1 ⟨m.1, by omega⟩ = v.1 m),
        Finsupp.single v 1 = barE4Cast hn (Finsupp.single u 1) := by
      intro n₁ n₂ hn u v huv; subst hn
      have : u = v := Subtype.ext (funext huv)
      subst this; rw [barE4Cast_rfl]
    apply hcast (s + r) (r + s) (Nat.add_comm s r)
    intro m
    simp only [permActTuple, mapBarTupleG, shuffle2Tuple]
    rw [← mul_assoc, swap12_conj_v4Mul]
    have hidx : ∀ c : Bool,
        shuffle2Idx (e π) c m = shuffle2Idx π (!c) ⟨m.1, by omega⟩ := by
      intro c
      unfold shuffle2Idx
      refine Finset.card_bij (fun k _ => finCongr (Nat.add_comm r s) k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        refine ⟨hk.1, ?_⟩
        cases hval : π (finCongr (Nat.add_comm r s) k) <;> cases c <;> simp_all
      · intro a _ b _ h; exact (finCongr (Nat.add_comm r s)).injective h
      · intro k hk
        refine ⟨finCongr (Nat.add_comm s r) k, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have hkk : finCongr (Nat.add_comm r s) (finCongr (Nat.add_comm s r) k) = k := by ext; simp
        rw [hkk, hk.2]; cases c <;> rfl
    have hidxF := hidx false
    have hidxT := hidx true
    simp only [Bool.not_false, Bool.not_true] at hidxF hidxT
    congr 1
    exact Prod.ext
      (by apply congrArg y.1; exact Fin.ext hidxT.symm)
      (by apply congrArg x.1; exact Fin.ext hidxF.symm)
  · rw [dif_neg (fun h => hπ (hshuf.mp h)), dif_neg hπ]
    simp only [map_zero]

/-! ### Part 4: Boundary of `ezV4Tuple` and `barCompV4_sym_coinv` -/

/-- Cast a `NormBarTupleG G` along a degree equality. -/
def barTupleGCast {G : Type} {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : NormBarTupleG G d₁) :
    NormBarTupleG G d₂ :=
  ⟨fun i => t.1 ⟨i.1, by omega⟩, fun i heq => by
    dsimp only at heq
    have h1 : (⟨i.castSucc.1, by omega⟩ : Fin (d₁ + 1)) = (⟨i.1, by omega⟩ : Fin d₁).castSucc := rfl
    have h2 : (⟨i.succ.1, by omega⟩ : Fin (d₁ + 1)) = (⟨i.1, by omega⟩ : Fin d₁).succ := rfl
    rw [h1, h2] at heq
    exact t.2 ⟨i.1, by omega⟩ heq⟩

private lemma shuffle2Idx_step2 {N : ℕ} (π : Fin N → Bool) (c : Bool)
    (k : ℕ) (hk0 : 0 < k) (hkl : k < N)
    (hsame : π ⟨k - 1, by omega⟩ = π ⟨k, by omega⟩) :
    shuffle2Idx π c ⟨k + 1, by omega⟩ =
      shuffle2Idx π c ⟨k - 1, by omega⟩ + (if π ⟨k, by omega⟩ = c then 2 else 0) := by
  unfold shuffle2Idx
  by_cases hc : π ⟨k, by omega⟩ = c
  · rw [if_pos hc]
    have hc' : π ⟨k - 1, by omega⟩ = c := hsame.trans hc
    have hset : Finset.univ.filter (fun j : Fin N => j.1 < k + 1 ∧ π j = c) =
        insert (⟨k, hkl⟩ : Fin N) (insert (⟨k - 1, by omega⟩ : Fin N)
          (Finset.univ.filter (fun j : Fin N => j.1 < k - 1 ∧ π j = c))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · intro ⟨hlt, hjc⟩
        by_cases h1 : j.1 = k
        · exact Or.inl h1
        · by_cases h2 : j.1 = k - 1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨by omega, hjc⟩)
      · rintro (h1 | h2 | ⟨hlt, hjc⟩)
        · have hj : j = ⟨k, hkl⟩ := Fin.ext h1; rw [hj]; exact ⟨by omega, hc⟩
        · have hj : j = ⟨k - 1, by omega⟩ := Fin.ext h2; rw [hj]; exact ⟨by omega, hc'⟩
        · exact ⟨by omega, hjc⟩
    have hnot2 : (⟨k - 1, by omega⟩ : Fin N) ∉
        Finset.univ.filter (fun j : Fin N => j.1 < k - 1 ∧ π j = c) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, false_and, not_false_eq_true]
    have hnot1 : (⟨k, hkl⟩ : Fin N) ∉ insert (⟨k - 1, by omega⟩ : Fin N)
        (Finset.univ.filter (fun j : Fin N => j.1 < k - 1 ∧ π j = c)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [hset, Finset.card_insert_of_not_mem hnot1, Finset.card_insert_of_not_mem hnot2]
  · rw [if_neg hc, add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hjc⟩
      refine ⟨?_, hjc⟩
      have h1 : j.1 ≠ k := fun heq => hc (by have hj : j = ⟨k, hkl⟩ := Fin.ext heq; rw [← hj]; exact hjc)
      have h2 : j.1 ≠ k - 1 := fun heq => hc (hsame.symm.trans (by have hj : j = ⟨k - 1, by omega⟩ := Fin.ext heq; rw [← hj]; exact hjc))
      omega
    · intro ⟨hlt, hjc⟩; exact ⟨by omega, hjc⟩

/-- Deleting face `i` from a 2-way shuffle tuple `shuffle2Tuple r s x y π hπ` is degenerate
when `0 < i < r + s` and `π(i - 1) = π(i)`. -/
private lemma shuffle2_face_degen_same (r s n : ℕ) (hn : r + s = n + 1) (b₁ b₂ : Bool)
    (π : Fin (r + s) → Bool) (hπ : IsShuffle2 r s π)
    (i : Fin (n + 2)) (h0 : 0 < i.1) (hlast : i.1 < r + s)
    (hsame : π ⟨i.1 - 1, by omega⟩ = π ⟨i.1, by omega⟩) :
    ¬ IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ i.succAbove) := by
  intro hnd
  have hne := hnd ⟨i.1 - 1, by omega⟩
  apply hne
  have h1 : i.succAbove (⟨i.1 - 1, by omega⟩ : Fin n).castSucc = ⟨i.1 - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
    rfl
  have h2 : i.succAbove (⟨i.1 - 1, by omega⟩ : Fin n).succ = ⟨i.1 + 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
    simp; omega
  rw [Function.comp_apply, Function.comp_apply, h1, h2]
  simp only [barTupleGCast, shuffle2Tuple]
  have hev2 : ∀ k : ℕ, Even (k + 2) ↔ Even k := fun k =>
    ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
  refine Prod.ext ?_ ?_
  · simp only [e2Tuple_apply]
    dsimp only
    rw [shuffle2Idx_step2 π false i.1 h0 hlast hsame]
    by_cases hc : π ⟨i.1, by omega⟩ = false
    · rw [if_pos hc]; simp only [hev2]
    · rw [if_neg hc, add_zero]
  · simp only [e2Tuple_apply]
    dsimp only
    rw [shuffle2Idx_step2 π true i.1 h0 hlast hsame]
    by_cases hc : π ⟨i.1, by omega⟩ = true
    · rw [if_pos hc]; simp only [hev2]
    · rw [if_neg hc, add_zero]

/-- Boundary of `ezV4Tuple r s (e2Tuple r b₁) (e2Tuple s b₂)` is a `V₄`-coinvariant boundary! -/
theorem ezV4Tuple_diff_coinv (r s : ℕ) (hr : 0 < r + s) (b₁ b₂ : Bool) :
    ∃ (S : Finset (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)))
      (w : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →
        NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (r + s - 1)),
      normBarDiffG _ (r + s - 1)
        ((show r + s = (r + s - 1) + 1 by omega) ▸ ezV4Tuple r s (e2Tuple r b₁) (e2Tuple s b₂)) =
        ∑ g ∈ S, (normBarActionG _ (r + s - 1) g (w g) + w g) := by
  -- We prove the explicit boundary formula for `ezV4Tuple`:
  -- interior faces cancel in pairs (swapping `π(i-1)` and `π(i)`),
  -- leaving only `i = 0` and `i = r + s`, which group into `(1 + T₁) • ezV4Tuple (r-1) s`
  -- and `(1 + T₂) • ezV4Tuple r (s-1)`.
  have hcast_diff : ∀ (n : ℕ) (hn : r + s = n + 1),
      ∃ (S : Finset (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)))
        (w : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →
          NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n),
        normBarDiffG _ n (hn ▸ ezV4Tuple r s (e2Tuple r b₁) (e2Tuple s b₂)) =
          ∑ g ∈ S, (normBarActionG _ n g (w g) + w g) := by
    intro n hn
    -- Expand `normBarDiffG` on `ezV4Tuple`
    have hexpand :
        normBarDiffG _ n (hn ▸ ezV4Tuple r s (e2Tuple r b₁) (e2Tuple s b₂)) =
        ∑ π : Fin (r + s) → Bool,
          ∑ i : Fin (n + 2),
            if hπ : IsShuffle2 r s π then
              if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ i.succAbove) then
                Finsupp.single ⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ i.succAbove, hnd⟩ 1
              else 0
            else 0 := by
      unfold ezV4Tuple
      have hsub : ∀ (m : ℕ) (hm : m = n + 1)
          (f : (Fin (r + s) → Bool) → NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) m),
          normBarDiffG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n (hm ▸ ∑ π, f π) =
            ∑ π, normBarDiffG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n (hm ▸ f π) := by
        intro m hm f; subst hm; exact map_sum _ _ _
      rw [hsub (r + s) hn]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hπ : IsShuffle2 r s π
      · simp only [dif_pos hπ]
        have hsub1 : ∀ (m : ℕ) (hm : m = n + 1)
            (t : NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) m),
            normBarDiffG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n (hm ▸ Finsupp.single t (1 : ZMod 2)) =
              ∑ i : Fin (n + 2),
                if hnd : IsNonDegenG ((barTupleGCast hm t).1 ∘ i.succAbove) then
                  Finsupp.single ⟨(barTupleGCast hm t).1 ∘ i.succAbove, hnd⟩ 1
                else 0 := by
          intro m hm t; subst hm
          simp only [normBarDiffG, Finsupp.linearCombination_single, one_smul, barTupleGCast]
        exact hsub1 (r + s) hn _
      · simp only [dif_neg hπ, Finset.sum_const_zero]
        have hsub0 : ∀ (m : ℕ) (hm : m = n + 1),
            normBarDiffG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n
              (hm ▸ (0 : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) m)) = 0 := by
          intro m hm; subst hm; exact map_zero _
        exact hsub0 (r + s) hn
    rw [hexpand, Finset.sum_comm]
    -- Split `i : Fin (n + 2)` into `i = 0`, `i = Fin.last (n + 1)`, and interior `0 < i < n + 1`.
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    -- Interior sum vanishes mod 2 by involution swapping adjacent positions `i.1` and `i.1 + 1`!
    have hinterior : ∀ j : Fin n,
        (∑ π : Fin (r + s) → Bool,
          if hπ : IsShuffle2 r s π then
            if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove) then
              Finsupp.single (⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove, hnd⟩ :
                NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n) (1 : ZMod 2)
            else 0
          else 0) = 0 := by
      intro j
      let p1 : Fin (r + s) := ⟨j.1, by omega⟩
      let p2 : Fin (r + s) := ⟨j.1 + 1, by omega⟩
      let τ : Equiv.Perm (Fin (r + s)) := Equiv.swap p1 p2
      let inv : (Fin (r + s) → Bool) ≃ (Fin (r + s) → Bool) :=
        Equiv.arrowCongr τ (Equiv.refl Bool)
      have hinv_invol : ∀ π, inv (inv π) = π := fun π => by
        funext k; simp [inv, τ, Equiv.swap_apply_self]
      set f : (Fin (r + s) → Bool) → NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n :=
        fun π =>
          if hπ : IsShuffle2 r s π then
            if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove) then
              Finsupp.single ⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove, hnd⟩ (1 : ZMod 2)
            else 0
          else 0
      have hf_eq : ∀ π, f (inv π) = f π := by
        intro π
        have hshuf : IsShuffle2 r s (inv π) ↔ IsShuffle2 r s π := by
          unfold IsShuffle2
          have hc : ∀ c, (Finset.univ.filter (fun k => inv π k = c)).card =
              (Finset.univ.filter (fun k => π k = c)).card := fun c => by
            refine Finset.card_bij (fun k _ => τ k) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              simpa [inv, τ] using hk
            · intro a _ b _ h; exact τ.injective h
            · intro k hk
              refine ⟨τ k, ?_, Equiv.swap_apply_self _ _ _⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              simpa [inv, τ, Equiv.swap_apply_self] using hk
          rw [hc false, hc true]
        dsimp only [f]
        by_cases hπ : IsShuffle2 r s π
        · rw [dif_pos (hshuf.mpr hπ), dif_pos hπ]
          have hface : (barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (inv π) (hshuf.mpr hπ))).1 ∘ j.castSucc.succ.succAbove =
              (barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove := by
            have hface_raw : ∀ m : Fin (r + s + 1), m.1 ≠ j.1 + 1 →
                (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (inv π) (hshuf.mpr hπ)).1 m =
                (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ).1 m := by
              intro m hm
              have hidx : ∀ c : Bool, shuffle2Idx (inv π) c m = shuffle2Idx π c m := by
                intro c; unfold shuffle2Idx
                refine Finset.card_bij (fun k _ => τ k) ?_ ?_ ?_
                · intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                  refine ⟨?_, by simpa [inv, τ] using hk.2⟩
                  by_cases hk1 : k = p1
                  · subst hk1; simp only [τ, Equiv.swap_apply_left]; dsimp only [p1, p2] at hk ⊢; omega
                  · by_cases hk2 : k = p2
                    · subst hk2; simp only [τ, Equiv.swap_apply_right]; dsimp only [p1, p2] at hk ⊢; omega
                    · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]; exact hk.1
                · intro a _ b _ h; exact τ.injective h
                · intro k hk
                  refine ⟨τ k, ?_, Equiv.swap_apply_self _ _ _⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                  refine ⟨?_, by simpa [inv, τ, Equiv.swap_apply_self] using hk.2⟩
                  by_cases hk1 : k = p1
                  · subst hk1; simp only [τ, Equiv.swap_apply_left]; dsimp only [p1, p2] at hk ⊢; omega
                  · by_cases hk2 : k = p2
                    · subst hk2; simp only [τ, Equiv.swap_apply_right]; dsimp only [p1, p2] at hk ⊢; omega
                    · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]; exact hk.1
              simp only [shuffle2Tuple]
              exact Prod.ext
                (by apply congrArg (e2Tuple r b₁).1; exact Fin.ext (hidx false))
                (by apply congrArg (e2Tuple s b₂).1; exact Fin.ext (hidx true))
            funext k
            simp only [Function.comp, barTupleGCast]
            apply hface_raw
            have hne := Fin.succAbove_ne j.castSucc.succ k
            intro heq
            apply hne; apply Fin.ext; simpa using heq
          by_cases hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove)
          · have hnd' : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (inv π) (hshuf.mpr hπ))).1 ∘ j.castSucc.succ.succAbove) := by
              rw [hface]; exact hnd
            rw [dif_pos hnd', dif_pos hnd]
            congr 1; exact Subtype.ext hface
          · have hnd' : ¬ IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (inv π) (hshuf.mpr hπ))).1 ∘ j.castSucc.succ.succAbove) := by
              rw [hface]; exact hnd
            rw [dif_neg hnd', dif_neg hnd]
        · rw [dif_neg (fun h => hπ (hshuf.mp h)), dif_neg hπ]
      have hf_fix : ∀ π, inv π = π → f π = 0 := by
        intro π hfix
        have hsame : π p1 = π p2 := by
          have := congrFun hfix p1
          simpa [inv, τ, p1, p2] using this.symm
        dsimp only [f]
        by_cases hπ : IsShuffle2 r s π
        · rw [dif_pos hπ]
          have hnot : ¬ IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove) :=
            shuffle2_face_degen_same r s n hn b₁ b₂ π hπ j.castSucc.succ
              (by simp) (by simp; omega) (by simpa [p1, p2] using hsame)
          rw [dif_neg hnot]
        · rw [dif_neg hπ]
      -- Now `∑ π, f π = 0` over `ZMod 2` by pairing `π` with `inv π`!
      have hpair : (∑ π : Fin (r + s) → Bool, f π) =
          ∑ π ∈ Finset.univ.filter (fun π => π p1 = false ∧ π p2 = true), (f π + f (inv π)) := by
        have hsplit : Finset.univ =
            Finset.univ.filter (fun π : Fin (r + s) → Bool => π p1 = false ∧ π p2 = true) ∪
            Finset.univ.filter (fun π : Fin (r + s) → Bool => π p1 = true ∧ π p2 = false) ∪
            Finset.univ.filter (fun π : Fin (r + s) → Bool => π p1 = π p2) := by
          ext π; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          cases π p1 <;> cases π p2 <;> simp
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union, Finset.sum_union]
        · have hzero : (∑ π ∈ Finset.univ.filter (fun π : Fin (r + s) → Bool => π p1 = π p2), f π) = 0 := by
            apply Finset.sum_eq_zero; intro π hπ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
            apply hf_fix
            funext k
            by_cases hk1 : k = p1
            · subst hk1; simp [inv, τ, hπ]
            · by_cases hk2 : k = p2
              · subst hk2; simp [inv, τ, hπ]
              · simp [inv, τ, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          rw [hzero, add_zero, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_bij (fun π _ => inv π) ?_ ?_ ?_ ?_
          · intro π hπ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
            simp [inv, τ, hπ.1, hπ.2]
          · intro a _ b _ h; exact inv.injective h
          · intro π hπ
            refine ⟨inv π, ?_, hinv_invol π⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
            simp [inv, τ, hπ.1, hπ.2]
          · intro π _; rw [hinv_invol]
        · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1.1] at h2; cases h2.1
        · rw [Finset.disjoint_left]; intro π h1 h2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at h2 <;> cases h2
      rw [hpair]
      apply Finset.sum_eq_zero
      intro π _
      rw [hf_eq π]
      ext t; simp [CharTwo.add_self_eq_zero]
    simp_rw [hinterior, Finset.sum_const_zero, zero_add]
    -- Now only `i = 0` and `i = Fin.last (n + 1)` remain!
    -- For `i = 0`: split by `π 0 = false` (advances factor 1, leaving `(r-1, s)` with `!b₁`)
    -- vs `π 0 = true` (advances factor 2, leaving `(r, s-1)` with `!b₂`).
    -- For `i = Fin.last (n + 1)`: split by `π (last) = false` (drops final step of factor 1, leaving `(r-1, s)` with `b₁`)
    -- vs `π (last) = true` (drops final step of factor 2, leaving `(r, s-1)` with `b₂`).
    -- Together:
    --   `i = 0` (false) + `i = last` (false) = `(T₁ • + 1) (ezV4Tuple (r-1) s)`
    --   `i = 0` (true)  + `i = last` (true)  = `(T₂ • + 1) (ezV4Tuple r (s-1))`!
    let term0 : Bool → NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n := fun c =>
      ∑ π ∈ Finset.univ.filter (fun π : Fin (r + s) → Bool => π ⟨0, hr⟩ = c),
        if hπ : IsShuffle2 r s π then
          if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (0 : Fin (n + 2)).succAbove) then
            Finsupp.single ⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (0 : Fin (n + 2)).succAbove, hnd⟩ 1
          else 0
        else 0
    let termL : Bool → NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) n := fun c =>
      ∑ π ∈ Finset.univ.filter (fun π : Fin (r + s) → Bool => π ⟨r + s - 1, by omega⟩ = c),
        if hπ : IsShuffle2 r s π then
          if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (Fin.last (n + 1)).succAbove) then
            Finsupp.single ⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (Fin.last (n + 1)).succAbove, hnd⟩ 1
          else 0
        else 0
    have hsplit0 :
        (∑ π : Fin (r + s) → Bool,
          if hπ : IsShuffle2 r s π then
            if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (0 : Fin (n + 2)).succAbove) then
              Finsupp.single ⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (0 : Fin (n + 2)).succAbove, hnd⟩ 1
            else 0
          else 0) = term0 false + term0 true := by
      dsimp only [term0]
      rw [← Finset.sum_union]
      · congr 1; ext π; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        cases π ⟨0, hr⟩ <;> simp
      · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1] at h2; cases h2
    have hsplitL :
        (∑ π : Fin (r + s) → Bool,
          if hπ : IsShuffle2 r s π then
            if hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (Fin.last (n + 1)).succAbove) then
              Finsupp.single ⟨(barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ)).1 ∘ (Fin.last (n + 1)).succAbove, hnd⟩ 1
            else 0
          else 0) = termL false + termL true := by
      dsimp only [termL]
      rw [← Finset.sum_union]
      · congr 1; ext π; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        cases π ⟨r + s - 1, by omega⟩ <;> simp
      · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1] at h2; cases h2
    -- Relate `term0 false` to `T₁ • termL false`, and `term0 true` to `T₂ • termL true`!
    -- Even better: directly via the cyclic-shift bijection `π ↦ fun k => if k.1 = 0 then c else π (k - 1)`!
    -- Wait: `term0 c` shifts `π` left by 1 (dropping index 0), giving `π' : Fin n → Bool`;
    -- `termL c` drops index `r + s - 1`, giving the SAME `π' : Fin n → Bool`!
    -- On `π'`, `term0 false` has `e2Tuple (r-1) (!b₁)` = `T₁ • e2Tuple (r-1) b₁`,
    -- while `termL false` has `e2Tuple (r-1) b₁`!
    -- So `term0 false = normBarActionG _ n (perm2Swap, 1) (termL false)` and
    -- `term0 true = normBarActionG _ n (1, perm2Swap) (termL true)`!
    have hrel : ∀ (c : Bool),
        term0 c = normBarActionG _ n (if c then (1, perm2Swap) else (perm2Swap, 1)) (termL c) := by
      intro c
      dsimp only [term0, termL]
      rw [map_sum]
      -- Bijection: `shiftL π k := if k.1 = r + s - 1 then π 0 else π (k + 1)`
      let rot : Equiv.Perm (Fin (r + s)) :=
        { toFun := fun k => if h : k.1 = 0 then ⟨r + s - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩
          invFun := fun k => if h : k.1 = r + s - 1 then ⟨0, hr⟩ else ⟨k.1 + 1, by omega⟩
          left_inv := fun k => by
            by_cases h0 : k.1 = 0
            · simp [h0]; ext; exact h0.symm
            · have hne : k.1 - 1 ≠ r + s - 1 := by omega
              simp [h0, hne]; ext; dsimp only; omega
          right_inv := fun k => by
            by_cases hl : k.1 = r + s - 1
            · simp [hl]; exact Fin.ext hl.symm
            · have hne : k.1 + 1 ≠ 0 := by omega
              simp [hl, hne] }
      refine Finset.sum_bij (fun π _ => π ∘ rot.symm) ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp only [Function.comp, rot, Equiv.coe_fn_symm_mk, ↓reduceDIte]
        exact hπ
      · intro a _ b _ h
        funext k
        have := congrFun h (rot k)
        simpa [Function.comp] using this
      · intro π hπ
        refine ⟨π ∘ rot, ?_, by funext k; simp [Function.comp]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp only [Function.comp, rot, Equiv.coe_fn_mk, ↓reduceDIte]
        exact hπ
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        have hshuf : IsShuffle2 r s (π ∘ rot.symm) ↔ IsShuffle2 r s π := by
          unfold IsShuffle2
          have hc : ∀ b, (Finset.univ.filter (fun k => (π ∘ rot.symm) k = b)).card =
              (Finset.univ.filter (fun k => π k = b)).card := fun b => by
            refine Finset.card_bij (fun k _ => rot.symm k) ?_ ?_ ?_
            · intro k hk; simpa using hk
            · intro a _ b' _ h; exact rot.symm.injective h
            · intro k hk; exact ⟨rot k, by simpa using hk, by simp⟩
          rw [hc false, hc true]
        by_cases hs : IsShuffle2 r s π
        · rw [dif_pos hs, dif_pos (hshuf.mpr hs)]
          have hface :
              (barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hs)).1 ∘ (0 : Fin (n + 2)).succAbove =
              fun k => (if c then (1, perm2Swap) else (perm2Swap, 1)) *
                ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (π ∘ rot.symm) (hshuf.mpr hs))).1 ∘
                  (Fin.last (n + 1)).succAbove) k := by
            funext k
            have hstep_idx : ∀ b : Bool,
                shuffle2Idx π b ⟨k.1 + 1, by omega⟩ =
                  shuffle2Idx (π ∘ rot.symm) b ⟨k.1, by omega⟩ + (if b = c then 1 else 0) := by
              intro b
              have h0_eq : π ⟨0, hr⟩ = c := hπ
              unfold shuffle2Idx
              have hsplit_k :
                  Finset.univ.filter (fun j : Fin (r + s) => j.1 < k.1 + 1 ∧ π j = b) =
                  (if b = c then {⟨0, hr⟩} else ∅) ∪
                  Finset.univ.filter (fun j : Fin (r + s) => 0 < j.1 ∧ j.1 < k.1 + 1 ∧ π j = b) := by
                ext j
                by_cases hbc : b = c
                · simp only [hbc, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro ⟨hlt, hjb⟩
                    by_cases hj0 : j.1 = 0
                    · left; exact Fin.ext hj0
                    · right; exact ⟨by omega, hlt, hjb⟩
                  · rintro (rfl | ⟨_, hlt, hjb⟩)
                    · exact ⟨by dsimp only; omega, h0_eq⟩
                    · exact ⟨hlt, hjb⟩
                · simp only [hbc, ↓reduceIte, Finset.empty_union,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro ⟨hlt, hjb⟩
                    have hj0 : j.1 ≠ 0 := fun hz => by
                      have : j = ⟨0, hr⟩ := Fin.ext hz
                      subst this; exact hbc (hjb.symm.trans h0_eq)
                    exact ⟨by omega, hlt, hjb⟩
                  · intro ⟨_, hlt, hjb⟩; exact ⟨hlt, hjb⟩
              rw [hsplit_k, Finset.card_union_of_disjoint]
              · have hbij :
                    (Finset.univ.filter (fun j : Fin (r + s) => 0 < j.1 ∧ j.1 < k.1 + 1 ∧ π j = b)).card =
                    (Finset.univ.filter (fun j : Fin (r + s) => j.1 < k.1 ∧ (π ∘ rot.symm) j = b)).card := by
                  refine Finset.card_bij (fun j _ => ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_
                  · intro j hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                    refine ⟨by omega, ?_⟩
                    have hne : j.1 - 1 ≠ r + s - 1 := by omega
                    have hrot : rot.symm ⟨j.1 - 1, by omega⟩ = j := by
                      simp [rot, hne]; ext; dsimp only; omega
                    simp only [Function.comp, hrot]; exact hj.2.2
                  · intro a ha b' hb' h
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
                    have hv := congrArg Fin.val h
                    dsimp only at hv; exact Fin.ext (by omega)
                  · intro j hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    have hne : j.1 ≠ r + s - 1 := by omega
                    have hrot : rot.symm j = ⟨j.1 + 1, by omega⟩ := by
                      simp [rot, hne]
                    refine ⟨⟨j.1 + 1, by omega⟩, ?_, by ext; simp⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨by omega, by omega, by simpa [Function.comp, hrot] using hj.2⟩
                rw [hbij]
                by_cases hbc : b = c <;> simp [hbc, add_comm]
              · by_cases hbc : b = c
                · simp [hbc]
                · simp [hbc]
            simp only [Function.comp, barTupleGCast, Fin.succAbove_zero, Fin.succAbove_last,
              Fin.val_succ, Fin.coe_castSucc, shuffle2Tuple]
            have hF := hstep_idx false
            have hT := hstep_idx true
            cases c
            · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero] at hF hT ⊢
              ext1
              · simp only [Prod.fst_mul, e2Tuple_apply, hF, Nat.even_add_one]
                cases b₁ <;> by_cases he : Even (shuffle2Idx (π ∘ rot.symm) false ⟨k.1, by omega⟩) <;>
                  simp [he, perm2OfBool]
              · simp only [Prod.snd_mul, one_mul, e2Tuple_apply, hT]
            · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero] at hF hT ⊢
              ext1
              · simp only [Prod.fst_mul, one_mul, e2Tuple_apply, hF]
              · simp only [Prod.snd_mul, e2Tuple_apply, hT, Nat.even_add_one]
                cases b₂ <;> by_cases he : Even (shuffle2Idx (π ∘ rot.symm) true ⟨k.1, by omega⟩) <;>
                  simp [he, perm2OfBool]
          have hnd_iff :
              IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hs)).1 ∘ (0 : Fin (n + 2)).succAbove) ↔
              IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (π ∘ rot.symm) (hshuf.mpr hs))).1 ∘ (Fin.last (n + 1)).succAbove) := by
            rw [hface]
            constructor
            · intro h i heq; exact h i (congrArg _ heq)
            · intro h i heq; exact h i (mul_left_cancel heq)
          by_cases hnd : IsNonDegenG ((barTupleGCast hn (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) (π ∘ rot.symm) (hshuf.mpr hs))).1 ∘ (Fin.last (n + 1)).succAbove)
          · rw [dif_pos (hnd_iff.mpr hnd), dif_pos hnd]
            simp only [normBarActionG, Finsupp.linearCombination_single, one_smul]
            congr 1; exact Subtype.ext hface
          · rw [dif_neg (fun h => hnd (hnd_iff.mp h)), dif_neg hnd, map_zero]
        · rw [dif_neg hs, dif_neg (fun h => hs (hshuf.mp h)), map_zero]
    rw [Fin.succ_last, hsplit0, hsplitL, hrel false, hrel true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨{(perm2Swap, 1), (1, perm2Swap)},
      fun g => if g = (perm2Swap, 1) then termL false else termL true, ?_⟩
    have hne : ((perm2Swap, 1) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) ≠ (1, perm2Swap) := by
      decide
    rw [Finset.sum_pair hne]
    simp only [↓reduceIte, hne.symm]
    abel
  exact hcast_diff (r + s - 1) (by omega)

/-- **BMM §3.1 (Application 1 of `joinHomotopy`)**:
`barCompV4 q p (~x_q) (~x_p) + barCompV4 p q (~x_p) (~x_q)` is a `Σ₄`-coinvariant boundary. -/
theorem barCompV4_sym_coinv (p q : ℕ) :
    IsCoinvariantBoundary
      (barCompV4 q p (tildeX q) (tildeX p) +
        barE4Cast (Nat.add_comm p q) (barCompV4 p q (tildeX p) (tildeX q))) := by
  have he2 : ∀ d, tildeX d = e2Tuple d false := fun d => by
    apply Subtype.ext; funext i; simp [e2Tuple, permActTuple, perm2OfBool]
  -- Step 1: By `joinHomotopy_coinvariantBoundary` with `G = Σ₄`, `φ₀ = id`, `φ₁ = rightMulE4 swap12`,
  -- `rightMulE4 swap12 (barCompV4 q p) + barCompV4 q p` is a coinvariant boundary.
  have h1 : IsCoinvariantBoundary
      (rightMulE4 swap12 (q + p) (barCompV4 q p (tildeX q) (tildeX p)) +
        barCompV4 q p (tildeX q) (tildeX p)) := by
    apply joinHomotopy_coinvariantBoundary (MonoidHom.id _)
      (fun d => LinearMap.id) (fun d => rightMulE4 swap12 d)
      (fun _ _ _ => rfl) (fun d τ x => rightMulE4_equivariant swap12 d τ x)
      (fun _ _ => rfl) (fun d x => rightMulE4_diff swap12 d x)
      (fun t => by
        change normBarAug4 (Finsupp.single t (1 : ZMod 2)) = 1
        simp only [normBarAug4, Finsupp.linearCombination_single, smul_eq_mul, mul_one])
      (fun t => rightMulE4_aug swap12 t)
      (q + p) (barCompV4 q p (tildeX q) (tildeX p))
    intro d' hd
    have hr : 0 < q + p := by omega
    rw [he2 q, he2 p]
    obtain ⟨S, w, hw⟩ := ezV4Tuple_diff_coinv q p hr false false
    refine ⟨S.image v4MulHom, fun σ =>
      if h : ∃ g ∈ S, v4MulHom g = σ then
        v4ToE4 d' ((show q + p - 1 = d' by omega) ▸ w h.choose)
      else 0, ?_⟩
    -- Push `hw` forward along `v4ToE4`
    have hdiff_eq :
        normBarDiffG (Equiv.Perm (Fin 4)) d' (hd ▸ barCompV4 q p (e2Tuple q false) (e2Tuple p false)) =
        v4ToE4 d' ((show q + p - 1 = d' by omega) ▸
          normBarDiffG _ (q + p - 1) ((show q + p = (q + p - 1) + 1 by omega) ▸
            ezV4Tuple q p (e2Tuple q false) (e2Tuple p false))) := by
      have haux : ∀ (m : ℕ) (hm : m = d' + 1) (x : NormBarG _ m),
          normBarDiffG (Equiv.Perm (Fin 4)) d' (hm ▸ v4ToE4 m x) =
          v4ToE4 d' ((show m - 1 = d' by omega) ▸
            normBarDiffG _ (m - 1) ((show m = (m - 1) + 1 by omega) ▸ x)) := by
        intro m hm x; subst hm
        exact v4ToE4_diff d' x
      exact haux (q + p) hd _
    rw [hdiff_eq, hw]
    have hpush : ∀ (k : ℕ) (hk : k = d')
        (f : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → NormBarG _ k),
        v4ToE4 d' (hk ▸ ∑ g ∈ S, (normBarActionG _ k g (f g) + f g)) =
        ∑ g ∈ S, (normBarAction 4 d' (v4MulHom g) (v4ToE4 d' (hk ▸ f g)) + v4ToE4 d' (hk ▸ f g)) := by
      intro k hk f; subst hk
      rw [map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_add, v4ToE4_equivariant]
    rw [hpush (q + p - 1) (by omega) w]
    have hinj : Set.InjOn (⇑v4MulHom) ↑S := fun a _ b _ h => v4Mul_injective h
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun g hg => ?_
    dsimp only
    have hex : ∃ g' ∈ S, v4MulHom g' = v4MulHom g := ⟨g, hg, rfl⟩
    rw [dif_pos hex]
    have hch : hex.choose = g := v4Mul_injective hex.choose_spec.2
    rw [hch]
    rfl
  -- Step 2: `swap12 • rightMulE4 swap12 (barCompV4 q p) + rightMulE4 swap12 (barCompV4 q p)`
  -- is a coinvariant boundary, and `swap12 • rightMulE4 swap12 (barCompV4 q p) = barCompV4 p q`.
  have h2 : IsCoinvariantBoundary
      (barE4Cast (Nat.add_comm p q) (barCompV4 p q (tildeX p) (tildeX q)) +
        rightMulE4 swap12 (q + p) (barCompV4 q p (tildeX q) (tildeX p))) := by
    rw [← swap12_rightMul_barCompV4 q p (tildeX q) (tildeX p)]
    exact IsCoinvariantBoundary.of_action_diff swap12 _
  -- Step 3: Add `h1` and `h2` (canceling `rightMulE4 swap12 (barCompV4 q p)` mod 2)!
  have hsum := IsCoinvariantBoundary.add h1 h2
  have hcancel :
      (rightMulE4 swap12 (q + p) (barCompV4 q p (tildeX q) (tildeX p)) +
        barCompV4 q p (tildeX q) (tildeX p)) +
      (barE4Cast (Nat.add_comm p q) (barCompV4 p q (tildeX p) (tildeX q)) +
        rightMulE4 swap12 (q + p) (barCompV4 q p (tildeX q) (tildeX p))) =
      barCompV4 q p (tildeX q) (tildeX p) +
        barE4Cast (Nat.add_comm p q) (barCompV4 p q (tildeX p) (tildeX q)) := by
    rw [add_comm (rightMulE4 swap12 (q + p) _), add_assoc,
      ← add_assoc (rightMulE4 swap12 (q + p) _), add_comm (rightMulE4 swap12 (q + p) _),
      add_assoc, zmod2_add_self, add_zero]
  rw [hcancel] at hsum
  exact hsum

end HopfInvariantOne.Impl.SteenrodSquares.Adem
