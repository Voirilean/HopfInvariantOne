import HopfInvariantOne.Impl.SteenrodSquares.Adem.Aux

/-!
# Normalized Bar Complex, Equivariant Join Homotopy, and Shuffle Maps (`M4D`)

Implements the simplicial bar-complex machinery from BMM (2021) §§1.1–1.4, §3.1, §3.4:
1. `IsCoinvariantBoundary` algebra (equivalence relation, linearity, `∂`, `(1+σ)`).
2. Generic `NormBarG G d` (definitionally `NormBarE 4 d` for `G = Equiv.Perm (Fin 4)`).
3. Join `barJoin` on `NormBarE 4`, equivariance, boundary formula, and the
   canonical equivariant chain homotopy `joinHomotopy` (BMM Lemma 1.1 & Theorem 1.3).
4. `V₄ ⊂ D₈ ⊂ Σ₄` embedding `v4Mul`, 2-way shuffle `ezV4`, Alexander–Whitney `awV4`,
   `awV4 ∘ ezV4 = id`, and 3-way shuffle `ez3` (wrapping `barComp22`) with equivariance
   and chain-map properties.
5. Inner automorphism homotopy `J_{(1 2)}` showing `barCompV4 q p + barCompV4 p q`
   is a coinvariant boundary (BMM §1.3.3 & §3.5.1).
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

/-! ### Part 1: Basic properties of `barE4Cast`, `normBarAction`, `normBarDiff`, `IsCoinvariantBoundary` -/

lemma barE4Cast_rfl {d : ℕ} (x : NormBarE 4 d) : barE4Cast rfl x = x := rfl

lemma barE4Cast_trans {d₁ d₂ d₃ : ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (x : NormBarE 4 d₁) :
    barE4Cast h₂ (barE4Cast h₁ x) = barE4Cast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma barE4Cast_single {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : NormBarTuple 4 d₁) (a : ZMod 2) :
    barE4Cast h (Finsupp.single t a) = Finsupp.single (h ▸ t) a := by
  subst h; rfl

lemma barE4Cast_action {d₁ d₂ : ℕ} (h : d₁ = d₂) (σ : Equiv.Perm (Fin 4)) (x : NormBarE 4 d₁) :
    barE4Cast h (normBarAction 4 d₁ σ x) = normBarAction 4 d₂ σ (barE4Cast h x) := by
  subst h; rfl

lemma barE4Cast_diff {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : NormBarE 4 (d₁ + 1)) :
    barE4Cast h (normBarDiff 4 d₁ x) =
      normBarDiff 4 d₂ (barE4Cast (congrArg (· + 1) h) x) := by
  subst h; rfl

lemma barE4Cast_single_val {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : NormBarTuple 4 d₁) (a : ZMod 2) :
    barE4Cast h (Finsupp.single t a) =
      Finsupp.single ⟨fun m => t.1 ⟨m.1, by omega⟩, fun m hm => t.2 ⟨m.1, by omega⟩ hm⟩ a := by
  subst h; rfl

lemma normBarAction_single {r d : ℕ} (σ : Equiv.Perm (Fin r)) (t : NormBarTuple r d) (a : ZMod 2) :
    normBarAction r d σ (Finsupp.single t a) = Finsupp.single (permActTuple σ t) a := by
  unfold normBarAction
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma normBarAction_one {r d : ℕ} (x : NormBarE r d) :
    normBarAction r d 1 x = x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t a =>
    rw [normBarAction_single]
    have ht : permActTuple (1 : Equiv.Perm (Fin r)) t = t := by
      apply Subtype.ext; funext i; exact one_mul _
    rw [ht]

lemma normBarAction_mul {r d : ℕ} (σ τ : Equiv.Perm (Fin r)) (x : NormBarE r d) :
    normBarAction r d (σ * τ) x = normBarAction r d σ (normBarAction r d τ x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t a =>
    rw [normBarAction_single, normBarAction_single, normBarAction_single]
    have ht : permActTuple (σ * τ) t = permActTuple σ (permActTuple τ t) := by
      apply Subtype.ext; funext i; exact mul_assoc _ _ _
    rw [ht]

lemma normBarDiff_single {r d : ℕ} (t : NormBarTuple r (d + 1)) :
    normBarDiff r d (Finsupp.single t (1 : ZMod 2)) =
      ∑ i : Fin (d + 2),
        if h : IsNonDegen (t.1 ∘ i.succAbove) then
          Finsupp.single ⟨t.1 ∘ i.succAbove, h⟩ (1 : ZMod 2)
        else 0 := by
  unfold normBarDiff
  rw [Finsupp.linearCombination_single, one_smul]

lemma normBarDiff_action {r d : ℕ} (σ : Equiv.Perm (Fin r)) (x : NormBarE r (d + 1)) :
    normBarDiff r d (normBarAction r (d + 1) σ x) =
      normBarAction r d σ (normBarDiff r d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul]
    congr 1
    rw [normBarAction_single, normBarDiff_single, normBarDiff_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : IsNonDegen ((permActTuple σ t).1 ∘ i.succAbove) ↔ IsNonDegen (t.1 ∘ i.succAbove) := by
      constructor
      · intro h j hj; exact h j (congrArg (σ * ·) hj)
      · intro h j hj; exact h j (mul_left_cancel hj)
    by_cases h : IsNonDegen (t.1 ∘ i.succAbove)
    · rw [dif_pos (hiff.mpr h), dif_pos h, normBarAction_single]
      congr 1
    · rw [dif_neg (fun h' => h (hiff.mp h')), dif_neg h, map_zero]

lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h11, zero_smul]
  simpa [add_smul] using h

lemma IsCoinvariantBoundary.zero {d : ℕ} : IsCoinvariantBoundary (0 : NormBarE 4 d) :=
  ⟨0, 0, by simp⟩

lemma IsCoinvariantBoundary.of_diff {d : ℕ} (z : NormBarE 4 (d + 1)) :
    IsCoinvariantBoundary (normBarDiff 4 d z) :=
  ⟨z, 0, by simp⟩

lemma IsCoinvariantBoundary.of_action_diff {d : ℕ} (σ : Equiv.Perm (Fin 4)) (c : NormBarE 4 d) :
    IsCoinvariantBoundary (normBarAction 4 d σ c + c) := by
  refine ⟨0, fun τ => if τ = σ then c else 0, ?_⟩
  rw [map_zero, zero_add]
  have hsum : (∑ τ : Equiv.Perm (Fin 4),
      (normBarAction 4 d τ (if τ = σ then c else 0) + (if τ = σ then c else 0))) =
      normBarAction 4 d σ c + c := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ σ) h
  exact hsum.symm

lemma IsCoinvariantBoundary.add {d : ℕ} {c₁ c₂ : NormBarE 4 d}
    (h₁ : IsCoinvariantBoundary c₁) (h₂ : IsCoinvariantBoundary c₂) :
    IsCoinvariantBoundary (c₁ + c₂) := by
  rcases h₁ with ⟨z₁, w₁, rfl⟩
  rcases h₂ with ⟨z₂, w₂, rfl⟩
  refine ⟨z₁ + z₂, fun σ => w₁ σ + w₂ σ, ?_⟩
  simp only [map_add, Finset.sum_add_distrib]
  abel

lemma IsCoinvariantBoundary.smul {d : ℕ} (a : ZMod 2) {c : NormBarE 4 d}
    (h : IsCoinvariantBoundary c) : IsCoinvariantBoundary (a • c) := by
  rcases h with ⟨z, w, rfl⟩
  refine ⟨a • z, fun σ => a • w σ, ?_⟩
  simp only [map_smul, smul_add, Finset.smul_sum]

lemma IsCoinvariantBoundary.sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NormBarE 4 d)
    (hf : ∀ i ∈ s, IsCoinvariantBoundary (f i)) :
    IsCoinvariantBoundary (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCoinvariantBoundary.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsCoinvariantBoundary.cast {d₁ d₂ : ℕ} (h : d₁ = d₂) {c : NormBarE 4 d₁}
    (hc : IsCoinvariantBoundary c) : IsCoinvariantBoundary (barE4Cast h c) := by
  subst h; exact hc

lemma IsCoinvariantBoundary.of_add_left {d : ℕ} {c₁ c₂ : NormBarE 4 d}
    (h12 : IsCoinvariantBoundary (c₁ + c₂)) (h1 : IsCoinvariantBoundary c₁) :
    IsCoinvariantBoundary c₂ := by
  have h := h1.add h12
  have heq : c₁ + (c₁ + c₂) = c₂ := by
    rw [← add_assoc, zmod2_add_self, zero_add]
  rwa [heq] at h

lemma IsCoinvariantBoundary.trans_add {d : ℕ} {a b c : NormBarE 4 d}
    (hab : IsCoinvariantBoundary (a + b)) (hbc : IsCoinvariantBoundary (b + c)) :
    IsCoinvariantBoundary (a + c) := by
  have h := hab.add hbc
  have heq : (a + b) + (b + c) = a + c := by
    rw [add_assoc a b (b + c), ← add_assoc b b c, zmod2_add_self, zero_add]
  rwa [heq] at h

/-! ### Part 2: Generic `NormBarG G d` and Join Homotopy on `NormBarE 4` -/

/-- An ordered `(d + 1)`-tuple of elements in a group `G`. -/
abbrev BarTupleG (G : Type) (d : ℕ) : Type := Fin (d + 1) → G

/-- Non-degeneracy: no two adjacent entries are equal. -/
def IsNonDegenG {G : Type} {d : ℕ} (t : BarTupleG G d) : Prop :=
  ∀ i : Fin d, t i.castSucc ≠ t i.succ

instance {G : Type} [DecidableEq G] {d : ℕ} (t : BarTupleG G d) : Decidable (IsNonDegenG t) :=
  inferInstanceAs (Decidable (∀ i : Fin d, t i.castSucc ≠ t i.succ))

/-- Non-degenerate `(d + 1)`-tuples in `G`. -/
abbrev NormBarTupleG (G : Type) (d : ℕ) : Type := { t : BarTupleG G d // IsNonDegenG t }

/-- Normalized mod 2 bar chains `N_d(EG; ℤ₂)`. -/
abbrev NormBarG (G : Type) (d : ℕ) : Type := NormBarTupleG G d →₀ ZMod 2

/-- Left `G`-action on non-degenerate bar tuples. -/
def permActTupleG {G : Type} [Group G] {d : ℕ} (g : G) (t : NormBarTupleG G d) :
    NormBarTupleG G d :=
  ⟨fun i => g * t.1 i, fun i h => t.2 i (mul_left_cancel h)⟩

/-- Left `G`-action on `NormBarG G d`. -/
noncomputable def normBarActionG (G : Type) [Group G] (d : ℕ) (g : G) :
    NormBarG G d →ₗ[ZMod 2] NormBarG G d :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTupleG G d =>
    Finsupp.single (permActTupleG g t) (1 : ZMod 2)

/-- Mod 2 boundary operator on `NormBarG G`. -/
noncomputable def normBarDiffG (G : Type) [DecidableEq G] (d : ℕ) :
    NormBarG G (d + 1) →ₗ[ZMod 2] NormBarG G d :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTupleG G (d + 1) =>
    ∑ i : Fin (d + 2),
      if h : IsNonDegenG (t.1 ∘ i.succAbove) then
        Finsupp.single ⟨t.1 ∘ i.succAbove, h⟩ (1 : ZMod 2)
      else 0

/-- Augmentation `ε : N_0(EΣ₄) → ℤ₂`. -/
noncomputable def normBarAug4 : NormBarE 4 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun _ : NormBarTuple 4 0 => (1 : ZMod 2))

lemma normBarAug4_single (t : NormBarTuple 4 0) :
    normBarAug4 (Finsupp.single t (1 : ZMod 2)) = 1 := by
  unfold normBarAug4; simp

/-- Front `j`-face of a `d`-simplex in `EG`. -/
def frontFaceG {G : Type} {d : ℕ} (t : NormBarTupleG G d) (j : Fin (d + 1)) :
    NormBarTupleG G j.1 :=
  ⟨fun i => t.1 ⟨i.1, by omega⟩, fun i h => by
    have hne := t.2 ⟨i.1, by omega⟩
    exact hne h⟩

/-- Back `(d - j)`-face of a `d`-simplex in `EG`. -/
def backFaceG {G : Type} {d : ℕ} (t : NormBarTupleG G d) (j : Fin (d + 1)) :
    NormBarTupleG G (d - j.1) :=
  ⟨fun i => t.1 ⟨j.1 + i.1, by omega⟩, fun i h => by
    have hne := t.2 ⟨j.1 + i.1, by omega⟩
    have h1 : (⟨j.1 + i.1, by omega⟩ : Fin d).castSucc = ⟨j.1 + i.castSucc.1, by omega⟩ := rfl
    have h2 : (⟨j.1 + i.1, by omega⟩ : Fin d).succ = ⟨j.1 + i.succ.1, by omega⟩ := by
      ext; simp [Nat.add_assoc]
    rw [h1, h2] at hne
    exact hne h⟩

/-- Concatenation of two bar tuples of degrees `j` and `k`. -/
def concatTuple {r j k : ℕ} (t : BarTuple r j) (s : BarTuple r k) : BarTuple r (j + k + 1) :=
  fun m =>
    if h : m.1 ≤ j then t ⟨m.1, Nat.lt_succ_of_le h⟩
    else s ⟨m.1 - (j + 1), by omega⟩

lemma concatTuple_isNonDegen {r j k : ℕ} (t : NormBarTuple r j) (s : NormBarTuple r k)
    (hseam : t.1 (Fin.last j) ≠ s.1 0) :
    IsNonDegen (concatTuple t.1 s.1) := by
  intro m hm
  unfold concatTuple at hm
  by_cases h1 : m.castSucc.1 ≤ j
  · by_cases h2 : m.succ.1 ≤ j
    · simp only [h1, h2, ↓reduceDIte] at hm
      have hlt : m.1 < j := by simp only [Fin.val_succ] at h2; omega
      exact t.2 ⟨m.1, hlt⟩ hm
    · simp only [h1, h2, ↓reduceDIte] at hm
      have hmj : m.1 = j := by simp only [Fin.coe_castSucc, Fin.val_succ] at h1 h2; omega
      have hlast : (⟨m.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (j + 1)) = Fin.last j := by
        ext; exact hmj
      have hzero : (⟨m.succ.1 - (j + 1), by omega⟩ : Fin (k + 1)) = 0 := by
        ext; simp [hmj]
      rw [hlast, hzero] at hm
      exact hseam hm
  · have h2 : ¬ m.succ.1 ≤ j := by simp only [Fin.coe_castSucc, Fin.val_succ] at h1 ⊢; omega
    simp only [h1, h2, ↓reduceDIte] at hm
    have hlt : m.1 - (j + 1) < k := by simp only [Fin.coe_castSucc] at h1; omega
    have idx1 : (⟨m.castSucc.1 - (j + 1), by omega⟩ : Fin (k + 1)) =
        (⟨m.1 - (j + 1), hlt⟩ : Fin k).castSucc := rfl
    have idx2 : (⟨m.succ.1 - (j + 1), by omega⟩ : Fin (k + 1)) =
        (⟨m.1 - (j + 1), hlt⟩ : Fin k).succ := by
      ext; simp only [Fin.val_succ]; simp only [Fin.coe_castSucc] at h1; omega
    rw [idx1, idx2] at hm
    exact s.2 ⟨m.1 - (j + 1), hlt⟩ hm

/-- Bilinear join operation `∗ : N_j(EΣ₄) ⊗ N_k(EΣ₄) → N_{j+k+1}(EΣ₄)` (BMM §1.1.6 & §1.3.2). -/
noncomputable def barJoin (j k : ℕ) :
    NormBarE 4 j →ₗ[ZMod 2] NormBarE 4 k →ₗ[ZMod 2] NormBarE 4 (j + k + 1) :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTuple 4 j =>
    Finsupp.linearCombination (ZMod 2) fun s : NormBarTuple 4 k =>
      if h : t.1 (Fin.last j) ≠ s.1 0 then
        Finsupp.single ⟨concatTuple t.1 s.1, concatTuple_isNonDegen t s h⟩ (1 : ZMod 2)
      else 0

lemma barJoin_single (j k : ℕ) (t : NormBarTuple 4 j) (s : NormBarTuple 4 k) :
    barJoin j k (Finsupp.single t 1) (Finsupp.single s 1) =
      if h : t.1 (Fin.last j) ≠ s.1 0 then
        Finsupp.single ⟨concatTuple t.1 s.1, concatTuple_isNonDegen t s h⟩ (1 : ZMod 2)
      else 0 := by
  unfold barJoin
  simp only [Finsupp.linearCombination_single, one_smul]

lemma barJoin_action (j k : ℕ) (σ : Equiv.Perm (Fin 4)) (x : NormBarE 4 j) (y : NormBarE 4 k) :
    barJoin j k (normBarAction 4 j σ x) (normBarAction 4 k σ y) =
      normBarAction 4 (j + k + 1) σ (barJoin j k x y) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t a =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd c d hc hd => simp [hc, hd]
    | hsingle s b =>
      rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          show Finsupp.single s b = b • Finsupp.single s 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, LinearMap.smul_apply]
      congr 2
      rw [normBarAction_single, normBarAction_single, barJoin_single, barJoin_single]
      have hiff : (permActTuple σ t).1 (Fin.last j) ≠ (permActTuple σ s).1 0 ↔
          t.1 (Fin.last j) ≠ s.1 0 := by
        constructor
        · intro h heq; exact h (congrArg (σ * ·) heq)
        · intro h heq; exact h (mul_left_cancel heq)
      by_cases h : t.1 (Fin.last j) ≠ s.1 0
      · rw [dif_pos (hiff.mpr h), dif_pos h, normBarAction_single]
        congr 1; apply Subtype.ext; funext m
        unfold concatTuple permActTuple; dsimp only; split_ifs <;> rfl
      · rw [dif_neg (fun h' => h (hiff.mp h')), dif_neg h, map_zero]

/-- Helper: boundary of `barJoin` on basis elements in degree `(0, 0)`. -/
private lemma barJoin_diff_00 (t s : NormBarTuple 4 0) :
    normBarDiff 4 0 (barJoin 0 0 (Finsupp.single t 1) (Finsupp.single s 1)) =
      Finsupp.single s 1 + Finsupp.single t 1 := by
  rw [barJoin_single]
  by_cases h : t.1 (Fin.last 0) ≠ s.1 0
  · rw [dif_pos h, normBarDiff_single, Fin.sum_univ_two]
    have h0 : IsNonDegen (concatTuple t.1 s.1 ∘ (0 : Fin 2).succAbove) := fun i => Fin.elim0 i
    have h1 : IsNonDegen (concatTuple t.1 s.1 ∘ (1 : Fin 2).succAbove) := fun i => Fin.elim0 i
    rw [dif_pos h0, dif_pos h1]
    have hs : (⟨concatTuple t.1 s.1 ∘ (0 : Fin 2).succAbove, h0⟩ : NormBarTuple 4 0) = s := by
      apply Subtype.ext; funext i; fin_cases i; rfl
    have ht : (⟨concatTuple t.1 s.1 ∘ (1 : Fin 2).succAbove, h1⟩ : NormBarTuple 4 0) = t := by
      apply Subtype.ext; funext i; fin_cases i; rfl
    rw [hs, ht]
  · rw [dif_neg h, map_zero]
    push_neg at h
    have hts : t = s := by
      apply Subtype.ext; funext i; fin_cases i; exact h
    rw [hts, zmod2_add_self]

private lemma fin_succAbove_succ {n : ℕ} (i : Fin (n + 1)) (m : Fin n) :
    i.succ.succAbove m.succ = (i.succAbove m).succ := by
  by_cases h : m.castSucc < i
  · have h' : m.succ.castSucc < i.succ := by
      simpa [Fin.lt_iff_val_lt_val] using Nat.succ_lt_succ (Fin.lt_iff_val_lt_val.mp h)
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
    ext; simp
  · have h' : i.succ ≤ m.succ.castSucc := by
      simpa [Fin.le_iff_val_le_val] using Nat.succ_le_succ (Fin.le_iff_val_le_val.mp (not_lt.mp h))
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]

/-- Helper: boundary of `barJoin` on basis elements in degree `(0, k + 1)`. -/
private lemma barJoin_diff_0s (k : ℕ) (t : NormBarTuple 4 0) (s : NormBarTuple 4 (k + 1)) :
    normBarDiff 4 (0 + (k + 1)) (barJoin 0 (k + 1) (Finsupp.single t 1) (Finsupp.single s 1)) =
      barE4Cast (by omega : k + 1 = 0 + (k + 1)) (Finsupp.single s 1) +
        barE4Cast (by omega : 0 + k + 1 = 0 + (k + 1))
          (barJoin 0 k (Finsupp.single t 1) (normBarDiff 4 k (Finsupp.single s 1))) := by
  have h0eq : (0 : ℕ) + (k + 1) = k + 1 := Nat.zero_add (k + 1)
  have h0k : (0 : ℕ) + k + 1 = k + 1 := by omega
  apply (barE4Cast h0eq).injective
  rw [map_add, barE4Cast_trans, barE4Cast_rfl, barE4Cast_trans,
      barE4Cast_diff h0eq]
  rw [barJoin_single, normBarDiff_single, map_sum, map_sum]
  by_cases h : t.1 (Fin.last 0) ≠ s.1 0
  · rw [dif_pos h, barE4Cast_single_val, normBarDiff_single, Fin.sum_univ_succ]
    have h0 : IsNonDegen ((fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ (0 : Fin (k + 3)).succAbove) := by
      have heq : (fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ (0 : Fin (k + 3)).succAbove = s.1 := by
        funext i; simp [Function.comp, concatTuple]
      rw [heq]; exact s.2
    rw [dif_pos h0]
    have hs0 : (⟨(fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ (0 : Fin (k + 3)).succAbove, h0⟩ :
        NormBarTuple 4 (k + 1)) = s := by
      apply Subtype.ext; funext i; simp [Function.comp, concatTuple]
    rw [hs0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : IsNonDegen (s.1 ∘ i.succAbove)
    · rw [dif_pos hi, barJoin_single]
      by_cases hseam : t.1 (Fin.last 0) ≠ (s.1 ∘ i.succAbove) 0
      · have hcomp : (fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ i.succ.succAbove =
            fun m => concatTuple t.1 (s.1 ∘ i.succAbove) ⟨m.1, by omega⟩ := by
          funext m
          simp only [Function.comp, concatTuple]
          cases m using Fin.cases with
          | zero => simp [Fin.succAbove]
          | succ m' =>
            simp only [fin_succAbove_succ, Fin.val_succ, Nat.add_sub_cancel]
            have h1 : ¬ (i.succAbove m').1 + 1 ≤ 0 := by omega
            have h2 : ¬ m'.1 + 1 ≤ 0 := by omega
            simp [h1, h2]
        have hnd : IsNonDegen ((fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ i.succ.succAbove) := by
          rw [hcomp]; intro m hm
          exact concatTuple_isNonDegen t ⟨s.1 ∘ i.succAbove, hi⟩ hseam ⟨m.1, by omega⟩ hm
        rw [dif_pos hnd, dif_pos hseam, barE4Cast_single_val]
        congr 1; apply Subtype.ext; exact hcomp
      · have hnd : ¬ IsNonDegen ((fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ i.succ.succAbove) := by
          intro hnd; push_neg at hseam
          have h01 := hnd 0
          simp only [Function.comp, concatTuple] at h01
          have ha : i.succ.succAbove (Fin.castSucc 0) = 0 := by simp [Fin.succAbove]
          have hb : i.succ.succAbove (Fin.succ 0) = (i.succAbove 0).succ :=
            fin_succAbove_succ i 0
          rw [ha, hb] at h01
          simp only [Fin.val_zero, le_refl, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero,
            one_ne_zero, and_false, Nat.add_sub_cancel] at h01
          exact h01 hseam
        rw [dif_neg hnd, dif_neg hseam, map_zero]
    · rw [dif_neg hi, map_zero, map_zero]
      have hnd : ¬ IsNonDegen ((fun m => concatTuple t.1 s.1 ⟨m.1, by omega⟩) ∘ i.succ.succAbove) := by
        intro hnd; apply hi; intro m hm
        have h' := hnd m.succ
        simp only [Function.comp, concatTuple] at h'
        have h1 : i.succ.succAbove m.succ.castSucc = (i.succAbove m.castSucc).succ := by
          have hcs : m.succ.castSucc = m.castSucc.succ := by ext; simp
          rw [hcs]; exact fin_succAbove_succ i m.castSucc
        have h2 : i.succ.succAbove m.succ.succ = (i.succAbove m.succ).succ :=
          fin_succAbove_succ i m.succ
        rw [h1, h2] at h'
        simp only [Fin.val_succ, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at h'
        exact h' hm
      rw [dif_neg hnd]
  · rw [dif_neg h, map_zero, map_zero]
    push_neg at h
    rw [Fin.sum_univ_succ]
    have hrest : ∀ i : Fin (k + 1),
        barE4Cast h0k (barJoin 0 k (Finsupp.single t 1)
          (if h1 : IsNonDegen (s.1 ∘ i.succ.succAbove) then
            Finsupp.single ⟨s.1 ∘ i.succ.succAbove, h1⟩ 1 else 0)) = 0 := by
      intro i
      by_cases hi : IsNonDegen (s.1 ∘ i.succ.succAbove)
      · rw [dif_pos hi, barJoin_single, dif_neg, map_zero]
        push_neg
        have h0 : i.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
        simpa [Function.comp, h0] using h
      · rw [dif_neg hi, map_zero, map_zero]
    rw [Finset.sum_eq_zero (fun i _ => hrest i), add_zero]
    have h0nd : IsNonDegen (s.1 ∘ (0 : Fin (k + 2)).succAbove) := fun m hm => s.2 m.succ hm
    rw [dif_pos h0nd, barJoin_single]
    have hseam : t.1 (Fin.last 0) ≠ (s.1 ∘ (0 : Fin (k + 2)).succAbove) 0 := by
      rw [h]; exact s.2 0
    rw [dif_pos hseam, barE4Cast_single_val]
    have heq : (⟨fun m => concatTuple t.1 (s.1 ∘ (0 : Fin (k + 2)).succAbove) ⟨m.1, by omega⟩,
        fun m hm => concatTuple_isNonDegen t ⟨s.1 ∘ (0 : Fin (k + 2)).succAbove, h0nd⟩ hseam ⟨m.1, by omega⟩ hm⟩ :
        NormBarTuple 4 (k + 1)) = s := by
      apply Subtype.ext; funext m
      cases m using Fin.cases with
      | zero => simpa [concatTuple] using h
      | succ m' => simp [concatTuple, Fin.succAbove]
    rw [heq, zmod2_add_self]

/-- Helper: boundary of `barJoin` on basis elements in degree `(j + 1, 0)`. -/
private lemma barJoin_diff_s0 (j : ℕ) (t : NormBarTuple 4 (j + 1)) (s : NormBarTuple 4 0) :
    normBarDiff 4 (j + 1) (barJoin (j + 1) 0 (Finsupp.single t 1) (Finsupp.single s 1)) =
      barJoin j 0 (normBarDiff 4 j (Finsupp.single t 1)) (Finsupp.single s 1) +
        Finsupp.single t 1 := by
  rw [barJoin_single, normBarDiff_single, map_sum, LinearMap.sum_apply]
  by_cases h : t.1 (Fin.last (j + 1)) ≠ s.1 0
  · rw [dif_pos h, normBarDiff_single, Fin.sum_univ_castSucc]
    have hlast : IsNonDegen (concatTuple t.1 s.1 ∘ (Fin.last (j + 2)).succAbove) := by
      have heq : concatTuple t.1 s.1 ∘ (Fin.last (j + 2)).succAbove = t.1 := by
        funext m
        simp only [Function.comp, Fin.succAbove_last, concatTuple, Fin.coe_castSucc]
        rw [dif_pos (Nat.le_of_lt_succ m.isLt)]
      rw [heq]; exact t.2
    rw [dif_pos hlast]
    have hteq : (⟨concatTuple t.1 s.1 ∘ (Fin.last (j + 2)).succAbove, hlast⟩ :
        NormBarTuple 4 (j + 1)) = t := by
      apply Subtype.ext; funext m
      simp only [Function.comp, Fin.succAbove_last, concatTuple, Fin.coe_castSucc]
      rw [dif_pos (Nat.le_of_lt_succ m.isLt)]
    rw [hteq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : IsNonDegen (t.1 ∘ i.succAbove)
    · rw [dif_pos hi, barJoin_single]
      have hcomp : concatTuple t.1 s.1 ∘ i.castSucc.succAbove =
          concatTuple (t.1 ∘ i.succAbove) s.1 := by
        funext m
        simp only [Function.comp, concatTuple]
        by_cases hm : m.1 ≤ j
        · have h1 : (i.castSucc.succAbove m).1 ≤ j + 1 := by
            have := Fin.succAbove_castSucc_of_lt (p := i) (i := ⟨m.1, by omega⟩)
            by_cases hmi : m.castSucc < i.castSucc
            · rw [Fin.succAbove_of_castSucc_lt _ _ hmi]; simp; omega
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hmi)]; simp; omega
          simp only [hm, h1, ↓reduceDIte]
          apply congrArg t.1; apply Fin.ext; dsimp only
          by_cases hmi : m.1 < i.1
          · have hlt1 : m.castSucc < i.castSucc := hmi
            have hlt2 : (⟨m.1, by omega⟩ : Fin (j + 1)).castSucc < i := hmi
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
            rfl
          · have hge1 : i.castSucc ≤ m.castSucc := not_lt.mp hmi
            have hge2 : i ≤ (⟨m.1, by omega⟩ : Fin (j + 1)).castSucc := not_lt.mp hmi
            rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2]
            rfl
        · have hm_eq : m = Fin.last (j + 1) := by ext; simp; omega
          subst hm_eq
          have hge : i.castSucc ≤ (Fin.last (j + 1)).castSucc := by
            simp [Fin.le_iff_val_le_val]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          have h1 : ¬ (Fin.last (j + 1)).succ.1 ≤ j + 1 := by simp
          simp [hm, h1]
      by_cases hseam : (t.1 ∘ i.succAbove) (Fin.last j) ≠ s.1 0
      · have hnd : IsNonDegen (concatTuple t.1 s.1 ∘ i.castSucc.succAbove) := by
          rw [hcomp]; exact concatTuple_isNonDegen ⟨t.1 ∘ i.succAbove, hi⟩ s hseam
        rw [dif_pos hnd, dif_pos hseam]
        congr 1; apply Subtype.ext; exact hcomp
      · have hnd : ¬ IsNonDegen (concatTuple t.1 s.1 ∘ i.castSucc.succAbove) := by
          rw [hcomp]; intro hnd; push_neg at hseam
          have h' := hnd (Fin.last j)
          simp only [concatTuple, Fin.coe_castSucc, Fin.val_last, le_refl, ↓reduceDIte,
            Fin.val_succ] at h'
          have hno : ¬ j + 1 ≤ j := by omega
          simp only [hno, ↓reduceDIte, Nat.sub_self] at h'
          exact h' hseam
        rw [dif_neg hnd, dif_neg hseam]
    · rw [dif_neg hi, map_zero, LinearMap.zero_apply]
      have hnd : ¬ IsNonDegen (concatTuple t.1 s.1 ∘ i.castSucc.succAbove) := by
        intro hnd; apply hi; intro m hm
        have h' := hnd m.castSucc
        simp only [Function.comp, concatTuple] at h'
        have h1 : (i.castSucc.succAbove m.castSucc.castSucc).1 ≤ j + 1 := by
          by_cases hmi : m.castSucc.castSucc.castSucc < i.castSucc
          · rw [Fin.succAbove_of_castSucc_lt _ _ hmi]; simp; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hmi)]; simp
        have h2 : (i.castSucc.succAbove m.castSucc.succ).1 ≤ j + 1 := by
          by_cases hmi : m.castSucc.succ.castSucc < i.castSucc
          · rw [Fin.succAbove_of_castSucc_lt _ _ hmi]; simp
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hmi)]; simp; omega
        simp only [h1, h2, ↓reduceDIte] at h'
        have heq1 : (⟨(i.castSucc.succAbove m.castSucc.castSucc).1, Nat.lt_succ_of_le h1⟩ : Fin (j + 2)) =
            i.succAbove m.castSucc := by
          apply Fin.ext; dsimp only
          by_cases hmi : m.1 < i.1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc.castSucc.castSucc < i.castSucc from hmi),
                Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc.castSucc < i from hmi)]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ m.castSucc.castSucc.castSucc from not_lt.mp hmi),
                Fin.succAbove_of_le_castSucc _ _ (show i ≤ m.castSucc.castSucc from not_lt.mp hmi)]; rfl
        have heq2 : (⟨(i.castSucc.succAbove m.castSucc.succ).1, Nat.lt_succ_of_le h2⟩ : Fin (j + 2)) =
            i.succAbove m.succ := by
          apply Fin.ext; dsimp only
          by_cases hmi : m.1 + 1 < i.1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc.succ.castSucc < i.castSucc from hmi),
                Fin.succAbove_of_castSucc_lt _ _ (show m.succ.castSucc < i from hmi)]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ m.castSucc.succ.castSucc from not_lt.mp hmi),
                Fin.succAbove_of_le_castSucc _ _ (show i ≤ m.succ.castSucc from not_lt.mp hmi)]; rfl
        rw [heq1, heq2] at h'
        exact h' hm
      rw [dif_neg hnd]
  · rw [dif_neg h, map_zero]
    push_neg at h
    rw [Fin.sum_univ_castSucc]
    have hrest : ∀ i : Fin (j + 1),
        barJoin j 0
          (if h1 : IsNonDegen (t.1 ∘ i.castSucc.succAbove) then
            Finsupp.single ⟨t.1 ∘ i.castSucc.succAbove, h1⟩ 1 else 0)
          (Finsupp.single s 1) = 0 := by
      intro i
      by_cases hi : IsNonDegen (t.1 ∘ i.castSucc.succAbove)
      · rw [dif_pos hi, barJoin_single, dif_neg]
        push_neg
        have hlast : i.castSucc.succAbove (Fin.last j) = Fin.last (j + 1) := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp
          · simp [Fin.le_iff_val_le_val]; omega
        simpa [Function.comp, hlast] using h
      · rw [dif_neg hi, map_zero, LinearMap.zero_apply]
    rw [Finset.sum_eq_zero (fun i _ => hrest i), zero_add]
    have hlast_nd : IsNonDegen (t.1 ∘ (Fin.last (j + 1)).succAbove) := by
      intro m hm
      simp only [Function.comp, Fin.succAbove_last] at hm
      exact t.2 m.castSucc hm
    rw [dif_pos hlast_nd, barJoin_single]
    have hseam : (t.1 ∘ (Fin.last (j + 1)).succAbove) (Fin.last j) ≠ s.1 0 := by
      rw [← h]
      simp only [Function.comp, Fin.succAbove_last]
      exact t.2 (Fin.last j)
    rw [dif_pos hseam]
    have heq : (⟨concatTuple (t.1 ∘ (Fin.last (j + 1)).succAbove) s.1,
        concatTuple_isNonDegen ⟨t.1 ∘ (Fin.last (j + 1)).succAbove, hlast_nd⟩ s hseam⟩ :
        NormBarTuple 4 (j + 1)) = t := by
      apply Subtype.ext; funext m
      by_cases hm : m.1 ≤ j
      · simp [concatTuple, hm, Fin.succAbove_last]
      · have hm_eq : m = Fin.last (j + 1) := by ext; simp; omega
        subst hm_eq
        simp [concatTuple, hm, ← h]
    rw [heq, zmod2_add_self]

/-- Helper: boundary of `barJoin` on basis elements in degree `(j + 1, k + 1)`. -/
private lemma barJoin_diff_ss (j k : ℕ) (t : NormBarTuple 4 (j + 1)) (s : NormBarTuple 4 (k + 1)) :
    normBarDiff 4 ((j + 1) + (k + 1))
      (barJoin (j + 1) (k + 1) (Finsupp.single t 1) (Finsupp.single s 1)) =
      barE4Cast (by omega : j + (k + 1) + 1 = (j + 1) + (k + 1))
        (barJoin j (k + 1) (normBarDiff 4 j (Finsupp.single t 1)) (Finsupp.single s 1)) +
      barE4Cast (by omega : (j + 1) + k + 1 = (j + 1) + (k + 1))
        (barJoin (j + 1) k (Finsupp.single t 1) (normBarDiff 4 k (Finsupp.single s 1))) := by
  have hcast_l : ∀ (u : NormBarTuple 4 (j + (k + 1) + 1)),
      barE4Cast (by omega : j + (k + 1) + 1 = (j + 1) + (k + 1)) (Finsupp.single u 1) =
        Finsupp.single ⟨fun m => u.1 ⟨m.1, by omega⟩, fun m hm => u.2 ⟨m.1, by omega⟩ hm⟩ 1 :=
    fun u => barE4Cast_single_val _ u 1
  have hcast_r : ∀ (u : NormBarTuple 4 ((j + 1) + k + 1)),
      barE4Cast (by omega : (j + 1) + k + 1 = (j + 1) + (k + 1)) (Finsupp.single u 1) =
        Finsupp.single ⟨fun m => u.1 ⟨m.1, by omega⟩, fun m hm => u.2 ⟨m.1, by omega⟩ hm⟩ 1 :=
    fun u => barE4Cast_single_val _ u 1
  rw [barJoin_single, normBarDiff_single, normBarDiff_single]
  simp only [map_sum, LinearMap.sum_apply]
  by_cases h : t.1 (Fin.last (j + 1)) ≠ s.1 0
  · rw [dif_pos h, normBarDiff_single]
    -- Split `∑ i : Fin ((j + 1) + (k + 1) + 2)` into `i < j + 2` and `i ≥ j + 2`
    have hsplit : ∀ f : Fin ((j + 1) + (k + 1) + 2) → NormBarE 4 ((j + 1) + (k + 1)),
        (∑ i : Fin ((j + 1) + (k + 1) + 2), f i) =
          (∑ i : Fin (j + 2), f ⟨i.1, by omega⟩) +
          (∑ i : Fin (k + 2), f ⟨j + 2 + i.1, by omega⟩) := by
      intro f
      let e : Fin (j + 2) ⊕ Fin (k + 2) ≃ Fin ((j + 1) + (k + 1) + 2) :=
        finSumFinEquiv.trans (finCongr (by omega))
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      rfl
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hcomp : concatTuple t.1 s.1 ∘ (⟨i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove =
          fun m => concatTuple (t.1 ∘ i.succAbove) s.1 ⟨m.1, by omega⟩ := by
        funext m
        simp only [Function.comp, concatTuple]
        by_cases hm : m.1 ≤ j
        · have h1 : ((⟨i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove m).1 ≤ j + 1 := by
            by_cases hmi : m.1 < i.1
            · rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc < ⟨i.1, by omega⟩ from hmi)]; simp; omega
            · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨i.1, by omega⟩ ≤ m.castSucc from not_lt.mp hmi)]; simp; omega
          simp only [hm, h1, ↓reduceDIte]
          apply congrArg t.1; apply Fin.ext; dsimp only
          by_cases hmi : m.1 < i.1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc < ⟨i.1, by omega⟩ from hmi),
                Fin.succAbove_of_castSucc_lt _ _ (show (⟨m.1, by omega⟩ : Fin (j + 1)).castSucc < i from hmi)]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨i.1, by omega⟩ ≤ m.castSucc from not_lt.mp hmi),
                Fin.succAbove_of_le_castSucc _ _ (show i ≤ (⟨m.1, by omega⟩ : Fin (j + 1)).castSucc from not_lt.mp hmi)]; rfl
        · have hge : (⟨i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)) ≤ m.castSucc := by
            simp only [Fin.le_iff_val_le_val, Fin.coe_castSucc]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          have h1 : ¬ m.succ.1 ≤ j + 1 := by simp; omega
          simp only [hm, h1, ↓reduceDIte]
          apply congrArg s.1; apply Fin.ext; simp
      by_cases hi : IsNonDegen (t.1 ∘ i.succAbove)
      · rw [dif_pos hi, barJoin_single]
        by_cases hseam : (t.1 ∘ i.succAbove) (Fin.last j) ≠ s.1 0
        · have hnd : IsNonDegen (concatTuple t.1 s.1 ∘
              (⟨i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove) := by
            rw [hcomp]
            intro m hm
            exact concatTuple_isNonDegen ⟨t.1 ∘ i.succAbove, hi⟩ s hseam ⟨m.1, by omega⟩ hm
          rw [dif_pos hnd, dif_pos hseam, hcast_l]
          congr 1; apply Subtype.ext; exact hcomp
        · have hnd : ¬ IsNonDegen (concatTuple t.1 s.1 ∘
              (⟨i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove) := by
            rw [hcomp]; intro hnd; push_neg at hseam
            have h' := hnd ⟨j, by omega⟩
            simp only [concatTuple, Fin.coe_castSucc, Fin.val_succ] at h'
            have h1 : j ≤ j := le_refl j
            have h2 : ¬ j + 1 ≤ j := by omega
            simp only [h1, h2, ↓reduceDIte, Nat.sub_self] at h'
            exact h' hseam
          rw [dif_neg hnd, dif_neg hseam, map_zero]
      · rw [dif_neg hi, map_zero, LinearMap.zero_apply, map_zero]
        have hnd : ¬ IsNonDegen (concatTuple t.1 s.1 ∘
            (⟨i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove) := by
          rw [hcomp]; intro hnd; apply hi; intro m hm
          have h' := hnd ⟨m.1, by omega⟩
          simp only [concatTuple, Fin.coe_castSucc, Fin.val_succ] at h'
          have h1 : m.1 ≤ j := by omega
          have h2 : m.1 + 1 ≤ j := by omega
          simp only [h1, h2, ↓reduceDIte] at h'
          exact h' hm
        rw [dif_neg hnd]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hcomp : concatTuple t.1 s.1 ∘ (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove =
          fun m => concatTuple t.1 (s.1 ∘ i.succAbove) ⟨m.1, by omega⟩ := by
        funext m
        simp only [Function.comp, concatTuple]
        by_cases hm : m.1 ≤ j + 1
        · have hlt : m.castSucc < (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)) := by
            simp only [Fin.lt_iff_val_lt_val, Fin.coe_castSucc]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          simp [hm]
        · have h1 : ¬ ((⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove m).1 ≤ j + 1 := by
            by_cases hmi : m.1 < j + 2 + i.1
            · rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc < ⟨j + 2 + i.1, by omega⟩ from hmi)]; simp; omega
            · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨j + 2 + i.1, by omega⟩ ≤ m.castSucc from not_lt.mp hmi)]; simp; omega
          simp only [hm, h1, ↓reduceDIte]
          apply congrArg s.1; apply Fin.ext; dsimp only
          by_cases hmi : m.1 - (j + 2) < i.1
          · have hlt1 : m.castSucc < (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)) := by
              simp only [Fin.lt_iff_val_lt_val, Fin.coe_castSucc]; omega
            have hlt2 : (⟨m.1 - (j + 2), by omega⟩ : Fin (k + 1)).castSucc < i := hmi
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
            rfl
          · have hge1 : (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)) ≤ m.castSucc := by
              simp only [Fin.le_iff_val_le_val, Fin.coe_castSucc]; omega
            have hge2 : i ≤ (⟨m.1 - (j + 2), by omega⟩ : Fin (k + 1)).castSucc := not_lt.mp hmi
            rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2]
            simp only [Fin.val_succ]; omega
      by_cases hi : IsNonDegen (s.1 ∘ i.succAbove)
      · rw [dif_pos hi, barJoin_single]
        by_cases hseam : t.1 (Fin.last (j + 1)) ≠ (s.1 ∘ i.succAbove) 0
        · have hnd : IsNonDegen (concatTuple t.1 s.1 ∘
              (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove) := by
            rw [hcomp]; intro m hm
            exact concatTuple_isNonDegen t ⟨s.1 ∘ i.succAbove, hi⟩ hseam ⟨m.1, by omega⟩ hm
          rw [dif_pos hnd, dif_pos hseam, hcast_r]
          congr 1; apply Subtype.ext; exact hcomp
        · have hnd : ¬ IsNonDegen (concatTuple t.1 s.1 ∘
              (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove) := by
            rw [hcomp]; intro hnd; push_neg at hseam
            have h' := hnd ⟨j + 1, by omega⟩
            simp only [concatTuple, Fin.coe_castSucc, Fin.val_succ] at h'
            have h1 : j + 1 ≤ j + 1 := le_refl _
            have h2 : ¬ j + 1 + 1 ≤ j + 1 := by omega
            simp only [h1, h2, ↓reduceDIte, Nat.sub_self] at h'
            exact h' hseam
          rw [dif_neg hnd, dif_neg hseam, map_zero]
      · rw [dif_neg hi, map_zero, map_zero]
        have hnd : ¬ IsNonDegen (concatTuple t.1 s.1 ∘
            (⟨j + 2 + i.1, by omega⟩ : Fin ((j + 1) + (k + 1) + 2)).succAbove) := by
          rw [hcomp]; intro hnd; apply hi; intro m hm
          have h' := hnd ⟨j + 2 + m.1, by omega⟩
          simp only [concatTuple, Fin.coe_castSucc, Fin.val_succ] at h'
          have h1 : ¬ j + 2 + m.1 ≤ j + 1 := by omega
          have h2 : ¬ j + 2 + m.1 + 1 ≤ j + 1 := by omega
          simp only [h1, h2, ↓reduceDIte] at h'
          have e1 : (⟨j + 2 + m.1 - (j + 2), by omega⟩ : Fin (k + 1)) = m.castSucc := by ext; simp
          have e2 : (⟨j + 2 + m.1 + 1 - (j + 2), by omega⟩ : Fin (k + 1)) = m.succ := by ext; simp; omega
          rw [e1, e2] at h'
          exact h' hm
        rw [dif_neg hnd]
  · rw [dif_neg h, map_zero]
    push_neg at h
    rw [Fin.sum_univ_castSucc (n := j + 1), Fin.sum_univ_succ (n := k + 1)]
    have hrest_l : ∀ i : Fin (j + 1),
        barE4Cast (by omega : j + (k + 1) + 1 = (j + 1) + (k + 1))
          (barJoin j (k + 1)
            (if h1 : IsNonDegen (t.1 ∘ i.castSucc.succAbove) then
              Finsupp.single ⟨t.1 ∘ i.castSucc.succAbove, h1⟩ 1 else 0)
            (Finsupp.single s 1)) = 0 := by
      intro i
      by_cases hi : IsNonDegen (t.1 ∘ i.castSucc.succAbove)
      · rw [dif_pos hi, barJoin_single, dif_neg, map_zero]
        push_neg
        have hlast : i.castSucc.succAbove (Fin.last j) = Fin.last (j + 1) := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp
          · simp [Fin.le_iff_val_le_val]; omega
        simpa [Function.comp, hlast] using h
      · rw [dif_neg hi, map_zero, LinearMap.zero_apply, map_zero]
    have hrest_r : ∀ i : Fin (k + 1),
        barE4Cast (by omega : (j + 1) + k + 1 = (j + 1) + (k + 1))
          (barJoin (j + 1) k (Finsupp.single t 1)
            (if h1 : IsNonDegen (s.1 ∘ i.succ.succAbove) then
              Finsupp.single ⟨s.1 ∘ i.succ.succAbove, h1⟩ 1 else 0)) = 0 := by
      intro i
      by_cases hi : IsNonDegen (s.1 ∘ i.succ.succAbove)
      · rw [dif_pos hi, barJoin_single, dif_neg, map_zero]
        push_neg
        have h0 : i.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
        simpa [Function.comp, h0] using h
      · rw [dif_neg hi, map_zero, map_zero]
    rw [Finset.sum_eq_zero (fun i _ => hrest_l i), zero_add,
        Finset.sum_eq_zero (fun i _ => hrest_r i), add_zero]
    have hlast_nd : IsNonDegen (t.1 ∘ (Fin.last (j + 1)).succAbove) := by
      intro m hm; simp only [Function.comp, Fin.succAbove_last] at hm; exact t.2 m.castSucc hm
    have h0_nd : IsNonDegen (s.1 ∘ (0 : Fin (k + 2)).succAbove) := fun m hm => s.2 m.succ hm
    rw [dif_pos hlast_nd, dif_pos h0_nd, barJoin_single, barJoin_single]
    have hseam_l : (t.1 ∘ (Fin.last (j + 1)).succAbove) (Fin.last j) ≠ s.1 0 := by
      rw [← h]; simp only [Function.comp, Fin.succAbove_last]; exact t.2 (Fin.last j)
    have hseam_r : t.1 (Fin.last (j + 1)) ≠ (s.1 ∘ (0 : Fin (k + 2)).succAbove) 0 := by
      rw [h]; exact s.2 0
    rw [dif_pos hseam_l, dif_pos hseam_r, hcast_l, hcast_r]
    have heq : ∀ (h1 h2),
        (⟨fun m => concatTuple (t.1 ∘ (Fin.last (j + 1)).succAbove) s.1 ⟨m.1, by omega⟩, h1⟩ :
          NormBarTuple 4 ((j + 1) + (k + 1))) =
        ⟨fun m => concatTuple t.1 (s.1 ∘ (0 : Fin (k + 2)).succAbove) ⟨m.1, by omega⟩, h2⟩ := by
      intro h1 h2
      apply Subtype.ext; funext m
      unfold concatTuple
      by_cases hm1 : m.1 ≤ j
      · have hm2 : m.1 ≤ j + 1 := by omega
        simp [hm1, hm2, Fin.succAbove_last]
      · by_cases hm2 : m.1 ≤ j + 1
        · have hmeq : m.1 = j + 1 := by omega
          simp only [hm1, hm2, ↓reduceDIte]
          have e1 : (⟨m.1 - (j + 1), by omega⟩ : Fin (k + 2)) = 0 := by ext; simp [hmeq]
          have e2 : (⟨m.1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) := by ext; simp [hmeq]
          rw [e1, e2, h]
        · simp only [hm1, hm2, ↓reduceDIte, Function.comp, Fin.succAbove_zero]
          apply congrArg s.1; apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [heq, zmod2_add_self]

/-- General bilinear boundary formula for `barJoin` (BMM §1.1.6 & §1.3.2). -/
theorem barJoin_diff_00_lin (x y : NormBarE 4 0) :
    normBarDiff 4 0 (barJoin 0 0 x y) = normBarAug4 x • y + normBarAug4 y • x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_smul]; abel
  | hsingle t a =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd c d hc hd => simp [hc, hd, add_smul]; abel
    | hsingle s b =>
      rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          show Finsupp.single s b = b • Finsupp.single s 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, LinearMap.smul_apply, normBarAug4_single, smul_eq_mul, mul_one,
        barJoin_diff_00, smul_add, smul_smul, mul_comm b a]

theorem barJoin_diff_0s_lin (k : ℕ) (x : NormBarE 4 0) (y : NormBarE 4 (k + 1)) :
    normBarDiff 4 (0 + (k + 1)) (barJoin 0 (k + 1) x y) =
      barE4Cast (by omega : k + 1 = 0 + (k + 1)) (normBarAug4 x • y) +
        barE4Cast (by omega : 0 + k + 1 = 0 + (k + 1)) (barJoin 0 k x (normBarDiff 4 k y)) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_smul]; abel
  | hsingle t a =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd c d hc hd => simp [hc, hd, smul_add]; abel
    | hsingle s b =>
      rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          show Finsupp.single s b = b • Finsupp.single s 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, LinearMap.smul_apply, normBarAug4_single, smul_eq_mul, mul_one,
        barJoin_diff_0s, smul_add, smul_smul, mul_comm b a]

theorem barJoin_diff_s0_lin (j : ℕ) (x : NormBarE 4 (j + 1)) (y : NormBarE 4 0) :
    normBarDiff 4 (j + 1) (barJoin (j + 1) 0 x y) =
      barJoin j 0 (normBarDiff 4 j x) y + normBarAug4 y • x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, smul_add]; abel
  | hsingle t a =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd c d hc hd => simp [hc, hd, add_smul]; abel
    | hsingle s b =>
      rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          show Finsupp.single s b = b • Finsupp.single s 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, LinearMap.smul_apply, normBarAug4_single, smul_eq_mul, mul_one,
        barJoin_diff_s0, smul_add, smul_smul, mul_comm b a]

theorem barJoin_diff_ss_lin (j k : ℕ) (x : NormBarE 4 (j + 1)) (y : NormBarE 4 (k + 1)) :
    normBarDiff 4 ((j + 1) + (k + 1)) (barJoin (j + 1) (k + 1) x y) =
      barE4Cast (by omega : j + (k + 1) + 1 = (j + 1) + (k + 1))
        (barJoin j (k + 1) (normBarDiff 4 j x) y) +
      barE4Cast (by omega : (j + 1) + k + 1 = (j + 1) + (k + 1))
        (barJoin (j + 1) k x (normBarDiff 4 k y)) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]; abel
  | hsingle t a =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd c d hc hd => simp [hc, hd]; abel
    | hsingle s b =>
      rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          show Finsupp.single s b = b • Finsupp.single s 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, LinearMap.smul_apply, barJoin_diff_ss, smul_add]

/-! ### Part 3: Canonical Equivariant Join Homotopy `J(φ₀, φ₁)` (BMM Lemma 1.1 & Theorem 1.3) -/

/-- The canonical join homotopy `J(φ₀, φ₁) : N_d(EG) → N_{d+1}(EΣ₄)`. -/
noncomputable def joinHomotopy {G : Type} (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (d : ℕ) : NormBarG G d →ₗ[ZMod 2] NormBarE 4 (d + 1) :=
  Finsupp.linearCombination (ZMod 2) fun t : NormBarTupleG G d =>
    ∑ j : Fin (d + 1),
      barE4Cast (by omega : j.1 + (d - j.1) + 1 = d + 1)
        (barJoin j.1 (d - j.1)
          (φ₀ j.1 (Finsupp.single (frontFaceG t j) 1))
          (φ₁ (d - j.1) (Finsupp.single (backFaceG t j) 1)))

lemma joinHomotopy_equivariant {G : Type} [Group G] (ι : G →* Equiv.Perm (Fin 4))
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (h0 : ∀ d g x, φ₀ d (normBarActionG G d g x) = normBarAction 4 d (ι g) (φ₀ d x))
    (h1 : ∀ d g x, φ₁ d (normBarActionG G d g x) = normBarAction 4 d (ι g) (φ₁ d x))
    (d : ℕ) (g : G) (x : NormBarG G d) :
    joinHomotopy φ₀ φ₁ d (normBarActionG G d g x) =
      normBarAction 4 (d + 1) (ι g) (joinHomotopy φ₀ φ₁ d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul]
    congr 1
    unfold joinHomotopy normBarActionG
    simp only [Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← barE4Cast_action, ← barJoin_action]
    have hf : frontFaceG (permActTupleG g t) j = permActTupleG g (frontFaceG t j) := rfl
    have hb : backFaceG (permActTupleG g t) j = permActTupleG g (backFaceG t j) := rfl
    rw [hf, hb]
    have hf' : Finsupp.single (permActTupleG g (frontFaceG t j)) (1 : ZMod 2) =
        normBarActionG G j.1 g (Finsupp.single (frontFaceG t j) 1) := by
      unfold normBarActionG; simp
    have hb' : Finsupp.single (permActTupleG g (backFaceG t j)) (1 : ZMod 2) =
        normBarActionG G (d - j.1) g (Finsupp.single (backFaceG t j) 1) := by
      unfold normBarActionG; simp
    rw [hf', hb', h0, h1]

/-- Key chain homotopy identity in degree `0`. -/
theorem joinHomotopy_boundary_zero {G : Type}
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (h0_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₀ 0 (Finsupp.single t 1)) = 1)
    (h1_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₁ 0 (Finsupp.single t 1)) = 1)
    (x : NormBarG G 0) :
    normBarDiff 4 0 (joinHomotopy φ₀ φ₁ 0 x) = φ₁ 0 x + φ₀ 0 x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]; abel
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul, ← smul_add]
    congr 1
    unfold joinHomotopy
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [show (∑ j : Fin (0 + 1), barE4Cast (by omega : j.1 + (0 - j.1) + 1 = 0 + 1)
          (barJoin j.1 (0 - j.1) (φ₀ j.1 (Finsupp.single (frontFaceG t j) 1))
            (φ₁ (0 - j.1) (Finsupp.single (backFaceG t j) 1)))) =
        barJoin 0 0 (φ₀ 0 (Finsupp.single (frontFaceG t 0) 1))
          (φ₁ 0 (Finsupp.single (backFaceG t 0) 1)) from Fin.sum_univ_one _]
    have hf : frontFaceG t 0 = t := by apply Subtype.ext; funext i; fin_cases i; rfl
    have hb : backFaceG t 0 = t := by apply Subtype.ext; funext i; fin_cases i; rfl
    rw [hf, hb, barJoin_diff_00_lin, h0_aug, h1_aug, one_smul, one_smul]

/-- Contiguous sub-face of `t : NormBarTupleG G d` starting at `a` of degree `len`. -/
def subFaceG {G : Type} {d : ℕ} (t : NormBarTupleG G d) (a len : ℕ) (h : a + len ≤ d) :
    NormBarTupleG G len :=
  ⟨fun i => t.1 ⟨a + i.1, by omega⟩, fun i heq => by
    have hne := t.2 ⟨a + i.1, by omega⟩
    have h1 : (⟨a + i.1, by omega⟩ : Fin d).castSucc = ⟨a + i.castSucc.1, by omega⟩ := rfl
    have h2 : (⟨a + i.1, by omega⟩ : Fin d).succ = ⟨a + i.succ.1, by omega⟩ := by
      ext; simp [Nat.add_assoc]
    rw [h1, h2] at hne
    exact hne heq⟩

private noncomputable def jhTermA {G : Type} [DecidableEq G]
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    {d : ℕ} (t : NormBarTupleG G (d + 1)) (m : Fin (d + 1)) : NormBarE 4 (d + 1) :=
  barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
    (barJoin m.1 (d - m.1)
      (φ₀ m.1 (normBarDiffG G m.1 (Finsupp.single (subFaceG t 0 (m.1 + 1) (by omega)) 1)))
      (φ₁ (d - m.1) (Finsupp.single (subFaceG t (m.1 + 1) (d - m.1) (by omega)) 1)))

private noncomputable def jhTermB {G : Type} [DecidableEq G]
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    {d : ℕ} (t : NormBarTupleG G (d + 1)) (m : Fin (d + 1)) : NormBarE 4 (d + 1) :=
  barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
    (barJoin m.1 (d - m.1)
      (φ₀ m.1 (Finsupp.single (subFaceG t 0 m.1 (by omega)) 1))
      (φ₁ (d - m.1) (normBarDiffG G (d - m.1) (Finsupp.single (subFaceG t m.1 (d - m.1 + 1) (by omega)) 1))))

set_option maxHeartbeats 800000 in
private lemma joinHomotopy_boundary_succ_lhs {G : Type} [DecidableEq G]
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (h0_diff : ∀ d x, normBarDiff 4 d (φ₀ (d + 1) x) = φ₀ d (normBarDiffG G d x))
    (h1_diff : ∀ d x, normBarDiff 4 d (φ₁ (d + 1) x) = φ₁ d (normBarDiffG G d x))
    (h0_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₀ 0 (Finsupp.single t 1)) = 1)
    (h1_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₁ 0 (Finsupp.single t 1)) = 1)
    (d : ℕ) (t : NormBarTupleG G (d + 1)) :
    normBarDiff 4 (d + 1) (joinHomotopy φ₀ φ₁ (d + 1) (Finsupp.single t 1)) =
      φ₁ (d + 1) (Finsupp.single t 1) + φ₀ (d + 1) (Finsupp.single t 1) +
      (∑ m : Fin (d + 1), jhTermA φ₀ φ₁ t m) + (∑ m : Fin (d + 1), jhTermB φ₀ φ₁ t m) := by
  unfold joinHomotopy
  simp only [Finsupp.linearCombination_single, one_smul, map_sum]
  have hterm : ∀ j : Fin (d + 2),
      normBarDiff 4 (d + 1)
        (barE4Cast (by omega : j.1 + (d + 1 - j.1) + 1 = d + 2)
          (barJoin j.1 (d + 1 - j.1)
            (φ₀ j.1 (Finsupp.single (frontFaceG t j) 1))
            (φ₁ (d + 1 - j.1) (Finsupp.single (backFaceG t j) 1)))) =
      (if hj0 : j.1 = 0 then φ₁ (d + 1) (Finsupp.single t 1) else jhTermA φ₀ φ₁ t ⟨j.1 - 1, by omega⟩) +
      (if hjd : j.1 = d + 1 then φ₀ (d + 1) (Finsupp.single t 1) else jhTermB φ₀ φ₁ t ⟨j.1, by omega⟩) := by
    intro j
    rw [← barE4Cast_diff (by omega : j.1 + (d + 1 - j.1) = d + 1)]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hjd : ¬ (0 : ℕ) = d + 1 := by omega
      simp only [Fin.val_zero, ↓reduceDIte, hjd, Nat.sub_zero]
      rw [barJoin_diff_0s_lin, h0_aug, one_smul, h1_diff, map_add, barE4Cast_trans, barE4Cast_rfl,
        barE4Cast_trans]
      congr 1
      · have hb : backFaceG t 0 = t := by apply Subtype.ext; funext i; simp [backFaceG]
        rw [hb]
      · unfold jhTermB
        have hf : frontFaceG t 0 = subFaceG t 0 0 (by omega) := by
          apply Subtype.ext; funext i; simp [frontFaceG, subFaceG]
        have hb : backFaceG t 0 = subFaceG t 0 (d - 0 + 1) (by omega) := by
          apply Subtype.ext; funext i; simp [backFaceG, subFaceG]
        rw [hf, hb]
        rfl
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hjd | hjlt
      · have hj_eq : j = Fin.last (d + 1) := Fin.ext hjd
        subst hj_eq
        have hne0 : ¬ (Fin.last (d + 1)).1 = 0 := by simp
        have hlast_eq : (Fin.last (d + 1)).1 = d + 1 := Fin.val_last (d + 1)
        rw [dif_neg hne0, dif_pos hlast_eq]
        have hlast : ∀ (a b : ℕ) (ha : a = d + 1) (hb : b = 0)
            (u : NormBarTupleG G a) (v : NormBarTupleG G b)
            (hu : ∀ i : Fin (d + 2), u.1 ⟨i.1, by omega⟩ = t.1 i)
            (hv : ∀ i : Fin 1, v.1 ⟨i.1, by omega⟩ = (subFaceG t (d + 1) 0 (by omega)).1 i),
            barE4Cast (by omega : a + b = d + 1)
              (normBarDiff 4 (a + b) (barJoin a b (φ₀ a (Finsupp.single u 1)) (φ₁ b (Finsupp.single v 1)))) =
            jhTermA φ₀ φ₁ t ⟨(Fin.last (d + 1)).1 - 1, by omega⟩ + φ₀ (d + 1) (Finsupp.single t 1) := by
          intro a b ha hb u v hu hv; subst ha; subst hb
          have hu_t : u = t := Subtype.ext (funext hu)
          have hv_s : v = subFaceG t (d + 1) 0 (by omega) := Subtype.ext (funext hv)
          rw [hu_t, hv_s, barJoin_diff_s0_lin, h0_diff, h1_aug, one_smul, barE4Cast_rfl]
          congr 1
          unfold jhTermA
          have hsub_eq : ∀ (m : Fin (d + 1)) (hm : m.1 = d),
              barJoin d 0
                (φ₀ d (normBarDiffG G d (Finsupp.single t 1)))
                (φ₁ 0 (Finsupp.single (subFaceG t (d + 1) 0 (by omega)) 1)) =
              barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
                (barJoin m.1 (d - m.1)
                  (φ₀ m.1 (normBarDiffG G m.1 (Finsupp.single (subFaceG t 0 (m.1 + 1) (by omega)) 1)))
                  (φ₁ (d - m.1) (Finsupp.single (subFaceG t (m.1 + 1) (d - m.1) (by omega)) 1))) := by
            intro m hm
            have hm' : m = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hm
            subst hm'
            have h0 : d - d = 0 := Nat.sub_self d
            have hf : subFaceG t 0 (d + 1) (by omega) = t := by
              apply Subtype.ext; funext i; simp [subFaceG]
            have hstep2 : ∀ (z : ℕ) (hz : z = 0),
                barJoin d 0
                  (φ₀ d (normBarDiffG G d (Finsupp.single t 1)))
                  (φ₁ 0 (Finsupp.single (subFaceG t (d + 1) 0 (by omega)) 1)) =
                barE4Cast (by omega : d + z + 1 = d + 1)
                  (barJoin d z
                    (φ₀ d (normBarDiffG G d (Finsupp.single (subFaceG t 0 (d + 1) (by omega)) 1)))
                    (φ₁ z (Finsupp.single (subFaceG t (d + 1) z (by omega)) 1))) := by
              intro z hz; subst hz; rw [hf, barE4Cast_rfl]
            exact hstep2 (d - d) h0
          exact hsub_eq ⟨(Fin.last (d + 1)).1 - 1, by omega⟩ (by simp)
        exact hlast (Fin.last (d + 1)).1 (d + 1 - (Fin.last (d + 1)).1) hlast_eq (by omega)
          (frontFaceG t (Fin.last (d + 1))) (backFaceG t (Fin.last (d + 1)))
          (fun i => by simp [frontFaceG])
          (fun i => by simp [backFaceG, subFaceG])
      · have hne0 : ¬ j.1 = 0 := by omega
        have hned : ¬ j.1 = d + 1 := by omega
        rw [dif_neg hne0, dif_neg hned]
        obtain ⟨j', hj'⟩ : ∃ j', j.1 = j' + 1 := ⟨j.1 - 1, by omega⟩
        obtain ⟨k', hk'⟩ : ∃ k', d + 1 - j.1 = k' + 1 := ⟨d - j.1, by omega⟩
        have hss : ∀ (a b : ℕ) (ha : a = j' + 1) (hb : b = k' + 1)
            (u : NormBarTupleG G a) (v : NormBarTupleG G b)
            (hu : ∀ i : Fin (j' + 2), u.1 ⟨i.1, by omega⟩ = (subFaceG t 0 (j' + 1) (by omega)).1 i)
            (hv : ∀ i : Fin (k' + 2), v.1 ⟨i.1, by omega⟩ = (subFaceG t (j' + 1) (k' + 1) (by omega)).1 i),
            barE4Cast (by omega : a + b = d + 1)
              (normBarDiff 4 (a + b) (barJoin a b (φ₀ a (Finsupp.single u 1)) (φ₁ b (Finsupp.single v 1)))) =
            barE4Cast (by omega : j' + (k' + 1) + 1 = d + 1)
              (barJoin j' (k' + 1)
                (φ₀ j' (normBarDiffG G j' (Finsupp.single (subFaceG t 0 (j' + 1) (by omega)) 1)))
                (φ₁ (k' + 1) (Finsupp.single (subFaceG t (j' + 1) (k' + 1) (by omega)) 1))) +
            barE4Cast (by omega : (j' + 1) + k' + 1 = d + 1)
              (barJoin (j' + 1) k'
                (φ₀ (j' + 1) (Finsupp.single (subFaceG t 0 (j' + 1) (by omega)) 1))
                (φ₁ k' (normBarDiffG G k' (Finsupp.single (subFaceG t (j' + 1) (k' + 1) (by omega)) 1)))) := by
          intro a b ha hb u v hu hv; subst ha; subst hb
          have hu' : u = subFaceG t 0 (j' + 1) (by omega) := Subtype.ext (funext hu)
          have hv' : v = subFaceG t (j' + 1) (k' + 1) (by omega) := Subtype.ext (funext hv)
          subst hu'; subst hv'
          rw [barJoin_diff_ss_lin, map_add, barE4Cast_trans, barE4Cast_trans, h0_diff, h1_diff]
        rw [hss j.1 (d + 1 - j.1) hj' hk' (frontFaceG t j) (backFaceG t j)
          (fun i => by simp [frontFaceG, subFaceG])
          (fun i => by simp [backFaceG, subFaceG]; apply congrArg t.1; apply Fin.ext; dsimp only; omega)]
        congr 1
        · unfold jhTermA
          have hj'_lt : j' < d + 1 := by omega
          have hA_aux : ∀ (m : Fin (d + 1)) (hm : m.1 = j') (r : ℕ) (hr : r = k' + 1),
              barE4Cast (by omega : j' + (k' + 1) + 1 = d + 1)
                (barJoin j' (k' + 1)
                  (φ₀ j' (normBarDiffG G j' (Finsupp.single (subFaceG t 0 (j' + 1) (by omega)) 1)))
                  (φ₁ (k' + 1) (Finsupp.single (subFaceG t (j' + 1) (k' + 1) (by omega)) 1))) =
              barE4Cast (by omega : m.1 + r + 1 = d + 1)
                (barJoin m.1 r
                  (φ₀ m.1 (normBarDiffG G m.1 (Finsupp.single (subFaceG t 0 (m.1 + 1) (by omega)) 1)))
                  (φ₁ r (Finsupp.single (subFaceG t (m.1 + 1) r (by omega)) 1))) := by
            intro m hm r hr
            have hm' : m = ⟨j', hj'_lt⟩ := Fin.ext hm
            subst hm'; subst hr; rfl
          exact hA_aux ⟨j.1 - 1, by omega⟩ (by dsimp only; omega) (d - (j.1 - 1)) (by omega)
        · unfold jhTermB
          have hj'1_lt : j' + 1 < d + 1 := by omega
          have hB_aux : ∀ (m : Fin (d + 1)) (hm : m.1 = j' + 1) (r : ℕ) (hr : r = k'),
              barE4Cast (by omega : (j' + 1) + k' + 1 = d + 1)
                (barJoin (j' + 1) k'
                  (φ₀ (j' + 1) (Finsupp.single (subFaceG t 0 (j' + 1) (by omega)) 1))
                  (φ₁ k' (normBarDiffG G k' (Finsupp.single (subFaceG t (j' + 1) (k' + 1) (by omega)) 1)))) =
              barE4Cast (by omega : m.1 + r + 1 = d + 1)
                (barJoin m.1 r
                  (φ₀ m.1 (Finsupp.single (subFaceG t 0 m.1 (by omega)) 1))
                  (φ₁ r (normBarDiffG G r (Finsupp.single (subFaceG t m.1 (r + 1) (by omega)) 1)))) := by
            intro m hm r hr
            have hm' : m = ⟨j' + 1, hj'1_lt⟩ := Fin.ext hm
            subst hm'; subst hr; rfl
          exact hB_aux ⟨j.1, by omega⟩ (by dsimp only; omega) (d - j.1) (by omega)
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsumA : (∑ j : Fin (d + 2),
      if hj0 : j.1 = 0 then φ₁ (d + 1) (Finsupp.single t 1) else jhTermA φ₀ φ₁ t ⟨j.1 - 1, by omega⟩) =
      φ₁ (d + 1) (Finsupp.single t 1) + ∑ m : Fin (d + 1), jhTermA φ₀ φ₁ t m := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero, one_ne_zero,
      and_false, Nat.add_sub_cancel, Fin.eta]
  have hsumB : (∑ j : Fin (d + 2),
      if hjd : j.1 = d + 1 then φ₀ (d + 1) (Finsupp.single t 1) else jhTermB φ₀ φ₁ t ⟨j.1, by omega⟩) =
      (∑ m : Fin (d + 1), jhTermB φ₀ φ₁ t m) + φ₀ (d + 1) (Finsupp.single t 1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hne : ¬ m.castSucc.1 = d + 1 := by simp only [Fin.coe_castSucc]; omega
    rw [dif_neg hne]
    rfl
  rw [hsumA, hsumB]
  have hrearr : ∀ (x₁ x₂ s₁ s₂ : NormBarE 4 (d + 1)),
      (x₁ + s₁) + (s₂ + x₂) = x₁ + x₂ + s₁ + s₂ := fun x₁ x₂ s₁ s₂ => by
    rw [add_comm s₂ x₂, add_assoc x₁ s₁ (x₂ + s₂), ← add_assoc s₁ x₂ s₂,
      add_comm s₁ x₂, add_assoc x₂ s₁ s₂, ← add_assoc x₁ x₂ (s₁ + s₂), ← add_assoc (x₁ + x₂) s₁ s₂]
  exact hrearr _ _ _ _

set_option maxHeartbeats 800000 in
private lemma joinHomotopy_boundary_succ_ab {G : Type} [DecidableEq G]
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (d : ℕ) (t : NormBarTupleG G (d + 1)) :
    (∑ m : Fin (d + 1), jhTermA φ₀ φ₁ t m) + (∑ m : Fin (d + 1), jhTermB φ₀ φ₁ t m) =
      joinHomotopy φ₀ φ₁ d (normBarDiffG G d (Finsupp.single t 1)) := by
  have hAB_m : ∀ m : Fin (d + 1),
      jhTermA φ₀ φ₁ t m + jhTermB φ₀ φ₁ t m =
        (∑ k : Fin (m.1 + 1),
          if hnd : IsNonDegenG (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) then
            barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
              (barJoin m.1 (d - m.1)
                (φ₀ m.1 (Finsupp.single (frontFaceG ⟨t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1))
                (φ₁ (d - m.1) (Finsupp.single (backFaceG ⟨t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1)))
          else 0) +
        (∑ k : Fin (d + 1 - m.1),
          if hnd : IsNonDegenG (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) then
            barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
              (barJoin m.1 (d - m.1)
                (φ₀ m.1 (Finsupp.single (frontFaceG ⟨t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1))
                (φ₁ (d - m.1) (Finsupp.single (backFaceG ⟨t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1)))
          else 0) := by
    intro m
    unfold jhTermA jhTermB normBarDiffG
    simp only [Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply]
    rw [Fin.sum_univ_castSucc (n := m.1 + 1), Fin.sum_univ_succ (n := d - m.1 + 1)]
    have hmid_A : IsNonDegenG ((subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ (Fin.last (m.1 + 1)).succAbove) := by
      have : (subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ (Fin.last (m.1 + 1)).succAbove =
          (subFaceG t 0 m.1 (by omega)).1 := by
        funext i; simp [Function.comp, subFaceG, Fin.succAbove_last]
      rw [this]; exact (subFaceG t 0 m.1 (by omega)).2
    have hmid_B : IsNonDegenG ((subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ (0 : Fin (d - m.1 + 2)).succAbove) := by
      have : (subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ (0 : Fin (d - m.1 + 2)).succAbove =
          (subFaceG t (m.1 + 1) (d - m.1) (by omega)).1 := by
        funext i; simp only [Function.comp, subFaceG, Fin.succAbove_zero]
        apply congrArg t.1; apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [this]; exact (subFaceG t (m.1 + 1) (d - m.1) (by omega)).2
    rw [dif_pos hmid_A, dif_pos hmid_B]
    have hmid_eq :
        barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
          (barJoin m.1 (d - m.1)
            (φ₀ m.1 (Finsupp.single ⟨(subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ (Fin.last (m.1 + 1)).succAbove, hmid_A⟩ 1))
            (φ₁ (d - m.1) (Finsupp.single (subFaceG t (m.1 + 1) (d - m.1) (by omega)) 1))) =
        barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
          (barJoin m.1 (d - m.1)
            (φ₀ m.1 (Finsupp.single (subFaceG t 0 m.1 (by omega)) 1))
            (φ₁ (d - m.1) (Finsupp.single ⟨(subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ (0 : Fin (d - m.1 + 2)).succAbove, hmid_B⟩ 1))) := by
      apply congrArg (barE4Cast _)
      congr 1
      · apply congrArg (barJoin m.1 (d - m.1))
        apply congrArg (φ₀ m.1)
        apply congrArg (fun u => Finsupp.single u 1)
        apply Subtype.ext; funext i; simp [Function.comp, subFaceG, Fin.succAbove_last]
      · apply congrArg (φ₁ (d - m.1))
        apply congrArg (fun u => Finsupp.single u 1)
        apply Subtype.ext; funext i
        simp only [Function.comp, subFaceG, Fin.succAbove_zero]
        apply congrArg t.1; apply Fin.ext; simp only [Fin.val_succ]; omega
    have hcancel : ∀ (u v c : NormBarE 4 (d + 1)), (u + c) + (c + v) = u + v := by
      intro u v c
      rw [add_assoc u c (c + v), ← add_assoc c c v, zmod2_add_self, zero_add]
    rw [hmid_eq, hcancel]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : IsNonDegenG ((subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ k.castSucc.succAbove) ↔
          IsNonDegenG (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) := by
        constructor
        · intro h i hi
          by_cases him : i.1 < m.1
          · apply h ⟨i.1, him⟩
            have e1 : ((subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ k.castSucc.succAbove) (⟨i.1, him⟩ : Fin m.1).castSucc =
                (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) i.castSucc := by
              simp only [Function.comp, subFaceG, Nat.zero_add]; apply congrArg t.1; apply Fin.ext; dsimp only
              by_cases hki : i.1 < k.1
              · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1, him⟩ : Fin m.1).castSucc.castSucc < k.castSucc from hki),
                    Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc.castSucc < ⟨k.1, by omega⟩ from hki)]; rfl
              · rw [Fin.succAbove_of_le_castSucc _ _ (show k.castSucc ≤ (⟨i.1, him⟩ : Fin m.1).castSucc.castSucc from not_lt.mp hki),
                    Fin.succAbove_of_le_castSucc _ _ (show ⟨k.1, by omega⟩ ≤ i.castSucc.castSucc from not_lt.mp hki)]; rfl
            have e2 : ((subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ k.castSucc.succAbove) (⟨i.1, him⟩ : Fin m.1).succ =
                (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) i.succ := by
              simp only [Function.comp, subFaceG, Nat.zero_add]; apply congrArg t.1; apply Fin.ext; dsimp only
              by_cases hki : i.1 + 1 < k.1
              · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1, him⟩ : Fin m.1).succ.castSucc < k.castSucc from hki),
                    Fin.succAbove_of_castSucc_lt _ _ (show i.succ.castSucc < ⟨k.1, by omega⟩ from hki)]; rfl
              · rw [Fin.succAbove_of_le_castSucc _ _ (show k.castSucc ≤ (⟨i.1, him⟩ : Fin m.1).succ.castSucc from not_lt.mp hki),
                    Fin.succAbove_of_le_castSucc _ _ (show ⟨k.1, by omega⟩ ≤ i.succ.castSucc from not_lt.mp hki)]; rfl
            rw [e1, e2]; exact hi
          · have hge1 : (⟨k.1, by omega⟩ : Fin (d + 2)) ≤ i.castSucc.castSucc := by
              simp only [Fin.le_iff_val_le_val, Fin.coe_castSucc]; omega
            have hge2 : (⟨k.1, by omega⟩ : Fin (d + 2)) ≤ i.succ.castSucc := by
              simp only [Fin.le_iff_val_le_val, Fin.coe_castSucc, Fin.val_succ]; omega
            simp only [Function.comp] at hi
            rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2] at hi
            exact t.2 i.succ hi
        · intro h i hi
          apply h ⟨i.1, by omega⟩
          have e1 : (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) (⟨i.1, by omega⟩ : Fin d).castSucc =
              ((subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ k.castSucc.succAbove) i.castSucc := by
            simp only [Function.comp, subFaceG, Nat.zero_add]; apply congrArg t.1; apply Fin.ext; dsimp only
            by_cases hki : i.1 < k.1
            · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1, by omega⟩ : Fin d).castSucc.castSucc < ⟨k.1, by omega⟩ from hki),
                  Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc.castSucc < k.castSucc from hki)]; rfl
            · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨k.1, by omega⟩ ≤ (⟨i.1, by omega⟩ : Fin d).castSucc.castSucc from not_lt.mp hki),
                  Fin.succAbove_of_le_castSucc _ _ (show k.castSucc ≤ i.castSucc.castSucc from not_lt.mp hki)]; rfl
          have e2 : (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) (⟨i.1, by omega⟩ : Fin d).succ =
              ((subFaceG t 0 (m.1 + 1) (by omega)).1 ∘ k.castSucc.succAbove) i.succ := by
            simp only [Function.comp, subFaceG, Nat.zero_add]; apply congrArg t.1; apply Fin.ext; dsimp only
            by_cases hki : i.1 + 1 < k.1
            · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1, by omega⟩ : Fin d).succ.castSucc < ⟨k.1, by omega⟩ from hki),
                  Fin.succAbove_of_castSucc_lt _ _ (show i.succ.castSucc < k.castSucc from hki)]; rfl
            · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨k.1, by omega⟩ ≤ (⟨i.1, by omega⟩ : Fin d).succ.castSucc from not_lt.mp hki),
                  Fin.succAbove_of_le_castSucc _ _ (show k.castSucc ≤ i.succ.castSucc from not_lt.mp hki)]; rfl
          rw [e1, e2]; exact hi
      by_cases hnd : IsNonDegenG (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove)
      · rw [dif_pos (hiff.mpr hnd), dif_pos hnd]
        apply congrArg (barE4Cast _)
        congr 1
        · apply congrArg (barJoin m.1 (d - m.1))
          apply congrArg (φ₀ m.1)
          apply congrArg (fun u => Finsupp.single u 1)
          apply Subtype.ext; funext i
          simp only [Function.comp, subFaceG, frontFaceG, Nat.zero_add]
          apply congrArg t.1; apply Fin.ext; dsimp only
          by_cases hki : i.1 < k.1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < k.castSucc from hki),
                Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1, by omega⟩ : Fin (d + 1)).castSucc < ⟨k.1, by omega⟩ from hki)]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (show k.castSucc ≤ i.castSucc from not_lt.mp hki),
                Fin.succAbove_of_le_castSucc _ _ (show ⟨k.1, by omega⟩ ≤ (⟨i.1, by omega⟩ : Fin (d + 1)).castSucc from not_lt.mp hki)]; rfl
        · apply congrArg (φ₁ (d - m.1))
          apply congrArg (fun u => Finsupp.single u 1)
          apply Subtype.ext; funext i
          simp only [Function.comp, subFaceG, backFaceG]
          have hge : (⟨k.1, by omega⟩ : Fin (d + 2)) ≤ (⟨m.1 + i.1, by omega⟩ : Fin (d + 1)).castSucc := by
            simp only [Fin.le_iff_val_le_val, Fin.coe_castSucc]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          apply congrArg t.1; apply Fin.ext; simp; omega
      · rw [dif_neg (fun h => hnd (hiff.mp h)), dif_neg hnd, map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · have hsub_eq : d - m.1 + 1 = d + 1 - m.1 := by omega
      rw [← Equiv.sum_comp (finCongr hsub_eq)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : IsNonDegenG ((subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ k.succ.succAbove) ↔
          IsNonDegenG (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) := by
        constructor
        · intro h i hi
          by_cases him : i.1 < m.1
          · have hlt1 : i.castSucc.castSucc < (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)) := by
              simp only [Fin.lt_iff_val_lt_val, Fin.coe_castSucc]; omega
            have hlt2 : i.succ.castSucc < (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)) := by
              simp only [Fin.lt_iff_val_lt_val, Fin.coe_castSucc, Fin.val_succ]; omega
            simp only [Function.comp] at hi
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2] at hi
            exact t.2 i.castSucc hi
          · apply h ⟨i.1 - m.1, by omega⟩
            have e1 : ((subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ k.succ.succAbove)
                  (⟨i.1 - m.1, by omega⟩ : Fin (d - m.1)).castSucc =
                (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) i.castSucc := by
              simp only [Function.comp, subFaceG]; apply congrArg t.1; apply Fin.ext; dsimp only
              by_cases hki : i.1 - m.1 < k.1 + 1
              · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1 - m.1, by omega⟩ : Fin (d - m.1)).castSucc.castSucc < k.succ from hki),
                    Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc.castSucc < ⟨m.1 + 1 + k.1, by omega⟩ by simp [Fin.lt_iff_val_lt_val]; omega)]
                simp; omega
              · rw [Fin.succAbove_of_le_castSucc _ _ (show k.succ ≤ (⟨i.1 - m.1, by omega⟩ : Fin (d - m.1)).castSucc.castSucc from not_lt.mp hki),
                    Fin.succAbove_of_le_castSucc _ _ (show ⟨m.1 + 1 + k.1, by omega⟩ ≤ i.castSucc.castSucc by simp [Fin.le_iff_val_le_val]; omega)]
                simp; omega
            have e2 : ((subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ k.succ.succAbove)
                  (⟨i.1 - m.1, by omega⟩ : Fin (d - m.1)).succ =
                (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) i.succ := by
              simp only [Function.comp, subFaceG]; apply congrArg t.1; apply Fin.ext; dsimp only
              by_cases hki : i.1 - m.1 + 1 < k.1 + 1
              · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i.1 - m.1, by omega⟩ : Fin (d - m.1)).succ.castSucc < k.succ from hki),
                    Fin.succAbove_of_castSucc_lt _ _ (show i.succ.castSucc < ⟨m.1 + 1 + k.1, by omega⟩ by simp [Fin.lt_iff_val_lt_val]; omega)]
                simp; omega
              · rw [Fin.succAbove_of_le_castSucc _ _ (show k.succ ≤ (⟨i.1 - m.1, by omega⟩ : Fin (d - m.1)).succ.castSucc from not_lt.mp hki),
                    Fin.succAbove_of_le_castSucc _ _ (show ⟨m.1 + 1 + k.1, by omega⟩ ≤ i.succ.castSucc by simp [Fin.le_iff_val_le_val]; omega)]
                simp; omega
            rw [e1, e2]; exact hi
        · intro h i hi
          apply h ⟨m.1 + i.1, by omega⟩
          have e1 : (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) (⟨m.1 + i.1, by omega⟩ : Fin d).castSucc =
              ((subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ k.succ.succAbove) i.castSucc := by
            simp only [Function.comp, subFaceG]; apply congrArg t.1; apply Fin.ext; dsimp only
            by_cases hki : i.1 < k.1 + 1
            · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨m.1 + i.1, by omega⟩ : Fin d).castSucc.castSucc < ⟨m.1 + 1 + k.1, by omega⟩ by simp [Fin.lt_iff_val_lt_val]; omega),
                  Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc.castSucc < k.succ from hki)]
              simp
            · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨m.1 + 1 + k.1, by omega⟩ ≤ (⟨m.1 + i.1, by omega⟩ : Fin d).castSucc.castSucc by simp [Fin.le_iff_val_le_val]; omega),
                  Fin.succAbove_of_le_castSucc _ _ (show k.succ ≤ i.castSucc.castSucc from not_lt.mp hki)]
              simp; omega
          have e2 : (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) (⟨m.1 + i.1, by omega⟩ : Fin d).succ =
              ((subFaceG t m.1 (d - m.1 + 1) (by omega)).1 ∘ k.succ.succAbove) i.succ := by
            simp only [Function.comp, subFaceG]; apply congrArg t.1; apply Fin.ext; dsimp only
            by_cases hki : i.1 + 1 < k.1 + 1
            · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨m.1 + i.1, by omega⟩ : Fin d).succ.castSucc < ⟨m.1 + 1 + k.1, by omega⟩ by simp [Fin.lt_iff_val_lt_val]; omega),
                  Fin.succAbove_of_castSucc_lt _ _ (show i.succ.castSucc < k.succ from hki)]
              simp; omega
            · rw [Fin.succAbove_of_le_castSucc _ _ (show ⟨m.1 + 1 + k.1, by omega⟩ ≤ (⟨m.1 + i.1, by omega⟩ : Fin d).succ.castSucc by simp [Fin.le_iff_val_le_val]; omega),
                  Fin.succAbove_of_le_castSucc _ _ (show k.succ ≤ i.succ.castSucc from not_lt.mp hki)]
              simp; omega
          rw [e1, e2]; exact hi
      have hkc : (finCongr hsub_eq k).1 = k.1 := rfl
      simp only [hkc]
      by_cases hnd : IsNonDegenG (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove)
      · rw [dif_pos (hiff.mpr hnd), dif_pos hnd]
        apply congrArg (barE4Cast _)
        congr 1
        · apply congrArg (barJoin m.1 (d - m.1))
          apply congrArg (φ₀ m.1)
          apply congrArg (fun u => Finsupp.single u 1)
          apply Subtype.ext; funext i
          simp only [Function.comp, subFaceG, frontFaceG, Nat.zero_add]
          have hlt : (⟨i.1, by omega⟩ : Fin (d + 1)).castSucc < (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)) := by
            simp only [Fin.lt_iff_val_lt_val, Fin.coe_castSucc]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
        · apply congrArg (φ₁ (d - m.1))
          apply congrArg (fun u => Finsupp.single u 1)
          apply Subtype.ext; funext i
          simp only [Function.comp, subFaceG, backFaceG]; apply congrArg t.1; apply Fin.ext; dsimp only
          by_cases hki : i.1 < k.1 + 1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < k.succ from hki),
                Fin.succAbove_of_castSucc_lt _ _ (show (⟨m.1 + i.1, by omega⟩ : Fin (d + 1)).castSucc < ⟨m.1 + 1 + k.1, by omega⟩ by simp [Fin.lt_iff_val_lt_val]; omega)]
            simp
          · rw [Fin.succAbove_of_le_castSucc _ _ (show k.succ ≤ i.castSucc from not_lt.mp hki),
                Fin.succAbove_of_le_castSucc _ _ (show ⟨m.1 + 1 + k.1, by omega⟩ ≤ (⟨m.1 + i.1, by omega⟩ : Fin (d + 1)).castSucc by simp [Fin.le_iff_val_le_val]; omega)]
            simp; omega
      · rw [dif_neg (fun h => hnd (hiff.mp h)), dif_neg hnd, map_zero, map_zero, map_zero]
  rw [← Finset.sum_add_distrib]
  simp_rw [hAB_m]
  have hmerge : ∀ m : Fin (d + 1),
      (∑ k : Fin (m.1 + 1),
        if hnd : IsNonDegenG (t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove) then
          barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
            (barJoin m.1 (d - m.1)
              (φ₀ m.1 (Finsupp.single (frontFaceG ⟨t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1))
              (φ₁ (d - m.1) (Finsupp.single (backFaceG ⟨t.1 ∘ (⟨k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1)))
        else 0) +
      (∑ k : Fin (d + 1 - m.1),
        if hnd : IsNonDegenG (t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove) then
          barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
            (barJoin m.1 (d - m.1)
              (φ₀ m.1 (Finsupp.single (frontFaceG ⟨t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1))
              (φ₁ (d - m.1) (Finsupp.single (backFaceG ⟨t.1 ∘ (⟨m.1 + 1 + k.1, by omega⟩ : Fin (d + 2)).succAbove, hnd⟩ m) 1)))
        else 0) =
      ∑ k : Fin (d + 2),
        if hnd : IsNonDegenG (t.1 ∘ k.succAbove) then
          barE4Cast (by omega : m.1 + (d - m.1) + 1 = d + 1)
            (barJoin m.1 (d - m.1)
              (φ₀ m.1 (Finsupp.single (frontFaceG ⟨t.1 ∘ k.succAbove, hnd⟩ m) 1))
              (φ₁ (d - m.1) (Finsupp.single (backFaceG ⟨t.1 ∘ k.succAbove, hnd⟩ m) 1)))
        else 0 := by
    intro m
    let e : Fin (m.1 + 1) ⊕ Fin (d + 1 - m.1) ≃ Fin (d + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  simp_rw [hmerge]
  rw [Finset.sum_comm]
  unfold normBarDiffG joinHomotopy
  simp only [Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hnd : IsNonDegenG (t.1 ∘ k.succAbove)
  · simp only [dif_pos hnd, Finsupp.linearCombination_single, one_smul]
  · simp only [dif_neg hnd, map_zero, Finset.sum_const_zero]

/-- Key chain homotopy identity in degree `d + 1`:
`∂(J(x)) + J(∂x) = φ₁(x) + φ₀(x)` (BMM Lemma 1.1 & Theorem 1.3). -/
theorem joinHomotopy_boundary_succ {G : Type} [DecidableEq G]
    (φ₀ φ₁ : ∀ d, NormBarG G d →ₗ[ZMod 2] NormBarE 4 d)
    (h0_diff : ∀ d x, normBarDiff 4 d (φ₀ (d + 1) x) = φ₀ d (normBarDiffG G d x))
    (h1_diff : ∀ d x, normBarDiff 4 d (φ₁ (d + 1) x) = φ₁ d (normBarDiffG G d x))
    (h0_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₀ 0 (Finsupp.single t 1)) = 1)
    (h1_aug : ∀ t : NormBarTupleG G 0, normBarAug4 (φ₁ 0 (Finsupp.single t 1)) = 1)
    (d : ℕ) (x : NormBarG G (d + 1)) :
    normBarDiff 4 (d + 1) (joinHomotopy φ₀ φ₁ (d + 1) x) +
      joinHomotopy φ₀ φ₁ d (normBarDiffG G d x) =
      φ₁ (d + 1) x + φ₀ (d + 1) x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp only [map_zero, add_zero]
  | hadd a b ha hb =>
    simp only [map_add]
    have h4 : ∀ u₁ u₂ v₁ v₂ : NormBarE 4 (d + 1),
        (u₁ + u₂) + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) := fun u₁ u₂ v₁ v₂ => by
      rw [add_assoc u₁ u₂ (v₁ + v₂), ← add_assoc u₂ v₁ v₂, add_comm u₂ v₁,
        add_assoc v₁ u₂ v₂, ← add_assoc u₁ v₁ (u₂ + v₂)]
    rw [h4, ha, hb, h4]
  | hsingle t a =>
    rw [show Finsupp.single t a = a • Finsupp.single t 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul, ← smul_add]
    congr 1
    rw [joinHomotopy_boundary_succ_lhs φ₀ φ₁ h0_diff h1_diff h0_aug h1_aug d t,
      add_assoc (φ₁ (d + 1) (Finsupp.single t 1) + φ₀ (d + 1) (Finsupp.single t 1)),
      joinHomotopy_boundary_succ_ab φ₀ φ₁ d t,
      add_assoc, zmod2_add_self, add_zero]

end HopfInvariantOne.Impl.SteenrodSquares.Adem
