import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable

/-!
# Finite admissible-basis classification of `StdCycle` for `k = 2` and `k = 3`

Using the Serre–Cartan admissible basis (`steenrod_admissible_span` and
`steenrod_admissible_linearIndependent`), we classify arbitrary `d₂ : StdCycle S α 2` and
`d₃ : StdCycle S α 3` as canonical cycles plus explicit `ZMod 2`-linear combinations of
2 and 5 basis kernel cycles, respectively.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.KernelClass

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Impl.SteenrodMilnor.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable

/-! ### Enumeration of `AdmissibleSeq d` for `d ∈ {3, 4, 5, 7, 8}` -/

private lemma admissible_head_pos : ∀ {l : List ℕ} {a : ℕ}, IsAdmissible (a :: l) → 0 < a
  | [], _, h => h
  | _ :: _, _, h => by have := admissible_head_pos h.2; have := h.1; omega

private lemma admissible_deg3 (I : AdmissibleSeq 3) : I.1 = [3] ∨ I.1 = [2, 1] := by
  rcases I with ⟨l, hadm, hsum⟩
  match l with
  | [] => simp at hsum
  | [a] => simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp [IsAdmissible] at hadm hsum
    have : a = 2 ∧ b = 1 := by omega
    rcases this with ⟨rfl, rfl⟩; right; rfl
  | [a, b, c] => simp [IsAdmissible] at hadm hsum; omega
  | a :: b :: c :: d :: rest =>
    have := admissible_head_pos hadm.2.2.2; have := hadm.1; have := hadm.2.1; have := hadm.2.2.1
    simp only [List.sum_cons] at hsum; omega

private lemma admissible_deg4 (I : AdmissibleSeq 4) : I.1 = [4] ∨ I.1 = [3, 1] := by
  rcases I with ⟨l, hadm, hsum⟩
  match l with
  | [] => simp at hsum
  | [a] => simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp [IsAdmissible] at hadm hsum
    have : a = 3 ∧ b = 1 := by omega
    rcases this with ⟨rfl, rfl⟩; right; rfl
  | [a, b, c] => simp [IsAdmissible] at hadm hsum; omega
  | a :: b :: c :: d :: rest =>
    have := admissible_head_pos hadm.2.2.2; have := hadm.1; have := hadm.2.1; have := hadm.2.2.1
    simp only [List.sum_cons] at hsum; omega

private lemma admissible_deg5 (I : AdmissibleSeq 5) : I.1 = [5] ∨ I.1 = [4, 1] := by
  rcases I with ⟨l, hadm, hsum⟩
  match l with
  | [] => simp at hsum
  | [a] => simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp [IsAdmissible] at hadm hsum
    have : a = 4 ∧ b = 1 := by omega
    rcases this with ⟨rfl, rfl⟩; right; rfl
  | [a, b, c] => simp [IsAdmissible] at hadm hsum; omega
  | a :: b :: c :: d :: rest =>
    have := admissible_head_pos hadm.2.2.2; have := hadm.1; have := hadm.2.1; have := hadm.2.2.1
    simp only [List.sum_cons] at hsum; omega

private lemma admissible_deg7 (I : AdmissibleSeq 7) :
    I.1 = [7] ∨ I.1 = [6, 1] ∨ I.1 = [5, 2] ∨ I.1 = [4, 2, 1] := by
  rcases I with ⟨l, hadm, hsum⟩
  match l with
  | [] => simp at hsum
  | [a] => simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp [IsAdmissible] at hadm hsum
    have : (a = 6 ∧ b = 1) ∨ (a = 5 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
  | [a, b, c] =>
    simp [IsAdmissible] at hadm hsum
    have : a = 4 ∧ b = 2 ∧ c = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
  | a :: b :: c :: d :: rest =>
    have := admissible_head_pos hadm.2.2.2; have := hadm.1; have := hadm.2.1; have := hadm.2.2.1
    simp only [List.sum_cons] at hsum; omega

private lemma admissible_deg8 (I : AdmissibleSeq 8) :
    I.1 = [8] ∨ I.1 = [7, 1] ∨ I.1 = [6, 2] ∨ I.1 = [5, 2, 1] := by
  rcases I with ⟨l, hadm, hsum⟩
  match l with
  | [] => simp at hsum
  | [a] => simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp [IsAdmissible] at hadm hsum
    have : (a = 7 ∧ b = 1) ∨ (a = 6 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
  | [a, b, c] =>
    simp [IsAdmissible] at hadm hsum
    have : a = 5 ∧ b = 2 ∧ c = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
  | a :: b :: c :: d :: rest =>
    have := admissible_head_pos hadm.2.2.2; have := hadm.1; have := hadm.2.1; have := hadm.2.2.1
    simp only [List.sum_cons] at hsum; omega

/-! ### Spanning in `A_d` for `d ∈ {3, 4, 5, 7, 8}` -/

private lemma mem_span_of_admissible_subset {d : ℕ} {S : Set SteenrodAlgebra}
    (hS : ∀ I : AdmissibleSeq d, sqMonomial I.1 ∈ S)
    {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece d) :
    x ∈ Submodule.span (ZMod 2) S := by
  have htop : (⟨x, hx⟩ : steenrodDegreePiece d) ∈
      Submodule.span (ZMod 2)
        (Set.range (fun I : AdmissibleSeq d =>
          (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ :
            steenrodDegreePiece d))) := by
    rw [steenrod_admissible_span d]; trivial
  have hmap := Submodule.apply_mem_span_image_of_mem_span (steenrodDegreePiece d).subtype htop
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨I, rfl⟩, rfl⟩
  exact hS I

lemma span_deg3 {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 3) :
    ∃ c₁ c₂ : ZMod 2, x = c₁ • Sq 3 + c₂ • (Sq 2 * Sq 1) := by
  have hmem : x ∈ Submodule.span (ZMod 2) ({Sq 3, Sq 2 * Sq 1} : Set SteenrodAlgebra) := by
    refine mem_span_of_admissible_subset (fun I => ?_) hx
    rcases admissible_deg3 I with h | h <;> simp [h, sqMonomial, Sq]
  rw [Submodule.mem_span_pair] at hmem; rcases hmem with ⟨c₁, c₂, h⟩; exact ⟨c₁, c₂, h.symm⟩

lemma span_deg4 {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 4) :
    ∃ c₁ c₂ : ZMod 2, x = c₁ • Sq 4 + c₂ • (Sq 3 * Sq 1) := by
  have hmem : x ∈ Submodule.span (ZMod 2) ({Sq 4, Sq 3 * Sq 1} : Set SteenrodAlgebra) := by
    refine mem_span_of_admissible_subset (fun I => ?_) hx
    rcases admissible_deg4 I with h | h <;> simp [h, sqMonomial, Sq]
  rw [Submodule.mem_span_pair] at hmem; rcases hmem with ⟨c₁, c₂, h⟩; exact ⟨c₁, c₂, h.symm⟩

lemma span_deg5 {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 5) :
    ∃ c₁ c₂ : ZMod 2, x = c₁ • Sq 5 + c₂ • (Sq 4 * Sq 1) := by
  have hmem : x ∈ Submodule.span (ZMod 2) ({Sq 5, Sq 4 * Sq 1} : Set SteenrodAlgebra) := by
    refine mem_span_of_admissible_subset (fun I => ?_) hx
    rcases admissible_deg5 I with h | h <;> simp [h, sqMonomial, Sq]
  rw [Submodule.mem_span_pair] at hmem; rcases hmem with ⟨c₁, c₂, h⟩; exact ⟨c₁, c₂, h.symm⟩

lemma span_deg7 {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 7) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      x = c₁ • Sq 7 + c₂ • (Sq 6 * Sq 1) + c₃ • (Sq 5 * Sq 2) +
          c₄ • (Sq 4 * (Sq 2 * Sq 1)) := by
  have hmem : x ∈ Submodule.span (ZMod 2)
      ({Sq 7, Sq 6 * Sq 1, Sq 5 * Sq 2, Sq 4 * (Sq 2 * Sq 1)} : Set SteenrodAlgebra) := by
    refine mem_span_of_admissible_subset (fun I => ?_) hx
    rcases admissible_deg7 I with h | h | h | h <;> simp [h, sqMonomial, Sq, mul_assoc]
  rw [Submodule.mem_span_insert] at hmem; rcases hmem with ⟨c₁, y₁, hy₁, rfl⟩
  rw [Submodule.mem_span_insert] at hy₁; rcases hy₁ with ⟨c₂, y₂, hy₂, rfl⟩
  rw [Submodule.mem_span_pair] at hy₂; rcases hy₂ with ⟨c₃, c₄, rfl⟩
  exact ⟨c₁, c₂, c₃, c₄, by abel⟩

lemma span_deg8 {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 8) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      x = c₁ • Sq 8 + c₂ • (Sq 7 * Sq 1) + c₃ • (Sq 6 * Sq 2) +
          c₄ • (Sq 5 * (Sq 2 * Sq 1)) := by
  have hmem : x ∈ Submodule.span (ZMod 2)
      ({Sq 8, Sq 7 * Sq 1, Sq 6 * Sq 2, Sq 5 * (Sq 2 * Sq 1)} : Set SteenrodAlgebra) := by
    refine mem_span_of_admissible_subset (fun I => ?_) hx
    rcases admissible_deg8 I with h | h | h | h <;> simp [h, sqMonomial, Sq, mul_assoc]
  rw [Submodule.mem_span_insert] at hmem; rcases hmem with ⟨c₁, y₁, hy₁, rfl⟩
  rw [Submodule.mem_span_insert] at hy₁; rcases hy₁ with ⟨c₂, y₂, hy₂, rfl⟩
  rw [Submodule.mem_span_pair] at hy₂; rcases hy₂ with ⟨c₃, c₄, rfl⟩
  exact ⟨c₁, c₂, c₃, c₄, by abel⟩

/-! ### Linear independence coordinate extraction in `A_5` and `A_9` -/

private lemma linIndep_deg5 {c₁ c₂ : ZMod 2}
    (h : c₁ • Sq 5 + c₂ • (Sq 4 * Sq 1) = 0) : c₁ = 0 ∧ c₂ = 0 := by
  classical
  let I₁ : AdmissibleSeq 5 := ⟨[5], by simp [IsAdmissible], by simp⟩
  let I₂ : AdmissibleSeq 5 := ⟨[4, 1], by simp [IsAdmissible], by simp⟩
  have hne : I₁ ≠ I₂ := fun e => absurd (congrArg Subtype.val e) (by decide)
  let s : Finset (AdmissibleSeq 5) := {I₁, I₂}
  let g : AdmissibleSeq 5 → ZMod 2 := fun I => if I = I₁ then c₁ else if I = I₂ then c₂ else 0
  have hsum : ∑ I ∈ s, g I •
      (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece 5) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finset_sum]
    simp only [s, Finset.sum_pair hne, SetLike.val_smul, g, if_pos rfl, if_neg hne.symm,
      I₁, I₂, sqMonomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact h
  have hall := linearIndependent_iff'.mp (steenrod_admissible_linearIndependent 5) s g hsum
  exact ⟨by simpa [g] using hall I₁ (by simp [s]),
         by simpa [g, hne.symm] using hall I₂ (by simp [s])⟩

private lemma linIndep_deg9 {c₁ c₂ c₃ c₄ c₅ : ZMod 2}
    (h : c₁ • Sq 9 + c₂ • (Sq 8 * Sq 1) + c₃ • (Sq 7 * Sq 2) +
         c₄ • (Sq 6 * (Sq 2 * Sq 1)) + c₅ • (Sq 6 * Sq 3) = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  classical
  let I₁ : AdmissibleSeq 9 := ⟨[9], by simp [IsAdmissible], by simp⟩
  let I₂ : AdmissibleSeq 9 := ⟨[8, 1], by simp [IsAdmissible], by simp⟩
  let I₃ : AdmissibleSeq 9 := ⟨[7, 2], by simp [IsAdmissible], by simp⟩
  let I₄ : AdmissibleSeq 9 := ⟨[6, 2, 1], by simp [IsAdmissible], by simp⟩
  let I₅ : AdmissibleSeq 9 := ⟨[6, 3], by simp [IsAdmissible], by simp⟩
  let s : Finset (AdmissibleSeq 9) := {I₁, I₂, I₃, I₄, I₅}
  let g : AdmissibleSeq 9 → ZMod 2 := fun I =>
    if I = I₁ then c₁ else if I = I₂ then c₂ else if I = I₃ then c₃
    else if I = I₄ then c₄ else if I = I₅ then c₅ else 0
  have h12 : I₁ ≠ I₂ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h13 : I₁ ≠ I₃ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h14 : I₁ ≠ I₄ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h15 : I₁ ≠ I₅ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h23 : I₂ ≠ I₃ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h24 : I₂ ≠ I₄ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h25 : I₂ ≠ I₅ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h34 : I₃ ≠ I₄ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h35 : I₃ ≠ I₅ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have h45 : I₄ ≠ I₅ := fun e => absurd (congrArg Subtype.val e) (by decide)
  have hsum : ∑ I ∈ s, g I •
      (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece 9) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finset_sum]
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, or_self, not_false_eq_true,
      SetLike.val_smul, g, if_pos rfl,
      if_neg h12.symm, if_neg h13.symm, if_neg h14.symm, if_neg h15.symm,
      if_neg h23.symm, if_neg h24.symm, if_neg h25.symm,
      if_neg h34.symm, if_neg h35.symm, if_neg h45.symm,
      I₁, I₂, I₃, I₄, I₅, sqMonomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    rw [← add_assoc, ← add_assoc, ← add_assoc]; exact h
  have hall := linearIndependent_iff'.mp (steenrod_admissible_linearIndependent 9) s g hsum
  exact ⟨by simpa [g] using hall I₁ (by simp [s]),
         by simpa [g, h12.symm] using hall I₂ (by simp [s]),
         by simpa [g, h13.symm, h23.symm] using hall I₃ (by simp [s]),
         by simpa [g, h14.symm, h24.symm, h34.symm] using hall I₄ (by simp [s]),
         by simpa [g, h15.symm, h25.symm, h35.symm, h45.symm] using hall I₅ (by simp [s])⟩

/-! ### Cycle equation extraction for `StdCycle` -/

private lemma d1Free_stdCycle_eq {S : SteenrodSquareOperations} {α : SteenrodAction S} {k : ℕ}
    (d : StdCycle S α k) :
    ∑ r ∈ Finset.range (k + 1), d.z r * Sq (2 ^ r) = 0 := by
  classical
  have hd1 := d.hz.1
  unfold d1Free at hd1
  simp only [Finsupp.lsum_apply, LinearMap.coe_mk, AddHom.coe_mk] at hd1
  rw [Finsupp.sum] at hd1
  have hsub : d.z.support ⊆ Finset.range (k + 1) := by
    intro r hr; rw [Finset.mem_range]; by_contra hge
    exact Finsupp.mem_support_iff.mp hr (d.hcut r (by rw [d.hJk]; omega))
  rw [← Finset.sum_subset hsub]
  · exact hd1
  · intro r _ hr; rw [Finsupp.not_mem_support_iff.mp hr, zero_mul]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h' := congrArg (· + y) h
  simpa only [add_assoc, zmod2_add_self, add_zero, zero_add] using h'

/-- Classification of any `d₂ : StdCycle S α 2`. -/
theorem classify_d2 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₂ : StdCycle S α 2) :
    ∃ c₀ c₁ : ZMod 2,
      d₂.z 0 = Sq 4 + c₀ • (Sq 3 * Sq 1) ∧
      d₂.z 1 = Sq 2 * Sq 1 + c₁ • Sq 3 ∧
      d₂.z 2 = Sq 1 := by
  have hN : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have h2 : d₂.z 2 = Sq 1 := d₂.hstd
  obtain ⟨a₀, a₁, ha⟩ := span_deg4 (by have := (d₂.hN 0).2; rw [hN] at this; simpa using this)
  obtain ⟨b₀, b₁, hb⟩ := span_deg3 (by have := (d₂.hN 1).2; rw [hN] at this; simpa using this)
  have hcyc := d1Free_stdCycle_eq d₂
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, Nat.reducePow, ha, hb, h2] at hcyc
  have hnorm : (b₁ + 1) • Sq 5 + (a₀ + b₁) • (Sq 4 * Sq 1) = 0 := by
    have hcyc' : (b₁ + 1) • Sq 5 + (a₀ + b₁) • (Sq 4 * Sq 1) =
        (a₀ • Sq 4 + a₁ • (Sq 3 * Sq 1)) * Sq 1 +
        (b₀ • Sq 3 + b₁ • (Sq 2 * Sq 1)) * Sq 2 + Sq 1 * Sq 4 := by
      steenrod_norm
    rw [hcyc', hcyc]
  obtain ⟨hb1, ha0⟩ := linIndep_deg5 hnorm
  have hb1_eq : b₁ = 1 := zmod2_eq_of_add_eq_zero hb1
  have ha0_eq : a₀ = 1 := by rw [hb1_eq] at ha0; exact zmod2_eq_of_add_eq_zero ha0
  exact ⟨a₁, b₀, by rw [ha, ha0_eq, one_smul], by rw [hb, hb1_eq, one_smul, add_comm], h2⟩

/-- Classification of any `d₃ : StdCycle S α 3`. -/
theorem classify_d3 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d₃ : StdCycle S α 3) :
    ∃ e₀ e₁ e₂ e₃ e₄ : ZMod 2,
      d₃.z 0 = (Sq 6 * Sq 2 + Sq 8) +
        e₀ • (Sq 5 * (Sq 2 * Sq 1)) + e₁ • (Sq 7 * Sq 1) + e₃ • (Sq 6 * Sq 2) ∧
      d₃.z 1 = (Sq 4 * (Sq 2 * Sq 1) + Sq 7) +
        e₂ • (Sq 5 * Sq 2) + e₃ • (Sq 4 * (Sq 2 * Sq 1)) + e₄ • Sq 7 ∧
      d₃.z 2 = e₃ • (Sq 4 * Sq 1) + e₄ • Sq 5 ∧
      d₃.z 3 = Sq 1 := by
  have hN : d₃.N = 9 := by rw [d₃.hNk]; norm_num
  have h3 : d₃.z 3 = Sq 1 := d₃.hstd
  obtain ⟨a₀, a₁, a₂, a₃, ha⟩ := span_deg8 (by have := (d₃.hN 0).2; rw [hN] at this; simpa using this)
  obtain ⟨b₀, b₁, b₂, b₃, hb⟩ := span_deg7 (by have := (d₃.hN 1).2; rw [hN] at this; simpa using this)
  obtain ⟨c₀, c₁, hc⟩ := span_deg5 (by have := (d₃.hN 2).2; rw [hN] at this; simpa using this)
  have hcyc := d1Free_stdCycle_eq d₃
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, Nat.reducePow, ha, hb, hc, h3] at hcyc
  have hnorm :
      (b₃ + c₁ + 1) • Sq 9 + (a₀ + b₃ + c₁) • (Sq 8 * Sq 1) +
      (b₀ + b₃ + c₀ + c₁) • (Sq 7 * Sq 2) + (a₂ + b₃) • (Sq 6 * (Sq 2 * Sq 1)) +
      b₁ • (Sq 6 * Sq 3) = 0 := by
    have hcyc' :
        (b₃ + c₁ + 1) • Sq 9 + (a₀ + b₃ + c₁) • (Sq 8 * Sq 1) +
        (b₀ + b₃ + c₀ + c₁) • (Sq 7 * Sq 2) + (a₂ + b₃) • (Sq 6 * (Sq 2 * Sq 1)) +
        b₁ • (Sq 6 * Sq 3) =
        (a₀ • Sq 8 + a₁ • (Sq 7 * Sq 1) + a₂ • (Sq 6 * Sq 2) + a₃ • (Sq 5 * (Sq 2 * Sq 1))) * Sq 1 +
        (b₀ • Sq 7 + b₁ • (Sq 6 * Sq 1) + b₂ • (Sq 5 * Sq 2) + b₃ • (Sq 4 * (Sq 2 * Sq 1))) * Sq 2 +
        (c₀ • Sq 5 + c₁ • (Sq 4 * Sq 1)) * Sq 4 + Sq 1 * Sq 8 := by
      steenrod_norm
    rw [hcyc', hcyc]
  obtain ⟨h9, h81, h72, h621, h63⟩ := linIndep_deg9 hnorm
  have hb3 : b₃ = c₁ + 1 := zmod2_eq_of_add_eq_zero (by simpa only [add_assoc] using h9)
  have ha0 : a₀ = 1 := by
    apply zmod2_eq_of_add_eq_zero
    have h1 : a₀ + (c₁ + 1) + c₁ = a₀ + 1 + (c₁ + c₁) := by ring
    rw [hb3, h1, zmod2_add_self, add_zero] at h81
    exact h81
  have ha2 : a₂ = c₁ + 1 := by rw [hb3] at h621; exact zmod2_eq_of_add_eq_zero h621
  have hb0 : b₀ = c₀ + 1 := by
    apply zmod2_eq_of_add_eq_zero
    have h1 : b₀ + (c₁ + 1) + c₀ + c₁ = b₀ + (c₀ + 1) + (c₁ + c₁) := by ring
    rw [hb3, h1, zmod2_add_self, add_zero] at h72
    exact h72
  refine ⟨a₃, a₁, b₂, c₁, c₀, ?_, ?_, ?_, h3⟩
  · rw [ha, ha0, ha2]; module
  · rw [hb, hb0, h63, hb3]; module
  · rw [hc]; module

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.KernelClass
