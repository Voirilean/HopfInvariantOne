import HopfInvariantOne.Specs.SteenrodAlgebra

/-!
# Admissible monomials span the degree pieces of the mod 2 Steenrod algebra (`M1B`)

J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Ann. of Math. (2) **72**
(1960), 20–104, §1.2 (pp. 21–22) uses the Serre–Cartan admissible monomials `Sq^I`
(`i_k ≥ 2 i_{k+1}`, all `i_k > 0`) as a system of generators of the mod 2 Steenrod algebra `A`
(cf. Milnor [25]).  This file proves the *spanning* half of that statement: for every `n`,
the admissible monomials with `∑ I = n` span the degree piece `A_n = steenrodDegreePiece n`.

## Proof outline

1. `sqMonomial_append`, `sqMonomial_pair`: monomials multiply along concatenation of indices.
2. `sqMonomial_adem_rewrite`: if `0 < a < 2b`, then inside a monomial the inadmissible pair
   `Sq^a Sq^b` can be replaced by the right hand side of the Adem relation `sq_adem`.
3. `wsum I = ∑_k (k+1) * I[k]` and `meas I = wsum I + I.length` form a complexity measure on
   index sequences of fixed total degree which
   * strictly decreases when a zero entry is deleted (`meas_lt_of_zero`), and
   * strictly decreases when an inadmissible pair is rewritten by the Adem relation
     (`meas_lt_of_adem`): the pair `(a, b)` is replaced by `(a + b - c, c)` with
     `c ≤ a/2 < b`, and the weighted sum changes by `c - b < 0`.
4. By induction on the bound `meas I < m`, every monomial `Sq^I` is a `ℤ₂`-combination of
   admissible monomials of the same total degree (`sqMonomial_mem_admissible_span`).
5. `steenrodDegreePiece n` is spanned by the monomials of degree `n`, hence is contained in the
   span `admissibleSet n` of the admissible ones; the two spans agree, and the statement about
   the span *inside* `steenrodDegreePiece n` follows by mapping along the injective subtype map.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan

open HopfInvariantOne.Specs.SteenrodAlgebra

/-! ### Monomials -/

theorem sqMonomial_append (I J : List ℕ) : sqMonomial (I ++ J) = sqMonomial I * sqMonomial J := by
  simp [sqMonomial, List.map_append, List.prod_append]

theorem sqMonomial_singleton (x : ℕ) : sqMonomial [x] = Specs.SteenrodAlgebra.sq x := by
  simp [sqMonomial]

theorem sqMonomial_pair (x y : ℕ) :
    sqMonomial [x, y] = Specs.SteenrodAlgebra.sq x * Specs.SteenrodAlgebra.sq y := by
  simp [sqMonomial]

theorem sqMonomial_cons_cons (x y : ℕ) (L R : List ℕ) :
    sqMonomial (L ++ [x, y] ++ R) =
      sqMonomial L * (Specs.SteenrodAlgebra.sq x * Specs.SteenrodAlgebra.sq y) * sqMonomial R := by
  simp only [sqMonomial_append, sqMonomial_pair, mul_assoc]

theorem sqMonomial_insert_zero (L R : List ℕ) :
    sqMonomial (L ++ [0] ++ R) = sqMonomial (L ++ R) := by
  rw [sqMonomial_append, sqMonomial_append, sqMonomial_singleton, sq_zero, mul_one]
  exact (sqMonomial_append L R).symm

/-- Multiplication by fixed elements on both sides commutes with scalar multiples. -/
private theorem mul_smul_mul (X : SteenrodAlgebra) (c : ZMod 2) (Z Y : SteenrodAlgebra) :
    X * (c • Z) * Y = c • (X * Z * Y) := by
  have h1 : X * (c • Z) = c • (X * Z) := by
    simp only [Algebra.smul_def]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
  rw [h1]
  simp only [Algebra.smul_def, mul_assoc]

/-- Adem rewriting of a monomial: an inadmissible pair `Sq^a Sq^b` (`0 < a < 2b`) sitting inside
a monomial `Sq^{L} Sq^a Sq^b Sq^{R}` can be replaced by the right hand side of `sq_adem`. -/
theorem sqMonomial_adem_rewrite (L : List ℕ) (a b : ℕ) (R : List ℕ) (ha : 0 < a)
    (hab : a < 2 * b) :
    sqMonomial (L ++ [a, b] ++ R) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
          sqMonomial (L ++ [a + b - c, c] ++ R)) := by
  rw [sqMonomial_cons_cons, sq_adem ha hab, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sqMonomial_cons_cons, mul_smul_mul]

/-! ### A complexity measure on index sequences -/

/-- Weighted sum `wsum I = ∑_{k} (k+1) * I[k]`. -/
def wsum : List ℕ → ℕ
  | [] => 0
  | a :: t => a + wsum t + t.sum

theorem wsum_append (I J : List ℕ) : wsum (I ++ J) = wsum I + wsum J + I.length * J.sum := by
  induction I with
  | nil => simp [wsum]
  | cons a t ih =>
    simp only [List.cons_append, wsum, List.sum_append, List.length_cons, ih]
    ring

theorem wsum_pair (a b : ℕ) : wsum [a, b] = a + b + b := by
  simp [wsum]

/-- Total complexity of an index sequence: weighted sum plus length. -/
def meas (I : List ℕ) : ℕ := wsum I + I.length

theorem wsum_insert_zero (L R : List ℕ) :
    wsum (L ++ [0] ++ R) = wsum (L ++ R) + R.sum := by
  simp only [wsum_append, wsum, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.sum_append, one_mul, zero_add, add_zero]
  ring

theorem meas_lt_of_zero (L R : List ℕ) : meas (L ++ R) < meas (L ++ [0] ++ R) := by
  simp only [meas, wsum_insert_zero, List.length_append, List.length_cons, List.length_nil]
  omega

theorem wsum_adem_step : ∀ (L : List ℕ) (a b d c : ℕ) (R : List ℕ), a + b = d + c →
    wsum (L ++ [d, c] ++ R) + b = wsum (L ++ [a, b] ++ R) + c := by
  intro L
  induction L with
  | nil =>
    intro a b d c R h
    simp only [List.nil_append, wsum_append, wsum_pair, List.length_nil, List.length_cons,
      List.sum_append, List.sum_cons, List.sum_nil]
    omega
  | cons x t ih =>
    intro a b d c R h
    have hih := ih a b d c R h
    simp only [List.cons_append, wsum, List.sum_append, List.sum_cons]
    omega

theorem meas_lt_of_adem (L : List ℕ) (a b d c : ℕ) (R : List ℕ) (hcb : c < b)
    (h : a + b = d + c) : meas (L ++ [d, c] ++ R) < meas (L ++ [a, b] ++ R) := by
  have hw := wsum_adem_step L a b d c R h
  simp only [meas, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ### Structural lemmas on index sequences -/

theorem exists_zero_split {I : List ℕ} (h : ∃ x ∈ I, x = 0) : ∃ L R, I = L ++ [0] ++ R := by
  induction I with
  | nil =>
    obtain ⟨x, hx, hx0⟩ := h
    simp at hx
  | cons a t ih =>
    by_cases ha : a = 0
    · exact ⟨[], t, by simp [ha]⟩
    · have h' : ∃ x ∈ t, x = 0 := by
        obtain ⟨x, hx, hx0⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hx0 ha
        · exact ⟨x, hx', hx0⟩
      obtain ⟨L, R, hR⟩ := ih h'
      exact ⟨a :: L, R, by simp [hR]⟩

theorem exists_inadmissible_pair : ∀ (I : List ℕ), (∀ x ∈ I, 0 < x) → ¬ IsAdmissible I →
    ∃ L a b R, I = L ++ [a, b] ++ R ∧ 0 < a ∧ a < 2 * b := by
  intro I
  induction I with
  | nil =>
    intro _ h
    simp [IsAdmissible] at h
  | cons a t ih =>
    intro hpos h
    cases t with
    | nil =>
      have ha : 0 < a := hpos a (List.mem_cons_self a [])
      simp [IsAdmissible, ha] at h
    | cons b u =>
      by_cases hab : 2 * b ≤ a
      · have hrec : ¬ IsAdmissible (b :: u) := by
          intro hrec
          simp only [IsAdmissible] at h
          exact h ⟨hab, hrec⟩
        obtain ⟨L, a', b', R, hR, ha', hlt⟩ :=
          ih (fun x hx => hpos x (List.mem_cons_of_mem a hx)) hrec
        exact ⟨a :: L, a', b', R, by simp [hR], ha', hlt⟩
      · exact ⟨[], a, b, u, rfl, hpos a (List.mem_cons_self a (b :: u)), by omega⟩

/-! ### Admissible sequences span -/

/-- The set of admissible monomials of degree `n`. -/
def admissibleSet (n : ℕ) : Set SteenrodAlgebra :=
  Set.range (fun I : AdmissibleSeq n => sqMonomial I.1)

theorem sqMonomial_mem_admissibleSet {n : ℕ} (I : AdmissibleSeq n) :
    sqMonomial I.1 ∈ admissibleSet n :=
  ⟨I, rfl⟩

/-- Every monomial of degree `n` is a `ℤ₂`-combination of admissible monomials of degree `n`
(Adams 1960, §1.2, pp. 21–22). -/
theorem sqMonomial_mem_admissible_span (n : ℕ) : ∀ (m : ℕ) (I : List ℕ), meas I < m → I.sum = n →
    sqMonomial I ∈ Submodule.span (ZMod 2) (admissibleSet n) := by
  intro m
  induction m with
  | zero =>
    intro I hm
    exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
    intro I hm hsum
    by_cases hadm : IsAdmissible I
    · exact Submodule.subset_span (sqMonomial_mem_admissibleSet ⟨I, hadm, hsum⟩)
    by_cases hzero : ∃ x ∈ I, x = 0
    · obtain ⟨L, R, rfl⟩ := exists_zero_split hzero
      rw [sqMonomial_insert_zero]
      have h2 : (L ++ R).sum = n := by
        have h3 : (L ++ [0] ++ R).sum = (L ++ R).sum := by simp
        rw [← h3]
        exact hsum
      have h0 := meas_lt_of_zero L R
      exact ih (L ++ R) (by omega) h2
    · push_neg at hzero
      have hpos : ∀ x ∈ I, 0 < x := fun x hx => Nat.pos_of_ne_zero (hzero x hx)
      obtain ⟨L, a, b, R, rfl, ha, hab⟩ := exists_inadmissible_pair I hpos hadm
      rw [sqMonomial_adem_rewrite L a b R ha hab]
      apply Submodule.sum_mem
      intro c hc
      rw [Finset.mem_range] at hc
      refine Submodule.smul_mem _ _ ?_
      have hcb : c < b := by omega
      have hle : c ≤ a + b := by omega
      have h2 : (L ++ [a + b - c, c] ++ R).sum = n := by
        have h3 : (L ++ [a + b - c, c] ++ R).sum = (L ++ [a, b] ++ R).sum := by
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          omega
        rw [h3]
        exact hsum
      have h0 := meas_lt_of_adem L a b (a + b - c) c R hcb (by omega)
      exact ih (L ++ [a + b - c, c] ++ R) (by omega) h2

/-! ### The spanning theorem -/

theorem admissibleSet_le_steenrodDegreePiece (n : ℕ) :
    Submodule.span (ZMod 2) (admissibleSet n) ≤ steenrodDegreePiece n := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨I, rfl⟩
  have hmem := sqMonomial_mem_degreePiece I.1
  rwa [I.2.2] at hmem

theorem steenrodDegreePiece_le_admissibleSet (n : ℕ) :
    steenrodDegreePiece n ≤ Submodule.span (ZMod 2) (admissibleSet n) := by
  unfold steenrodDegreePiece
  refine Submodule.span_le.2 ?_
  rintro x ⟨I, hsum, rfl⟩
  exact sqMonomial_mem_admissible_span n (meas I + 1) I (by omega) hsum

theorem admissibleSet_image (n : ℕ) :
    admissibleSet n ⊆ (steenrodDegreePiece n).subtype ''
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) := by
  rintro x ⟨I, rfl⟩
  exact ⟨_, ⟨I, rfl⟩, rfl⟩

private theorem map_subtype_inj {p : Submodule (ZMod 2) SteenrodAlgebra}
    {q₁ q₂ : Submodule (ZMod 2) (↥p)}
    (h : Submodule.map p.subtype q₁ = Submodule.map p.subtype q₂) : q₁ = q₂ := by
  have key2 : ∀ (q : Submodule (ZMod 2) (↥p)) (x : ↥p),
      p.subtype x ∈ Submodule.map p.subtype q → x ∈ q := by
    intro q x hx
    simp only [Submodule.mem_map] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rwa [Subtype.eq hxy] at hy
  ext x
  constructor
  · intro hx
    refine key2 q₂ x ?_
    rw [← h]
    exact Submodule.mem_map_of_mem hx
  · intro hx
    refine key2 q₁ x ?_
    rw [h]
    exact Submodule.mem_map_of_mem hx

/-- **Serre–Cartan spanning theorem** (Adams 1960, §1.2, pp. 21–22): the admissible monomials
`Sq^I` with `∑ I = n` span the degree piece `A_n`. -/
theorem steenrod_admissible_span (n : ℕ) :
    Submodule.span (ZMod 2)
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) = ⊤ := by
  have h1 : Submodule.map (steenrodDegreePiece n).subtype
      (Submodule.span (ZMod 2) (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n)))) =
      steenrodDegreePiece n := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro x ⟨y, _, rfl⟩
      exact y.2
    · refine le_trans (steenrodDegreePiece_le_admissibleSet n) (Submodule.span_mono ?_)
      exact admissibleSet_image n
  exact map_subtype_inj (p := steenrodDegreePiece n)
    (by rw [h1, Submodule.map_subtype_top (steenrodDegreePiece n)])

end HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan
