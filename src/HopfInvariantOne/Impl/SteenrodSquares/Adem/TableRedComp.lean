import HopfInvariantOne.Impl.SteenrodSquares.Adem.TableReduction

/-!
# Table Reduction of `barComp22 r s t (tildeX r) (tildeX s) (tildeX t)`

Proves the operadic compatibility identity needed for BMM 2021 §4.4:
`tableRed (r + s + t) (barComp22 r s t (tildeX r) (tildeX s) (tildeX t)) = surjComp22 r s t`,
where `surjComp22 r s t` is the explicit surjection-operad composition of the
alternating words `altWord 0 1 (s + 2)` and `altWord 2 3 (t + 2)` into the
`(r + 2)`-block alternating template.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators

/-! ### Part 0: Two tiny local helpers (avoiding modifying `TableReduction.lean`) -/

private lemma nodup_permRow' (σ : Equiv.Perm (Fin 4)) (rem : Finset (Fin 4)) :
    (permRow σ rem).Nodup := by
  unfold permRow
  apply List.Nodup.filter
  have h0123 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  exact h0123.map σ.injective

private lemma surjProjRem_prependRaw_surjProjRem' (rem rem' : Finset (Fin 4))
    (p : List (Fin 4)) (c : SurjChain)
    (hrem : ∀ u ∈ c.support, ∀ x ∈ rem', x ∈ u) :
    surjProjRem rem (prependRaw p (surjProjRem rem' c)) =
      surjProjRem rem (prependRaw p c) := by
  rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hsc : Finsupp.single w (c w) = (c w) • Finsupp.single w (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  rw [surjProjRem_single]
  by_cases hg : IsGoodFor rem' w
  · rw [if_pos hg]
  · rw [if_neg hg, LinearMap.map_zero, LinearMap.map_zero, prependRaw_single, surjProjRem_single]
    have hnot : ¬ IsGoodFor rem (p ++ w) := by
      rintro ⟨_, hadj⟩
      apply hg
      refine ⟨hrem w hw, fun i hi => ?_⟩
      have hlen : (p.length + i) + 1 < (p ++ w).length := by rw [List.length_append]; omega
      have hne := hadj (p.length + i) hlen
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hne
      have hidx : p.length + i + 1 - p.length = i + 1 := by omega
      simpa [Nat.add_sub_cancel_left, hidx] using hne
    rw [if_neg hnot]

/-! ### Part 1: Alternating words, overlapping splits, and `surjComp22` -/

/-- Alternating word of length `k` starting with `a`, then `b`, then `a`, etc. -/
def altWord (a b : Fin 4) : ℕ → List (Fin 4)
  | 0 => []
  | k + 1 => a :: altWord b a k

lemma altWord_length (a b : Fin 4) (k : ℕ) : (altWord a b k).length = k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [altWord, ih]

lemma altWord_ne_nil (a b : Fin 4) (k : ℕ) : altWord a b (k + 1) ≠ [] := by
  simp [altWord]

lemma noAdjEq_altWord {a b : Fin 4} (hab : a ≠ b) (k : ℕ) : NoAdjEq (altWord a b k) := by
  induction k generalizing a b with
  | zero => intro i hi; simp [altWord] at hi
  | succ k ih =>
    cases k with
    | zero => intro i hi; simp [altWord] at hi
    | succ k' =>
      intro i hi
      cases i with
      | zero => simpa [altWord] using hab
      | succ i' =>
        have hi' : i' + 1 < (altWord b a (k' + 1)).length := by simpa [altWord] using hi
        exact ih hab.symm i' hi'

lemma mem_altWord_fst (a b : Fin 4) (k : ℕ) : a ∈ altWord a b (k + 1) := by
  simp [altWord]

lemma mem_altWord_snd (a b : Fin 4) (k : ℕ) : b ∈ altWord a b (k + 2) := by
  simp [altWord]

lemma mem_altWord_subset (a b : Fin 4) (k : ℕ) {x : Fin 4} (hx : x ∈ altWord a b k) :
    x = a ∨ x = b := by
  induction k generalizing a b with
  | zero => simp [altWord] at hx
  | succ k ih =>
    simp only [altWord, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact (ih b a hx).symm

/-- All ways to split a nonempty word `w` into `m + 1` nonempty overlapping pieces
(each adjacent pair sharing its boundary letter). -/
def surjSplits : ℕ → List (Fin 4) → List (List (List (Fin 4)))
  | _, [] => []
  | 0, w => [[w]]
  | m + 1, [a] => (surjSplits m [a]).map (fun sp => [a] :: sp)
  | m + 1, a :: b :: rest =>
      (surjSplits m (a :: b :: rest)).map (fun sp => [a] :: sp) ++
      (surjSplits (m + 1) (b :: rest)).map (fun sp =>
        match sp with
        | [] => []
        | p :: ps => (a :: p) :: ps)

lemma surjSplits_singleton (m : ℕ) (a : Fin 4) :
    surjSplits m [a] = [List.replicate (m + 1) [a]] := by
  induction m with
  | zero => simp [surjSplits]
  | succ m ih => simp [surjSplits, ih, List.replicate_succ]

/-- Interleave two lists of block pieces, starting with the first list if `b0 = false`
or the second list if `b0 = true`. -/
def interleave : Bool → List (List (Fin 4)) → List (List (Fin 4)) → List (Fin 4)
  | false, [], _ => []
  | false, p :: ps, qs => p ++ interleave true ps qs
  | true, _, [] => []
  | true, ps, q :: qs => q ++ interleave false ps qs

/-- Sum of `Finsupp.single w 1` over a list of words `ws`. -/
noncomputable def wordsChain (ws : List (List (Fin 4))) : SurjChain :=
  (ws.map fun w => Finsupp.single w (1 : ZMod 2)).sum

lemma wordsChain_nil : wordsChain [] = 0 := rfl

lemma wordsChain_singleton (w : List (Fin 4)) : wordsChain [w] = Finsupp.single w 1 := by
  simp [wordsChain]

lemma wordsChain_append (ws₁ ws₂ : List (List (Fin 4))) :
    wordsChain (ws₁ ++ ws₂) = wordsChain ws₁ + wordsChain ws₂ := by
  simp [wordsChain, List.map_append, List.sum_append]

lemma prependRaw_wordsChain (p : List (Fin 4)) (ws : List (List (Fin 4))) :
    prependRaw p (wordsChain ws) = wordsChain (ws.map (p ++ ·)) := by
  induction ws with
  | nil => simp [wordsChain]
  | cons w ws ih =>
    simp only [wordsChain, List.map_cons, List.sum_cons, LinearMap.map_add, prependRaw_single]
    rw [show (List.map (fun w => Finsupp.single w (1 : ZMod 2)) ws).sum = wordsChain ws from rfl]
    rw [ih]; simp [wordsChain]

lemma mapWordLinear_wordsChain (σ : Equiv.Perm (Fin 4)) (ws : List (List (Fin 4))) :
    mapWordLinear σ (wordsChain ws) = wordsChain (ws.map (List.map σ)) := by
  induction ws with
  | nil => simp [wordsChain]
  | cons w ws ih =>
    simp only [wordsChain, List.map_cons, List.sum_cons, LinearMap.map_add, mapWordLinear_single]
    rw [show (List.map (fun w => Finsupp.single w (1 : ZMod 2)) ws).sum = wordsChain ws from rfl]
    rw [ih]; simp [wordsChain]

lemma surjProjRem_wordsChain_of_good (rem : Finset (Fin 4)) (ws : List (List (Fin 4)))
    (hgood : ∀ w ∈ ws, IsGoodFor rem w) :
    surjProjRem rem (wordsChain ws) = wordsChain ws := by
  induction ws with
  | nil => simp [wordsChain]
  | cons w ws ih =>
    simp only [wordsChain, List.map_cons, List.sum_cons, LinearMap.map_add, surjProjRem_single]
    rw [if_pos (hgood w (List.mem_cons_self _ _))]
    congr 1
    exact ih fun u hu => hgood u (List.mem_cons_of_mem _ hu)

lemma surjProjRem_prependRaw_wordsChain_eq_zero (rem : Finset (Fin 4)) (p : List (Fin 4))
    (ws : List (List (Fin 4))) (hp : p ≠ [])
    (hhead : ∀ w ∈ ws, w.head? = some (p.getLast hp)) :
    surjProjRem rem (prependRaw p (wordsChain ws)) = 0 := by
  rw [prependRaw_wordsChain]
  induction ws with
  | nil => simp [wordsChain]
  | cons w ws ih =>
    simp only [wordsChain, List.map_cons, List.sum_cons, LinearMap.map_add, surjProjRem_single]
    have hneg : ¬ IsGoodFor rem (p ++ w) := by
      rintro ⟨_, hadj⟩
      have hhd := hhead w (List.mem_cons_self _ _)
      cases w with
      | nil => simp at hhd
      | cons hd u =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        have hpos := List.length_pos_of_ne_nil hp
        have hlen : (p.length - 1) + 1 < (p ++ p.getLast hp :: u).length := by
          rw [List.length_append]; simp; omega
        have hne := hadj (p.length - 1) hlen
        have h1 : (p ++ p.getLast hp :: u)[p.length - 1]'(by omega) = p.getLast hp := by
          rw [List.getElem_append_left (by omega)]
          exact (p.getLast_eq_getElem hp).symm
        have h2 : (p ++ p.getLast hp :: u)[(p.length - 1) + 1]'hlen = p.getLast hp := by
          rw [List.getElem_append_right (by omega)]
          have hsub : (p.length - 1) + 1 - p.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        exact hne (h1.trans h2.symm)
    rw [if_neg hneg, zero_add]
    exact ih fun u hu => hhead u (List.mem_cons_of_mem _ hu)

/-! ### Part 2: `surjCompWords` and `surjCompRem` -/

/-- The A-block (`{0,1}`) letters in `rem`, ordered by bit `b1`. -/
def blockA (rem : Finset (Fin 4)) (b1 : Bool) : List (Fin 4) :=
  (if b1 then [1, 0] else [0, 1]).filter (· ∈ rem)

/-- The B-block (`{2,3}`) letters in `rem`, ordered by bit `b2`. -/
def blockB (rem : Finset (Fin 4)) (b2 : Bool) : List (Fin 4) :=
  (if b2 then [3, 2] else [2, 3]).filter (· ∈ rem)

/-- The permutation `operadMul22` from three parity bits `(b0, b1, b2)`. -/
def mulBits (b0 b1 b2 : Bool) : Equiv.Perm (Fin 4) :=
  (if b2 then Equiv.swap 2 3 else 1) *
  (if b1 then Equiv.swap 0 1 else 1) *
  (if b0 then Equiv.swap 0 2 * Equiv.swap 1 3 else 1)

lemma operadMul22_eq_mulBits (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    operadMul22 σ₀ σ₁ σ₂ = mulBits (perm2Bit σ₀) (perm2Bit σ₁) (perm2Bit σ₂) := rfl

lemma mulBits_map_0123 (b0 b1 b2 : Bool) :
    [mulBits b0 b1 b2 0, mulBits b0 b1 b2 1, mulBits b0 b1 b2 2, mulBits b0 b1 b2 3] =
      if b0 then (if b2 then [3, 2] else [2, 3]) ++ (if b1 then [1, 0] else [0, 1])
      else (if b1 then [1, 0] else [0, 1]) ++ (if b2 then [3, 2] else [2, 3]) := by
  unfold mulBits
  cases b0 <;> cases b1 <;> cases b2 <;> decide

lemma permRow_mulBits (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) :
    permRow (mulBits b0 b1 b2) rem =
      if b0 then blockB rem b2 ++ blockA rem b1 else blockA rem b1 ++ blockB rem b2 := by
  unfold permRow blockA blockB
  rw [mulBits_map_0123]
  cases b0 <;> simp [List.filter_append]

/-- The explicit list of words produced by table reduction of `barComp22` on subset `rem`
with starting parity bits `(b0, b1, b2)` and degrees `(r, s, t)`. -/
def surjCompWords (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ) : List (List (Fin 4)) :=
  let A := blockA rem b1
  let B := blockB rem b2
  match A, B with
  | [], [] => []
  | [], [c] => if r = 0 ∧ s = 0 ∧ t = 0 then [[c]] else []
  | [], [c, d] => if r = 0 ∧ s = 0 then [altWord c d (t + 2)] else []
  | [a], [] => if r = 0 ∧ s = 0 ∧ t = 0 then [[a]] else []
  | [a, b], [] => if r = 0 ∧ t = 0 then [altWord a b (s + 2)] else []
  | _ :: _ :: _ :: _, _ => []
  | _, _ :: _ :: _ :: _ => []
  | a :: as, c :: cs =>
    if (as = [] ∧ 0 < s) ∨ (cs = [] ∧ 0 < t) then []
    else
      let wA := match as with | [] => [a] | b :: _ => altWord a b (s + 2)
      let wB := match cs with | [] => [c] | d :: _ => altWord c d (t + 2)
      let mA' := if b0 then r / 2 else (r + 1) / 2
      let mB' := if b0 then (r + 1) / 2 else r / 2
      (surjSplits mA' wA).flatMap fun spA =>
        (surjSplits mB' wB).map fun spB =>
          interleave b0 spA spB

/-- The surjection chain `surjCompRem` corresponding to `surjCompWords`. -/
noncomputable def surjCompRem (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ) : SurjChain :=
  wordsChain (surjCompWords rem b0 b1 b2 r s t)

/-- The canonical surjection-operad composition `surjComp22 r s t = γ(w₀; w₁, w₂)`. -/
noncomputable def surjComp22 (r s t : ℕ) : SurjChain :=
  surjCompRem Finset.univ false false false r s t

/-! ### Part 3: Structural properties of `surjSplits`, `interleave`, and `surjCompWords` -/

lemma surjSplits_nonempty_pieces (m : ℕ) (w : List (Fin 4)) (hw : w ≠ []) :
    ∀ sp ∈ surjSplits m w, sp.length = m + 1 ∧ ∀ p ∈ sp, p ≠ [] := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil => exact absurd rfl hw
    | cons a as =>
      intro sp hsp
      simp only [surjSplits, List.mem_singleton] at hsp
      subst hsp
      exact ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact List.cons_ne_nil _ _⟩
  | succ m ihm =>
    induction w with
    | nil => exact absurd rfl hw
    | cons a rest ihw =>
      cases rest with
      | nil =>
        intro sp hsp
        simp only [surjSplits, List.mem_map] at hsp
        rcases hsp with ⟨sp', hsp', rfl⟩
        rcases ihm [a] (List.cons_ne_nil _ _) sp' hsp' with ⟨hlen, hne⟩
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil _ _
        · exact hne p hp'
      | cons b rest' =>
        intro sp hsp
        simp only [surjSplits, List.mem_append, List.mem_map] at hsp
        rcases hsp with ⟨sp', hsp', rfl⟩ | ⟨sp', hsp', rfl⟩
        · rcases ihm (a :: b :: rest') (List.cons_ne_nil _ _) sp' hsp' with ⟨hlen, hne⟩
          refine ⟨by simp [hlen], fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.cons_ne_nil _ _
          · exact hne p hp'
        · rcases ihw (List.cons_ne_nil _ _) sp' hsp' with ⟨hlen, hne⟩
          cases sp' with
          | nil => simp at hlen
          | cons p ps =>
            refine ⟨by simpa using hlen, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact List.cons_ne_nil _ _
            · exact hne q (List.mem_cons_of_mem _ hq')

lemma surjSplits_head_piece (m : ℕ) (a : Fin 4) (rest : List (Fin 4)) :
    ∀ sp ∈ surjSplits m (a :: rest), ∃ p ps u, sp = (a :: u) :: ps ∧ p = a :: u := by
  induction m generalizing a rest with
  | zero =>
    intro sp hsp
    simp only [surjSplits, List.mem_singleton] at hsp
    subst hsp
    exact ⟨a :: rest, [], rest, rfl, rfl⟩
  | succ m ihm =>
    induction rest generalizing a with
    | nil =>
      intro sp hsp
      simp only [surjSplits, List.mem_map] at hsp
      rcases hsp with ⟨sp', _, rfl⟩
      exact ⟨[a], sp', [], rfl, rfl⟩
    | cons b rest' ih =>
      intro sp hsp
      simp only [surjSplits, List.mem_append, List.mem_map] at hsp
      rcases hsp with ⟨sp', _, rfl⟩ | ⟨sp', hsp', rfl⟩
      · exact ⟨[a], sp', [], rfl, rfl⟩
      · rcases ih b sp' hsp' with ⟨p, ps, u, rfl, rfl⟩
        exact ⟨a :: b :: u, ps, b :: u, rfl, rfl⟩

lemma surjSplits_pieces_noAdjEq (m : ℕ) (w : List (Fin 4)) (hw : NoAdjEq w) :
    ∀ sp ∈ surjSplits m w, ∀ p ∈ sp, NoAdjEq p := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil => intro sp hsp; simp [surjSplits] at hsp
    | cons a as =>
      intro sp hsp p hp
      simp only [surjSplits, List.mem_singleton] at hsp
      subst hsp
      simp only [List.mem_singleton] at hp
      subst hp; exact hw
  | succ m ihm =>
    induction w with
    | nil => intro sp hsp; simp [surjSplits] at hsp
    | cons a rest ihw =>
      cases rest with
      | nil =>
        intro sp hsp p hp
        simp only [surjSplits, List.mem_map] at hsp
        rcases hsp with ⟨sp', hsp', rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro i hi; simp at hi
        · exact ihm [a] hw sp' hsp' p hp'
      | cons b rest' =>
        have hab : a ≠ b := hw 0 (by simp)
        have hw' : NoAdjEq (b :: rest') := fun i hi => hw (i + 1) (by simpa using hi)
        intro sp hsp p hp
        simp only [surjSplits, List.mem_append, List.mem_map] at hsp
        rcases hsp with ⟨sp', hsp', rfl⟩ | ⟨sp', hsp', rfl⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · intro i hi; simp at hi
          · exact ihm (a :: b :: rest') hw sp' hsp' p hp'
        · rcases surjSplits_head_piece (m + 1) b rest' sp' hsp' with ⟨_, ps, u, rfl, _⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hbu : NoAdjEq (b :: u) := ihw hw' ((b :: u) :: ps) hsp' (b :: u) (List.mem_cons_self _ _)
            intro i hi
            cases i with
            | zero => simpa using hab
            | succ i' => exact hbu i' (by simpa using hi)
          · exact ihw hw' ((b :: u) :: ps) hsp' p (List.mem_cons_of_mem _ hp')

lemma surjSplits_mem_iff (m : ℕ) (w : List (Fin 4)) (hw : w ≠ []) :
    ∀ sp ∈ surjSplits m w, ∀ x : Fin 4, (∃ p ∈ sp, x ∈ p) ↔ x ∈ w := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil => exact absurd rfl hw
    | cons a as =>
      intro sp hsp x
      simp only [surjSplits, List.mem_singleton] at hsp; subst hsp
      simp
  | succ m ihm =>
    induction w with
    | nil => exact absurd rfl hw
    | cons a rest ihw =>
      cases rest with
      | nil =>
        intro sp hsp x
        simp only [surjSplits, List.mem_map] at hsp
        rcases hsp with ⟨sp', hsp', rfl⟩
        have h := ihm [a] (List.cons_ne_nil _ _) sp' hsp' x
        constructor
        · rintro ⟨p, hp, hxp⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hxp
          · exact h.mp ⟨p, hp', hxp⟩
        · intro hx
          exact ⟨[a], List.mem_cons_self _ _, hx⟩
      | cons b rest' =>
        intro sp hsp x
        simp only [surjSplits, List.mem_append, List.mem_map] at hsp
        rcases hsp with ⟨sp', hsp', rfl⟩ | ⟨sp', hsp', rfl⟩
        · have h := ihm (a :: b :: rest') (List.cons_ne_nil _ _) sp' hsp' x
          constructor
          · rintro ⟨p, hp, hxp⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp only [List.mem_singleton] at hxp; subst hxp; exact List.mem_cons_self _ _
            · exact h.mp ⟨p, hp', hxp⟩
          · intro hx
            rcases h.mpr hx with ⟨p, hp, hxp⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        · rcases surjSplits_head_piece (m + 1) b rest' sp' hsp' with ⟨_, ps, u, rfl, _⟩
          have h := ihw (List.cons_ne_nil _ _) ((b :: u) :: ps) hsp' x
          constructor
          · rintro ⟨p, hp, hxp⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · rcases List.mem_cons.mp hxp with rfl | hxp'
              · exact List.mem_cons_self _ _
              · exact List.mem_cons_of_mem _ (h.mp ⟨b :: u, List.mem_cons_self _ _, hxp'⟩)
            · exact List.mem_cons_of_mem _ (h.mp ⟨p, List.mem_cons_of_mem _ hp', hxp⟩)
          · intro hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨x :: b :: u, List.mem_cons_self _ _, List.mem_cons_self _ _⟩
            · rcases h.mpr hx' with ⟨p, hp, hxp⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨a :: b :: u, List.mem_cons_self _ _, List.mem_cons_of_mem _ hxp⟩
              · exact ⟨p, List.mem_cons_of_mem _ hp', hxp⟩

lemma noAdjEq_append {u v : List (Fin 4)} (hu : NoAdjEq u) (hv : NoAdjEq v)
    (hseam : ∀ (hu' : u ≠ []) (hv' : v ≠ []), u.getLast hu' ≠ v.head hv') :
    NoAdjEq (u ++ v) := by
  intro i hi
  by_cases h1 : i + 1 < u.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hu i h1
  · by_cases h2 : i < u.length
    · have hi_eq : i = u.length - 1 := by omega
      have hu' : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hv' : v ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_append] at hi; omega)
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hsub : i + 1 - u.length = 0 := by omega
      simp only [hsub]
      have hl : u[i]'h2 = u.getLast hu' := by
        rw [u.getLast_eq_getElem hu']; congr 1
      have hr : v[0]'(by rw [List.length_append] at hi; omega) = v.head hv' := by
        cases v with | nil => exact absurd rfl hv' | cons _ _ => rfl
      rw [hl, hr]
      exact hseam hu' hv'
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - u.length = (i - u.length) + 1 := by omega
      have hv_lt : (i - u.length) + 1 < v.length := by rw [List.length_append] at hi; omega
      simpa only [hsub] using hv (i - u.length) hv_lt

lemma interleave_noAdjEq' : ∀ (b0 : Bool) (spA spB : List (List (Fin 4))),
    (∀ p ∈ spA, p ≠ [] ∧ NoAdjEq p ∧ ∀ x ∈ p, x.1 < 2) →
    (∀ q ∈ spB, q ≠ [] ∧ NoAdjEq q ∧ ∀ x ∈ q, 2 ≤ x.1) →
    NoAdjEq (interleave b0 spA spB)
  | false, [], _, _, _ => fun _ hi => by simp [interleave] at hi
  | true, _, [], _, _ => fun _ hi => by simp [interleave] at hi
  | false, p :: ps, qs, hA, hB => by
    simp only [interleave]
    have hp := hA p (List.mem_cons_self _ _)
    have hrest := interleave_noAdjEq' true ps qs
      (fun p' hp' => hA p' (List.mem_cons_of_mem _ hp')) hB
    refine noAdjEq_append hp.2.1 hrest fun hpne hqne => ?_
    have hlast : (p.getLast hpne).1 < 2 := hp.2.2 _ (List.getLast_mem hpne)
    cases qs with
    | nil => simp [interleave] at hqne
    | cons q qs' =>
      have hq := hB q (List.mem_cons_self _ _)
      cases q with
      | nil => exact absurd rfl hq.1
      | cons c cs =>
        have hhead : 2 ≤ ((interleave true ps ((c :: cs) :: qs')).head hqne).1 := by
          simp only [interleave, List.cons_append, List.head_cons]
          exact hq.2.2 c (List.mem_cons_self _ _)
        intro heq; omega
  | true, ps, q :: qs, hA, hB => by
    simp only [interleave]
    have hq := hB q (List.mem_cons_self _ _)
    have hrest := interleave_noAdjEq' false ps qs
      hA (fun q' hq' => hB q' (List.mem_cons_of_mem _ hq'))
    refine noAdjEq_append hq.2.1 hrest fun hqne hpne => ?_
    have hlast : 2 ≤ (q.getLast hqne).1 := hq.2.2 _ (List.getLast_mem hqne)
    cases ps with
    | nil => simp [interleave] at hpne
    | cons p ps' =>
      have hp := hA p (List.mem_cons_self _ _)
      cases p with
      | nil => exact absurd rfl hp.1
      | cons a as =>
        have hhead : ((interleave false ((a :: as) :: ps') qs).head hpne).1 < 2 := by
          simp only [interleave, List.cons_append, List.head_cons]
          exact hp.2.2 a (List.mem_cons_self _ _)
        intro heq; omega

lemma mem_interleave_of_lengths : ∀ (b0 : Bool) (spA spB : List (List (Fin 4))),
    (if b0 then spA.length ≤ spB.length ∧ spB.length ≤ spA.length + 1
     else spB.length ≤ spA.length ∧ spA.length ≤ spB.length + 1) →
    ∀ x : Fin 4, x ∈ interleave b0 spA spB ↔ (∃ p ∈ spA, x ∈ p) ∨ (∃ q ∈ spB, x ∈ q)
  | false, [], [], _, x => by simp [interleave]
  | false, [], _ :: _, hlen, _ => by simp at hlen
  | false, p :: ps, qs, hlen, x => by
    simp only [interleave, List.mem_append]
    have hlen' : ps.length ≤ qs.length ∧ qs.length ≤ ps.length + 1 := by simp at hlen; omega
    rw [mem_interleave_of_lengths true ps qs hlen' x]
    constructor
    · rintro (hx | ⟨p', hp', hx⟩ | ⟨q', hq', hx⟩)
      · exact Or.inl ⟨p, List.mem_cons_self _ _, hx⟩
      · exact Or.inl ⟨p', List.mem_cons_of_mem _ hp', hx⟩
      · exact Or.inr ⟨q', hq', hx⟩
    · rintro (⟨p', hp', hx⟩ | ⟨q', hq', hx⟩)
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · exact Or.inl hx
        · exact Or.inr (Or.inl ⟨p', hp'', hx⟩)
      · exact Or.inr (Or.inr ⟨q', hq', hx⟩)
  | true, [], [], _, x => by simp [interleave]
  | true, _ :: _, [], hlen, _ => by simp at hlen
  | true, ps, q :: qs, hlen, x => by
    simp only [interleave, List.mem_append]
    have hlen' : qs.length ≤ ps.length ∧ ps.length ≤ qs.length + 1 := by simp at hlen; omega
    rw [mem_interleave_of_lengths false ps qs hlen' x]
    constructor
    · rintro (hx | ⟨p', hp', hx⟩ | ⟨q', hq', hx⟩)
      · exact Or.inr ⟨q, List.mem_cons_self _ _, hx⟩
      · exact Or.inl ⟨p', hp', hx⟩
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', hx⟩
    · rintro (⟨p', hp', hx⟩ | ⟨q', hq', hx⟩)
      · exact Or.inr (Or.inl ⟨p', hp', hx⟩)
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨q', hq'', hx⟩)

lemma blockA_spec (rem : Finset (Fin 4)) (b1 : Bool) :
    (blockA rem b1).length ≤ 2 ∧
    (∀ x ∈ blockA rem b1, x ∈ rem ∧ x.1 < 2) ∧
    (∀ x ∈ rem, x.1 < 2 → x ∈ blockA rem b1) ∧
    (blockA rem b1).Nodup := by
  unfold blockA
  cases b1 <;> refine ⟨?_, ?_, ?_, ?_⟩
  · exact (List.length_filter_le _ _).trans (by decide)
  · intro x hx
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨hx | hx, hrem⟩ <;> (subst hx; exact ⟨hrem, by decide⟩)
  · intro x hx hlt
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, hx⟩; fin_cases x <;> simp_all
  · exact List.Nodup.filter _ (by decide)
  · exact (List.length_filter_le _ _).trans (by decide)
  · intro x hx
    simp only [↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨hx | hx, hrem⟩ <;> (subst hx; exact ⟨hrem, by decide⟩)
  · intro x hx hlt
    simp only [↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, hx⟩; fin_cases x <;> simp_all
  · exact List.Nodup.filter _ (by decide)

lemma blockB_spec (rem : Finset (Fin 4)) (b2 : Bool) :
    (blockB rem b2).length ≤ 2 ∧
    (∀ x ∈ blockB rem b2, x ∈ rem ∧ 2 ≤ x.1) ∧
    (∀ x ∈ rem, 2 ≤ x.1 → x ∈ blockB rem b2) ∧
    (blockB rem b2).Nodup := by
  unfold blockB
  cases b2 <;> refine ⟨?_, ?_, ?_, ?_⟩
  · exact (List.length_filter_le _ _).trans (by decide)
  · intro x hx
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨hx | hx, hrem⟩ <;> (subst hx; exact ⟨hrem, by decide⟩)
  · intro x hx hge
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, hx⟩; fin_cases x <;> simp_all
  · exact List.Nodup.filter _ (by decide)
  · exact (List.length_filter_le _ _).trans (by decide)
  · intro x hx
    simp only [↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨hx | hx, hrem⟩ <;> (subst hx; exact ⟨hrem, by decide⟩)
  · intro x hx hge
    simp only [↓reduceIte, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, hx⟩; fin_cases x <;> simp_all
  · exact List.Nodup.filter _ (by decide)

/-- Every word in `surjCompWords rem b0 b1 b2 r s t` is `IsGoodFor rem`. -/
lemma surjCompWords_good (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ) :
    ∀ w ∈ surjCompWords rem b0 b1 b2 r s t, IsGoodFor rem w := by
  have hA := blockA_spec rem b1
  have hB := blockB_spec rem b2
  unfold surjCompWords
  dsimp only
  generalize hAe : blockA rem b1 = A at hA ⊢
  generalize hBe : blockB rem b2 = B at hB ⊢
  cases A with
  | nil =>
    cases B with
    | nil => intro w hw; simp at hw
    | cons c cs =>
      cases cs with
      | nil =>
        intro w hw; dsimp only at hw; split_ifs at hw with h
        · simp only [List.mem_singleton] at hw; subst hw
          refine ⟨fun x hx => ?_, fun i hi => by simp at hi⟩
          by_cases hlt : x.1 < 2
          · exact absurd (hA.2.2.1 x hx hlt) (by simp)
          · exact hB.2.2.1 x hx (by omega)
        · simp at hw
      | cons d ds =>
        cases ds with
        | nil =>
          intro w hw; dsimp only at hw; split_ifs at hw with h
          · simp only [List.mem_singleton] at hw; subst hw
            have hcd : c ≠ d := by have := hB.2.2.2; simp at this; exact this
            refine ⟨fun x hx => ?_, noAdjEq_altWord hcd (t + 2)⟩
            by_cases hlt : x.1 < 2
            · exact absurd (hA.2.2.1 x hx hlt) (by simp)
            · have hxm := hB.2.2.1 x hx (by omega)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
              rcases hxm with hxe | hxe <;> rw [hxe]
              · exact mem_altWord_fst c d (t + 1)
              · exact mem_altWord_snd c d t
          · simp at hw
        | cons _ _ => intro w hw; simp at hw
  | cons a as =>
    cases as with
    | nil =>
      cases B with
      | nil =>
        intro w hw; dsimp only at hw; split_ifs at hw with h
        · simp only [List.mem_singleton] at hw; subst hw
          refine ⟨fun x hx => ?_, fun i hi => by simp at hi⟩
          by_cases hlt : x.1 < 2
          · exact hA.2.2.1 x hx hlt
          · exact absurd (hB.2.2.1 x hx (by omega)) (by simp)
        · simp at hw
      | cons c cs =>
        cases cs with
        | nil =>
          intro w hw; dsimp only at hw
          by_cases h : ([] : List (Fin 4)) = [] ∧ 0 < s ∨ ([] : List (Fin 4)) = [] ∧ 0 < t
          · rw [if_pos h] at hw; simp at hw
          · rw [if_neg h] at hw
            simp only [List.mem_flatMap, List.mem_map] at hw
            rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
            have hA_ne := surjSplits_nonempty_pieces _ [a] (List.cons_ne_nil _ _) spA hspA
            have hB_ne := surjSplits_nonempty_pieces _ [c] (List.cons_ne_nil _ _) spB hspB
            have hA_na := surjSplits_pieces_noAdjEq _ [a] (fun _ hi => by simp at hi) spA hspA
            have hB_na := surjSplits_pieces_noAdjEq _ [c] (fun _ hi => by simp at hi) spB hspB
            have hA_mem := surjSplits_mem_iff _ [a] (List.cons_ne_nil _ _) spA hspA
            have hB_mem := surjSplits_mem_iff _ [c] (List.cons_ne_nil _ _) spB hspB
            refine ⟨fun x hx => ?_, interleave_noAdjEq' b0 spA spB ?_ ?_⟩
            · rw [mem_interleave_of_lengths b0 spA spB (by cases b0 <;> simp [hA_ne.1, hB_ne.1] <;> omega)]
              by_cases hlt : x.1 < 2
              · exact Or.inl ((hA_mem x).mpr (hA.2.2.1 x hx hlt))
              · exact Or.inr ((hB_mem x).mpr (hB.2.2.1 x hx (by omega)))
            · intro p hp
              refine ⟨hA_ne.2 p hp, hA_na p hp, fun x hxp => ?_⟩
              exact (hA.2.1 x ((hA_mem x).mp ⟨p, hp, hxp⟩)).2
            · intro q hq
              refine ⟨hB_ne.2 q hq, hB_na q hq, fun x hxq => ?_⟩
              exact (hB.2.1 x ((hB_mem x).mp ⟨q, hq, hxq⟩)).2
        | cons d ds =>
          cases ds with
          | nil =>
            intro w hw; dsimp only at hw
            by_cases h : ([] : List (Fin 4)) = [] ∧ 0 < s ∨ [d] = [] ∧ 0 < t
            · rw [if_pos h] at hw; simp at hw
            · rw [if_neg h] at hw
              simp only [List.mem_flatMap, List.mem_map] at hw
              rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
              have hcd : c ≠ d := by have := hB.2.2.2; simp at this; exact this
              have hA_ne := surjSplits_nonempty_pieces _ [a] (List.cons_ne_nil _ _) spA hspA
              have hB_ne := surjSplits_nonempty_pieces _ (altWord c d (t + 2)) (altWord_ne_nil _ _ _) spB hspB
              have hA_na := surjSplits_pieces_noAdjEq _ [a] (fun _ hi => by simp at hi) spA hspA
              have hB_na := surjSplits_pieces_noAdjEq _ (altWord c d (t + 2)) (noAdjEq_altWord hcd _) spB hspB
              have hA_mem := surjSplits_mem_iff _ [a] (List.cons_ne_nil _ _) spA hspA
              have hB_mem := surjSplits_mem_iff _ (altWord c d (t + 2)) (altWord_ne_nil _ _ _) spB hspB
              refine ⟨fun x hx => ?_, interleave_noAdjEq' b0 spA spB ?_ ?_⟩
              · rw [mem_interleave_of_lengths b0 spA spB (by cases b0 <;> simp [hA_ne.1, hB_ne.1] <;> omega)]
                by_cases hlt : x.1 < 2
                · exact Or.inl ((hA_mem x).mpr (hA.2.2.1 x hx hlt))
                · have hxm := hB.2.2.1 x hx (by omega)
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
                  rcases hxm with hxe | hxe <;> rw [hxe]
                  · exact Or.inr ((hB_mem c).mpr (mem_altWord_fst c d (t + 1)))
                  · exact Or.inr ((hB_mem d).mpr (mem_altWord_snd c d t))
              · intro p hp
                refine ⟨hA_ne.2 p hp, hA_na p hp, fun x hxp => ?_⟩
                exact (hA.2.1 x ((hA_mem x).mp ⟨p, hp, hxp⟩)).2
              · intro q hq
                refine ⟨hB_ne.2 q hq, hB_na q hq, fun x hxq => ?_⟩
                rcases mem_altWord_subset c d (t + 2) ((hB_mem x).mp ⟨q, hq, hxq⟩) with hxe | hxe <;> rw [hxe]
                · exact (hB.2.1 c (List.mem_cons_self _ _)).2
                · exact (hB.2.1 d (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).2
          | cons _ _ => intro w hw; simp at hw
    | cons b bs =>
      cases bs with
      | nil =>
        cases B with
        | nil =>
          intro w hw; dsimp only at hw; split_ifs at hw with h
          · simp only [List.mem_singleton] at hw; subst hw
            have hab : a ≠ b := by have := hA.2.2.2; simp at this; exact this
            refine ⟨fun x hx => ?_, noAdjEq_altWord hab (s + 2)⟩
            by_cases hlt : x.1 < 2
            · have hxm := hA.2.2.1 x hx hlt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
              rcases hxm with hxe | hxe <;> rw [hxe]
              · exact mem_altWord_fst a b (s + 1)
              · exact mem_altWord_snd a b s
            · exact absurd (hB.2.2.1 x hx (by omega)) (by simp)
          · simp at hw
        | cons c cs =>
          cases cs with
          | nil =>
            intro w hw; dsimp only at hw
            by_cases h : [b] = [] ∧ 0 < s ∨ ([] : List (Fin 4)) = [] ∧ 0 < t
            · rw [if_pos h] at hw; simp at hw
            · rw [if_neg h] at hw
              simp only [List.mem_flatMap, List.mem_map] at hw
              rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
              have hab : a ≠ b := by have := hA.2.2.2; simp at this; exact this
              have hA_ne := surjSplits_nonempty_pieces _ (altWord a b (s + 2)) (altWord_ne_nil _ _ _) spA hspA
              have hB_ne := surjSplits_nonempty_pieces _ [c] (List.cons_ne_nil _ _) spB hspB
              have hA_na := surjSplits_pieces_noAdjEq _ (altWord a b (s + 2)) (noAdjEq_altWord hab _) spA hspA
              have hB_na := surjSplits_pieces_noAdjEq _ [c] (fun _ hi => by simp at hi) spB hspB
              have hA_mem := surjSplits_mem_iff _ (altWord a b (s + 2)) (altWord_ne_nil _ _ _) spA hspA
              have hB_mem := surjSplits_mem_iff _ [c] (List.cons_ne_nil _ _) spB hspB
              refine ⟨fun x hx => ?_, interleave_noAdjEq' b0 spA spB ?_ ?_⟩
              · rw [mem_interleave_of_lengths b0 spA spB (by cases b0 <;> simp [hA_ne.1, hB_ne.1] <;> omega)]
                by_cases hlt : x.1 < 2
                · have hxm := hA.2.2.1 x hx hlt
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
                  rcases hxm with hxe | hxe <;> rw [hxe]
                  · exact Or.inl ((hA_mem a).mpr (mem_altWord_fst a b (s + 1)))
                  · exact Or.inl ((hA_mem b).mpr (mem_altWord_snd a b s))
                · exact Or.inr ((hB_mem x).mpr (hB.2.2.1 x hx (by omega)))
              · intro p hp
                refine ⟨hA_ne.2 p hp, hA_na p hp, fun x hxp => ?_⟩
                rcases mem_altWord_subset a b (s + 2) ((hA_mem x).mp ⟨p, hp, hxp⟩) with hxe | hxe <;> rw [hxe]
                · exact (hA.2.1 a (List.mem_cons_self _ _)).2
                · exact (hA.2.1 b (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).2
              · intro q hq
                refine ⟨hB_ne.2 q hq, hB_na q hq, fun x hxq => ?_⟩
                exact (hB.2.1 x ((hB_mem x).mp ⟨q, hq, hxq⟩)).2
          | cons d ds =>
            cases ds with
            | nil =>
              intro w hw; dsimp only at hw
              by_cases h : [b] = [] ∧ 0 < s ∨ [d] = [] ∧ 0 < t
              · rw [if_pos h] at hw; simp at hw
              · rw [if_neg h] at hw
                simp only [List.mem_flatMap, List.mem_map] at hw
                rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
                have hab : a ≠ b := by have := hA.2.2.2; simp at this; exact this
                have hcd : c ≠ d := by have := hB.2.2.2; simp at this; exact this
                have hA_ne := surjSplits_nonempty_pieces _ (altWord a b (s + 2)) (altWord_ne_nil _ _ _) spA hspA
                have hB_ne := surjSplits_nonempty_pieces _ (altWord c d (t + 2)) (altWord_ne_nil _ _ _) spB hspB
                have hA_na := surjSplits_pieces_noAdjEq _ (altWord a b (s + 2)) (noAdjEq_altWord hab _) spA hspA
                have hB_na := surjSplits_pieces_noAdjEq _ (altWord c d (t + 2)) (noAdjEq_altWord hcd _) spB hspB
                have hA_mem := surjSplits_mem_iff _ (altWord a b (s + 2)) (altWord_ne_nil _ _ _) spA hspA
                have hB_mem := surjSplits_mem_iff _ (altWord c d (t + 2)) (altWord_ne_nil _ _ _) spB hspB
                refine ⟨fun x hx => ?_, interleave_noAdjEq' b0 spA spB ?_ ?_⟩
                · rw [mem_interleave_of_lengths b0 spA spB (by cases b0 <;> simp [hA_ne.1, hB_ne.1] <;> omega)]
                  by_cases hlt : x.1 < 2
                  · have hxm := hA.2.2.1 x hx hlt
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
                    rcases hxm with hxe | hxe <;> rw [hxe]
                    · exact Or.inl ((hA_mem a).mpr (mem_altWord_fst a b (s + 1)))
                    · exact Or.inl ((hA_mem b).mpr (mem_altWord_snd a b s))
                  · have hxm := hB.2.2.1 x hx (by omega)
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
                    rcases hxm with hxe | hxe <;> rw [hxe]
                    · exact Or.inr ((hB_mem c).mpr (mem_altWord_fst c d (t + 1)))
                    · exact Or.inr ((hB_mem d).mpr (mem_altWord_snd c d t))
                · intro p hp
                  refine ⟨hA_ne.2 p hp, hA_na p hp, fun x hxp => ?_⟩
                  rcases mem_altWord_subset a b (s + 2) ((hA_mem x).mp ⟨p, hp, hxp⟩) with hxe | hxe <;> rw [hxe]
                  · exact (hA.2.1 a (List.mem_cons_self _ _)).2
                  · exact (hA.2.1 b (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).2
                · intro q hq
                  refine ⟨hB_ne.2 q hq, hB_na q hq, fun x hxq => ?_⟩
                  rcases mem_altWord_subset c d (t + 2) ((hB_mem x).mp ⟨q, hq, hxq⟩) with hxe | hxe <;> rw [hxe]
                  · exact (hB.2.1 c (List.mem_cons_self _ _)).2
                  · exact (hB.2.1 d (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).2
            | cons _ _ => intro w hw; simp at hw
      | cons _ _ => intro w hw; simp at hw

/-- Every word in `surjCompWords rem b0 b1 b2 r s t` has the same `head?` as
`permRow (mulBits b0 b1 b2) rem`. -/
lemma surjCompWords_head? (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ)
    (w : List (Fin 4)) (hw : w ∈ surjCompWords rem b0 b1 b2 r s t) :
    w.head? = (permRow (mulBits b0 b1 b2) rem).head? := by
  rw [permRow_mulBits]
  unfold surjCompWords at hw
  dsimp only at hw
  cases hA : blockA rem b1 with
  | nil =>
    cases hB : blockB rem b2 with
    | nil => simp [hA, hB] at hw
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [hA, hB] at hw; split_ifs at hw with h
        · simp only [List.mem_singleton] at hw; subst hw; cases b0 <;> rfl
        · simp at hw
      | cons d ds =>
        cases ds with
        | nil =>
          simp only [hA, hB] at hw; split_ifs at hw with h
          · simp only [List.mem_singleton] at hw; subst hw; cases b0 <;> rfl
          · simp at hw
        | cons _ _ => simp [hA, hB] at hw
  | cons a as =>
    cases as with
    | nil =>
      cases hB : blockB rem b2 with
      | nil =>
        simp only [hA, hB] at hw; split_ifs at hw with h
        · simp only [List.mem_singleton] at hw; subst hw; cases b0 <;> rfl
        · simp at hw
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [hA, hB] at hw
          by_cases h : (0 < s) ∨ (0 < t)
          · simp [h] at hw
          · simp only [true_and, h, ↓reduceIte, List.mem_flatMap, List.mem_map] at hw
            rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
            cases b0
            · rcases surjSplits_head_piece _ a [] spA hspA with ⟨_, ps, u, rfl, _⟩; simp [interleave]
            · rcases surjSplits_head_piece _ c [] spB hspB with ⟨_, qs, u, rfl, _⟩; simp [interleave]
        | cons d ds =>
          cases ds with
          | nil =>
            simp only [hA, hB] at hw
            by_cases h : 0 < s
            · simp [h] at hw
            · simp only [true_and, h, false_or, List.cons_ne_nil, false_and, ↓reduceIte,
                List.mem_flatMap, List.mem_map] at hw
              rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
              cases b0
              · rcases surjSplits_head_piece _ a [] spA hspA with ⟨_, ps, u, rfl, _⟩; simp [interleave]
              · rcases surjSplits_head_piece _ c (altWord d c (t + 1)) spB hspB with ⟨_, qs, u, rfl, _⟩; simp [interleave]
          | cons _ _ => simp [hA, hB] at hw
    | cons b bs =>
      cases bs with
      | nil =>
        cases hB : blockB rem b2 with
        | nil =>
          simp only [hA, hB] at hw; split_ifs at hw with h
          · simp only [List.mem_singleton] at hw; subst hw; cases b0 <;> rfl
          · simp at hw
        | cons c cs =>
          cases cs with
          | nil =>
            simp only [hA, hB] at hw
            by_cases h : 0 < t
            · simp [h] at hw
            · simp only [true_and, h, or_false, List.cons_ne_nil, false_and, ↓reduceIte,
                List.mem_flatMap, List.mem_map] at hw
              rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
              cases b0
              · rcases surjSplits_head_piece _ a (altWord b a (s + 1)) spA hspA with ⟨_, ps, u, rfl, _⟩; simp [interleave]
              · rcases surjSplits_head_piece _ c [] spB hspB with ⟨_, qs, u, rfl, _⟩; simp [interleave]
          | cons d ds =>
            cases ds with
            | nil =>
              simp only [hA, hB, List.cons_ne_nil, false_and, or_self, ↓reduceIte,
                List.mem_flatMap, List.mem_map] at hw
              rcases hw with ⟨spA, hspA, spB, hspB, rfl⟩
              cases b0
              · rcases surjSplits_head_piece _ a (altWord b a (s + 1)) spA hspA with ⟨_, ps, u, rfl, _⟩; simp [interleave]
              · rcases surjSplits_head_piece _ c (altWord d c (t + 1)) spB hspB with ⟨_, qs, u, rfl, _⟩; simp [interleave]
            | cons _ _ => simp [hA, hB] at hw
      | cons _ _ => simp [hA] at hw

/-- Helper: if `(permRow (mulBits b0' b1' b2') rem').head? = some (p.getLast hp)`,
then `surjProjRem rem (prependRaw p (surjCompRem rem' b0' b1' b2' r' s' t')) = 0`. -/
private lemma surjProjRem_prependRaw_surjCompRem_kill (rem rem' : Finset (Fin 4))
    (p : List (Fin 4)) (hp : p ≠ []) (b0' b1' b2' : Bool) (r' s' t' : ℕ)
    (hhd : (permRow (mulBits b0' b1' b2') rem').head? = some (p.getLast hp)) :
    surjProjRem rem (prependRaw p (surjCompRem rem' b0' b1' b2' r' s' t')) = 0 := by
  apply surjProjRem_prependRaw_wordsChain_eq_zero rem p _ hp
  intro w hw
  exact (surjCompWords_head? rem' b0' b1' b2' r' s' t' w hw).trans hhd

/-! ### Part 4: `barCompRem` and its shuffle-step recurrence -/

/-- The list of `r + s + t + 1` permutations in `Σ₄` produced by a 3-way shuffle `π`
starting from parity bits `(b0, b1, b2)`. -/
def shuffleRows (b0 b1 b2 : Bool) (r s t : ℕ) (π : Fin (r + s + t) → Fin 3) :
    List (Equiv.Perm (Fin 4)) :=
  List.ofFn fun m : Fin (r + s + t + 1) =>
    mulBits
      (xor b0 (decide (Odd (shuffleIdx π 0 m))))
      (xor b1 (decide (Odd (shuffleIdx π 1 m))))
      (xor b2 (decide (Odd (shuffleIdx π 2 m))))

/-- Table reduction summed over all `(r, s, t)`-shuffles on subset `rem` with starting bits `(b0, b1, b2)`. -/
noncomputable def barCompRem (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ) : SurjChain :=
  ∑ π : Fin (r + s + t) → Fin 3,
    if IsShuffle3 r s t π then
      surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π))
    else 0

private lemma perm2Bit_tildeX (d : ℕ) (i : Fin (d + 1)) :
    perm2Bit ((tildeX d).1 i) = decide (Odd i.1) := by
  unfold tildeX perm2Bit
  by_cases he : Even i.1
  · have ho : ¬ Odd i.1 := Nat.not_odd_iff_even.mpr he
    simp [he, ho]
  · have ho : Odd i.1 := Nat.not_even_iff_odd.mp he
    simp [he, ho]

lemma barCompRem_univ_eq_tableRed (r s t : ℕ) :
    barCompRem Finset.univ false false false r s t =
      tableRed (r + s + t) (barComp22 r s t (tildeX r) (tildeX s) (tildeX t)) := by
  unfold barCompRem barComp22
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with hπ
  · rw [tableRed_single, surjProj]
    congr 2
    apply List.ext_getElem
    · simp [shuffleRows, barTupleToList_length]
    · intro i h1 h2
      simp only [shuffleRows, barTupleToList, List.getElem_ofFn, shuffleTuple,
        operadMul22_eq_mulBits, perm2Bit_tildeX, Bool.false_xor]
  · simp

private lemma shuffleIdx_zero {n : ℕ} (π : Fin n → Fin 3) (c : Fin 3) :
    shuffleIdx π c 0 = 0 := by
  unfold shuffleIdx; simp

private lemma shuffleIdx_succ_tail {n : ℕ} (π : Fin (n + 1) → Fin 3) (c : Fin 3) (m : Fin (n + 1)) :
    shuffleIdx π c m.succ =
      (if π 0 = c then 1 else 0) + shuffleIdx (π ∘ Fin.succ) c m := by
  unfold shuffleIdx
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin (n + 1) => k = 0 ∧ π k = c))
      ((Finset.univ.filter (fun j : Fin n => j.1 < m.1 ∧ π j.succ = c)).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx2 with ⟨j, _, rfl⟩
    exact Fin.succ_ne_zero j hx1.1
  have hunion : Finset.univ.filter (fun k : Fin (n + 1) => k.1 < m.succ.1 ∧ π k = c) =
      Finset.univ.filter (fun k : Fin (n + 1) => k = 0 ∧ π k = c) ∪
      (Finset.univ.filter (fun j : Fin n => j.1 < m.1 ∧ π j.succ = c)).map
        ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Function.comp_apply]
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, true_and,
        Fin.succ_ne_zero, and_false, exists_false, or_false]
    · intro j
      simp only [Fin.val_succ, Nat.succ_lt_succ_iff, Fin.succ_ne_zero, false_and, false_or,
        Fin.succ_inj, exists_eq_right]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  congr 1
  split_ifs with h0
  · rw [show Finset.univ.filter (fun k : Fin (n + 1) => k = 0 ∧ π k = c) = {0} by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        and_iff_left_iff_imp]; rintro rfl; exact h0]
    simp
  · rw [show Finset.univ.filter (fun k : Fin (n + 1) => k = 0 ∧ π k = c) = ∅ by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
        iff_false, not_and]; rintro rfl; exact h0]
    simp

private lemma odd_one_add (n : ℕ) : decide (Odd (1 + n)) = !decide (Odd n) := by
  by_cases h : Odd n
  · have h1 : ¬ Odd (1 + n) := by
      rcases h with ⟨k, rfl⟩; rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
    simp [h, h1]
  · have h1 : Odd (1 + n) := by
      rcases Nat.not_odd_iff_even.mp h with ⟨k, hk⟩; exact ⟨k, by omega⟩
    simp [h, h1]

private lemma shuffleIdx_shift {m n : ℕ} (hmn : m = n + 1) (π : Fin m → Fin 3)
    (c : Fin 3) (i : ℕ) (hi : i < n + 1) :
    shuffleIdx π c ⟨i + 1, by omega⟩ =
      (if π ⟨0, by omega⟩ = c then 1 else 0) +
      shuffleIdx (fun j : Fin n => π ⟨j.1 + 1, by omega⟩) c ⟨i, hi⟩ := by
  subst hmn
  exact shuffleIdx_succ_tail π c ⟨i, hi⟩

private lemma xor_odd_one_add (b : Bool) (k : ℕ) :
    b ^^ decide (Odd (1 + k)) = (!b) ^^ decide (Odd k) := by
  have hodd : decide (Odd (1 + k)) = !decide (Odd k) := by
    by_cases hk : Odd k
    · have : ¬ Odd (1 + k) := by rcases hk with ⟨m, rfl⟩; intro ⟨n, hn⟩; omega
      simp [hk, this]
    · have : Odd (1 + k) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | h
        · exact ⟨m, by omega⟩
        · exact absurd h hk
      simp [hk, this]
  rw [hodd]; cases b <;> cases decide (Odd k) <;> rfl

private lemma mulBits_congr {a a' b b' c c' : Bool} (ha : a = a') (hb : b = b') (hc : c = c') :
    mulBits a b c = mulBits a' b' c' := by
  subst ha; subst hb; subst hc; rfl

private lemma xor_decide_odd_one_add (b : Bool) (k : ℕ) :
    xor b (decide (Odd (1 + k))) = xor (!b) (decide (Odd k)) := by
  rw [odd_one_add]; cases b <;> cases decide (Odd k) <;> rfl

private lemma xor_odd_of_eq_one_add (b : Bool) {k₁ k₂ : ℕ} (h : k₁ = 1 + k₂) :
    xor b (decide (Odd k₁)) = xor (!b) (decide (Odd k₂)) := by
  subst h; exact xor_decide_odd_one_add b k₂

private lemma xor_odd_of_eq (b : Bool) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    xor b (decide (Odd k₁)) = xor b (decide (Odd k₂)) := by
  subst h; rfl

private lemma shuffleIdx_xor_odd_succ {n : ℕ} (π : Fin (n + 1) → Fin 3) (c : Fin 3)
    (hc : π 0 = c) (b : Bool) (d : Fin 3) (m : Fin (n + 1)) :
    xor b (decide (Odd (shuffleIdx π d m.succ))) =
      xor (if c = d then !b else b) (decide (Odd (shuffleIdx (π ∘ Fin.succ) d m))) := by
  have hs := shuffleIdx_succ_tail π d m
  have hif : (if π 0 = d then (1 : ℕ) else 0) = (if c = d then 1 else 0) :=
    congrArg (fun x => if x = d then (1 : ℕ) else 0) hc
  have hs' := hs.trans (congrArg (· + _) hif)
  by_cases hcd : c = d
  · dsimp only at hs'
    rw [if_pos hcd] at hs' ⊢
    exact xor_odd_of_eq_one_add b hs'
  · dsimp only at hs'
    rw [if_neg hcd, zero_add] at hs'
    rw [if_neg hcd]
    exact xor_odd_of_eq b hs'

private lemma shuffleRows_cons_aux {m n : ℕ} (hmn : m = n + 1)
    (b0 b1 b2 : Bool) (π : Fin m → Fin 3) (c : Fin 3) (hc : π ⟨0, by omega⟩ = c) :
    (List.ofFn fun k : Fin (m + 1) =>
      mulBits (xor b0 (decide (Odd (shuffleIdx π 0 k))))
        (xor b1 (decide (Odd (shuffleIdx π 1 k))))
        (xor b2 (decide (Odd (shuffleIdx π 2 k))))) =
    mulBits b0 b1 b2 ::
      (List.ofFn fun k : Fin (n + 1) =>
        mulBits
          (xor (if c = 0 then !b0 else b0) (decide (Odd (shuffleIdx (fun j : Fin n => π ⟨j.1 + 1, by omega⟩) 0 k))))
          (xor (if c = 1 then !b1 else b1) (decide (Odd (shuffleIdx (fun j : Fin n => π ⟨j.1 + 1, by omega⟩) 1 k))))
          (xor (if c = 2 then !b2 else b2) (decide (Odd (shuffleIdx (fun j : Fin n => π ⟨j.1 + 1, by omega⟩) 2 k))))) := by
  subst hmn
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero => simp [shuffleIdx_zero]
    | succ i' =>
      have hi' : i' < n + 1 := by simp at h1; omega
      simp only [List.getElem_cons_succ, List.getElem_ofFn]
      exact mulBits_congr
        (shuffleIdx_xor_odd_succ π c hc b0 0 ⟨i', hi'⟩)
        (shuffleIdx_xor_odd_succ π c hc b1 1 ⟨i', hi'⟩)
        (shuffleIdx_xor_odd_succ π c hc b2 2 ⟨i', hi'⟩)

private lemma shuffleRows_cons_0 (b0 b1 b2 : Bool) (r s t : ℕ)
    (π : Fin ((r + 1) + s + t) → Fin 3) (h0 : π ⟨0, by omega⟩ = 0) :
    shuffleRows b0 b1 b2 (r + 1) s t π =
      mulBits b0 b1 b2 ::
        shuffleRows (!b0) b1 b2 r s t
          (fun j : Fin (r + s + t) => π ⟨j.1 + 1, by omega⟩) := by
  simpa [shuffleRows, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide] using
    shuffleRows_cons_aux (by omega : (r + 1) + s + t = (r + s + t) + 1) b0 b1 b2 π 0 h0

private lemma shuffleRows_cons_1 (b0 b1 b2 : Bool) (r s t : ℕ)
    (π : Fin (r + (s + 1) + t) → Fin 3) (h0 : π ⟨0, by omega⟩ = 1) :
    shuffleRows b0 b1 b2 r (s + 1) t π =
      mulBits b0 b1 b2 ::
        shuffleRows b0 (!b1) b2 r s t
          (fun j : Fin (r + s + t) => π ⟨j.1 + 1, by omega⟩) := by
  simpa [shuffleRows, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
    shuffleRows_cons_aux (by omega : r + (s + 1) + t = (r + s + t) + 1) b0 b1 b2 π 1 h0

private lemma shuffleRows_cons_2 (b0 b1 b2 : Bool) (r s t : ℕ)
    (π : Fin (r + s + (t + 1)) → Fin 3) (h0 : π ⟨0, by omega⟩ = 2) :
    shuffleRows b0 b1 b2 r s (t + 1) π =
      mulBits b0 b1 b2 ::
        shuffleRows b0 b1 (!b2) r s t
          (fun j : Fin (r + s + t) => π ⟨j.1 + 1, by omega⟩) := by
  simpa [shuffleRows, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] using
    shuffleRows_cons_aux (by omega : r + s + (t + 1) = (r + s + t) + 1) b0 b1 b2 π 2 h0

private lemma card_filter_cons {n : ℕ} (π : Fin (n + 1) → Fin 3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin (n + 1) => π k = c)).card =
      (if π 0 = c then 1 else 0) +
      (Finset.univ.filter (fun j : Fin n => π j.succ = c)).card := by
  have h := shuffleIdx_succ_tail π c (Fin.last n)
  have h1 : shuffleIdx π c (Fin.last n).succ =
      (Finset.univ.filter (fun k : Fin (n + 1) => π k = c)).card := by
    unfold shuffleIdx; congr 1; ext k; simp [Fin.is_lt]
  have h2 : shuffleIdx (π ∘ Fin.succ) c (Fin.last n) =
      (Finset.univ.filter (fun j : Fin n => π j.succ = c)).card := by
    unfold shuffleIdx; congr 1; ext j; simp [Fin.is_lt]
  rw [← h1, ← h2]; exact h

private lemma card_filter_cast {m n : ℕ} (hmn : m = n) (π : Fin m → Fin 3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin m => π k = c)).card =
      (Finset.univ.filter (fun k : Fin n => π ⟨k.1, hmn ▸ k.2⟩ = c)).card := by
  subst hmn; rfl

/-- Fundamental recurrence for `barCompRem` when `0 < r + s + t`. -/
lemma barCompRem_rec (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ)
    (hpos : 0 < r + s + t) :
    barCompRem rem b0 b1 b2 r s t =
      ∑ c : Fin (permRow (mulBits b0 b1 b2) rem).length,
        surjProjRem rem (prependRaw ((permRow (mulBits b0 b1 b2) rem).take (c.1 + 1))
          ((if 0 < r then barCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
              (!b0) b1 b2 (r - 1) s t else 0) +
           (if 0 < s then barCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
              b0 (!b1) b2 r (s - 1) t else 0) +
           (if 0 < t then barCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
              b0 b1 (!b2) r s (t - 1) else 0))) := by
  let row := permRow (mulBits b0 b1 b2) rem
  have hsplit_pi : barCompRem rem b0 b1 b2 r s t =
      (∑ π : Fin (r + s + t) → Fin 3,
        if IsShuffle3 r s t π ∧ π ⟨0, hpos⟩ = 0 then
          surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π)) else 0) +
      (∑ π : Fin (r + s + t) → Fin 3,
        if IsShuffle3 r s t π ∧ π ⟨0, hpos⟩ = 1 then
          surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π)) else 0) +
      (∑ π : Fin (r + s + t) → Fin 3,
        if IsShuffle3 r s t π ∧ π ⟨0, hpos⟩ = 2 then
          surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π)) else 0) := by
    unfold barCompRem
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : IsShuffle3 r s t π
    · generalize h0 : π ⟨0, hpos⟩ = v
      fin_cases v <;> simp [hπ]
    · simp [hπ]
  have hbranch0 : (∑ π : Fin (r + s + t) → Fin 3,
      if IsShuffle3 r s t π ∧ π ⟨0, hpos⟩ = 0 then
        surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π)) else 0) =
      ∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
        (if 0 < r then barCompRem (rem \ (row.take c.1).toFinset) (!b0) b1 b2 (r - 1) s t else 0)) := by
    by_cases hr : 0 < r
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [hr, ↓reduceIte, Nat.add_sub_cancel]
      have hstep : (∑ π : Fin (r' + 1 + s + t) → Fin 3,
          if IsShuffle3 (r' + 1) s t π ∧ π ⟨0, hpos⟩ = 0 then
            surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 (r' + 1) s t π)) else 0) =
          ∑ π' : Fin (r' + s + t) → Fin 3,
            if IsShuffle3 r' s t π' then
              ∑ c : Fin row.length,
                surjProjRem rem (prependRaw (row.take (c.1 + 1))
                  (surjProjRem (rem \ (row.take c.1).toFinset)
                    (tableRedRaw (rem \ (row.take c.1).toFinset) (shuffleRows (!b0) b1 b2 r' s t π'))))
            else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun π => fun j : Fin (r' + s + t) => π ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          rcases hπ with ⟨⟨h1, h2, h3⟩, h0⟩
          have hc0 := (card_filter_cast (by omega : r' + 1 + s + t = (r' + s + t) + 1) π 0).symm.trans h1
          have hc1 := (card_filter_cast (by omega : r' + 1 + s + t = (r' + s + t) + 1) π 1).symm.trans h2
          have hc2 := (card_filter_cast (by omega : r' + 1 + s + t = (r' + s + t) + 1) π 2).symm.trans h3
          rw [card_filter_cons] at hc0 hc1 hc2
          simp only [Fin.val_zero, Fin.val_succ, h0, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
            show (0 : Fin 3) ≠ 2 by decide, zero_add] at hc0 hc1 hc2
          dsimp only [IsShuffle3]; exact ⟨by omega, hc1, hc2⟩
        · intro π₁ hπ₁ π₂ hπ₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
          funext k
          cases hk : k.1 with
          | zero => have hk0 : k = ⟨0, hpos⟩ := Fin.ext hk; rw [hk0, hπ₁.2, hπ₂.2]
          | succ k' =>
            have hk' : k = ⟨k' + 1, by omega⟩ := Fin.ext hk
            rw [hk']; exact congrFun heq ⟨k', by omega⟩
        · intro π' hπ'
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
          let π : Fin (r' + 1 + s + t) → Fin 3 := fun k =>
            if hk : k.1 = 0 then 0 else π' ⟨k.1 - 1, by omega⟩
          refine ⟨π, ?_, by funext j; simp [π]⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_, ?_⟩, by simp [π]⟩
          · rw [card_filter_cast (by omega : r' + 1 + s + t = (r' + s + t) + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
              Nat.add_sub_cancel]; rw [hπ'.1]; omega
          · rw [card_filter_cast (by omega : r' + 1 + s + t = (r' + s + t) + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
              zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hπ'.2.1
          · rw [card_filter_cast (by omega : r' + 1 + s + t = (r' + s + t) + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
              zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hπ'.2.2
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          rw [shuffleRows_cons_0 b0 b1 b2 r' s t π hπ.2]
          have hne : shuffleRows (!b0) b1 b2 r' s t (fun j : Fin (r' + s + t) => π ⟨j.1 + 1, by omega⟩) ≠ [] := by
            simp [shuffleRows]
          cases hsh : shuffleRows (!b0) b1 b2 r' s t (fun j : Fin (r' + s + t) => π ⟨j.1 + 1, by omega⟩) with
          | nil => exact absurd hsh hne
          | cons τ rest =>
            simp only [tableRedRaw, map_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← hsh]
            exact (surjProjRem_prependRaw_surjProjRem' rem (rem \ (row.take c.1).toFinset)
              (row.take (c.1 + 1)) _ (fun u hu x hx => (tableRedRaw_support_mem _ _ hne u hu x).mpr hx)).symm
      rw [hstep]
      trans (∑ π' : Fin (r' + s + t) → Fin 3, ∑ c : Fin row.length,
        if IsShuffle3 r' s t π' then
          surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (surjProjRem (rem \ (row.take c.1).toFinset)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (shuffleRows (!b0) b1 b2 r' s t π'))))
        else 0)
      · refine Finset.sum_congr rfl fun π' _ => by split_ifs <;> simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold barCompRem; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun π' _ => by split_ifs <;> simp
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [lt_irrefl, ↓reduceIte, LinearMap.map_zero, Finset.sum_const_zero]
      apply Finset.sum_eq_zero; intro π _
      split_ifs with h
      · exfalso
        have hmem : (⟨0, hpos⟩ : Fin (0 + s + t)) ∈ Finset.univ.filter (fun k => π k = 0) := by simp [h.2]
        have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
        rw [h.1.1] at hcard; omega
      · rfl
  have hbranch1 : (∑ π : Fin (r + s + t) → Fin 3,
      if IsShuffle3 r s t π ∧ π ⟨0, hpos⟩ = 1 then
        surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π)) else 0) =
      ∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
        (if 0 < s then barCompRem (rem \ (row.take c.1).toFinset) b0 (!b1) b2 r (s - 1) t else 0)) := by
    by_cases hs : 0 < s
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp only [hs, ↓reduceIte, Nat.add_sub_cancel]
      have hstep : (∑ π : Fin (r + (s' + 1) + t) → Fin 3,
          if IsShuffle3 r (s' + 1) t π ∧ π ⟨0, hpos⟩ = 1 then
            surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r (s' + 1) t π)) else 0) =
          ∑ π' : Fin (r + s' + t) → Fin 3,
            if IsShuffle3 r s' t π' then
              ∑ c : Fin row.length,
                surjProjRem rem (prependRaw (row.take (c.1 + 1))
                  (surjProjRem (rem \ (row.take c.1).toFinset)
                    (tableRedRaw (rem \ (row.take c.1).toFinset) (shuffleRows b0 (!b1) b2 r s' t π'))))
            else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun π => fun j : Fin (r + s' + t) => π ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          rcases hπ with ⟨⟨h1, h2, h3⟩, h0⟩
          have hc0 := (card_filter_cast (by omega : r + (s' + 1) + t = (r + s' + t) + 1) π 0).symm.trans h1
          have hc1 := (card_filter_cast (by omega : r + (s' + 1) + t = (r + s' + t) + 1) π 1).symm.trans h2
          have hc2 := (card_filter_cast (by omega : r + (s' + 1) + t = (r + s' + t) + 1) π 2).symm.trans h3
          rw [card_filter_cons] at hc0 hc1 hc2
          simp only [Fin.val_zero, Fin.val_succ, h0, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, zero_add] at hc0 hc1 hc2
          dsimp only [IsShuffle3]; exact ⟨hc0, by omega, hc2⟩
        · intro π₁ hπ₁ π₂ hπ₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
          funext k
          cases hk : k.1 with
          | zero => have hk0 : k = ⟨0, hpos⟩ := Fin.ext hk; rw [hk0, hπ₁.2, hπ₂.2]
          | succ k' =>
            have hk' : k = ⟨k' + 1, by omega⟩ := Fin.ext hk
            rw [hk']; exact congrFun heq ⟨k', by omega⟩
        · intro π' hπ'
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
          let π : Fin (r + (s' + 1) + t) → Fin 3 := fun k =>
            if hk : k.1 = 0 then 1 else π' ⟨k.1 - 1, by omega⟩
          refine ⟨π, ?_, by funext j; simp [π]⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_, ?_⟩, by simp [π]⟩
          · rw [card_filter_cast (by omega : r + (s' + 1) + t = (r + s' + t) + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
              zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hπ'.1
          · rw [card_filter_cast (by omega : r + (s' + 1) + t = (r + s' + t) + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
              Nat.add_sub_cancel]; rw [hπ'.2.1]; omega
          · rw [card_filter_cast (by omega : r + (s' + 1) + t = (r + s' + t) + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
              zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hπ'.2.2
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          rw [shuffleRows_cons_1 b0 b1 b2 r s' t π hπ.2]
          have hne : shuffleRows b0 (!b1) b2 r s' t (fun j : Fin (r + s' + t) => π ⟨j.1 + 1, by omega⟩) ≠ [] := by
            simp [shuffleRows]
          cases hsh : shuffleRows b0 (!b1) b2 r s' t (fun j : Fin (r + s' + t) => π ⟨j.1 + 1, by omega⟩) with
          | nil => exact absurd hsh hne
          | cons τ rest =>
            simp only [tableRedRaw, map_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← hsh]
            exact (surjProjRem_prependRaw_surjProjRem' rem (rem \ (row.take c.1).toFinset)
              (row.take (c.1 + 1)) _ (fun u hu x hx => (tableRedRaw_support_mem _ _ hne u hu x).mpr hx)).symm
      rw [hstep]
      trans (∑ π' : Fin (r + s' + t) → Fin 3, ∑ c : Fin row.length,
        if IsShuffle3 r s' t π' then
          surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (surjProjRem (rem \ (row.take c.1).toFinset)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (shuffleRows b0 (!b1) b2 r s' t π'))))
        else 0)
      · refine Finset.sum_congr rfl fun π' _ => by split_ifs <;> simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold barCompRem; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun π' _ => by split_ifs <;> simp
    · have hs0 : s = 0 := by omega
      subst hs0
      simp only [lt_irrefl, ↓reduceIte, LinearMap.map_zero, Finset.sum_const_zero]
      apply Finset.sum_eq_zero; intro π _
      split_ifs with h
      · exfalso
        have hmem : (⟨0, hpos⟩ : Fin (r + 0 + t)) ∈ Finset.univ.filter (fun k => π k = 1) := by simp [h.2]
        have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
        rw [h.1.2.1] at hcard; omega
      · rfl
  have hbranch2 : (∑ π : Fin (r + s + t) → Fin 3,
      if IsShuffle3 r s t π ∧ π ⟨0, hpos⟩ = 2 then
        surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s t π)) else 0) =
      ∑ c : Fin row.length, surjProjRem rem (prependRaw (row.take (c.1 + 1))
        (if 0 < t then barCompRem (rem \ (row.take c.1).toFinset) b0 b1 (!b2) r s (t - 1) else 0)) := by
    by_cases ht : 0 < t
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [ht, ↓reduceIte, Nat.add_sub_cancel]
      have hstep : (∑ π : Fin (r + s + (t' + 1)) → Fin 3,
          if IsShuffle3 r s (t' + 1) π ∧ π ⟨0, hpos⟩ = 2 then
            surjProjRem rem (tableRedRaw rem (shuffleRows b0 b1 b2 r s (t' + 1) π)) else 0) =
          ∑ π' : Fin (r + s + t') → Fin 3,
            if IsShuffle3 r s t' π' then
              ∑ c : Fin row.length,
                surjProjRem rem (prependRaw (row.take (c.1 + 1))
                  (surjProjRem (rem \ (row.take c.1).toFinset)
                    (tableRedRaw (rem \ (row.take c.1).toFinset) (shuffleRows b0 b1 (!b2) r s t' π'))))
            else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun π => fun j : Fin (r + s + t') => π ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          rcases hπ with ⟨⟨h1, h2, h3⟩, h0⟩
          have hc0 := (card_filter_cast (by omega : r + s + (t' + 1) = (r + s + t') + 1) π 0).symm.trans h1
          have hc1 := (card_filter_cast (by omega : r + s + (t' + 1) = (r + s + t') + 1) π 1).symm.trans h2
          have hc2 := (card_filter_cast (by omega : r + s + (t' + 1) = (r + s + t') + 1) π 2).symm.trans h3
          rw [card_filter_cons] at hc0 hc1 hc2
          simp only [Fin.val_zero, Fin.val_succ, h0, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 1 by decide, zero_add] at hc0 hc1 hc2
          dsimp only [IsShuffle3]; exact ⟨hc0, hc1, by omega⟩
        · intro π₁ hπ₁ π₂ hπ₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
          funext k
          cases hk : k.1 with
          | zero => have hk0 : k = ⟨0, hpos⟩ := Fin.ext hk; rw [hk0, hπ₁.2, hπ₂.2]
          | succ k' =>
            have hk' : k = ⟨k' + 1, by omega⟩ := Fin.ext hk
            rw [hk']; exact congrFun heq ⟨k', by omega⟩
        · intro π' hπ'
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
          let π : Fin (r + s + (t' + 1)) → Fin 3 := fun k =>
            if hk : k.1 = 0 then 2 else π' ⟨k.1 - 1, by omega⟩
          refine ⟨π, ?_, by funext j; simp [π]⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_, ?_⟩, by simp [π]⟩
          · rw [card_filter_cast (by omega : r + s + (t' + 1) = (r + s + t') + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
              zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hπ'.1
          · rw [card_filter_cast (by omega : r + s + (t' + 1) = (r + s + t') + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
              zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hπ'.2.1
          · rw [card_filter_cast (by omega : r + s + (t' + 1) = (r + s + t') + 1), card_filter_cons]
            simp only [π, Fin.val_zero, ↓reduceDIte, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
              Nat.add_sub_cancel]; rw [hπ'.2.2]; omega
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          rw [shuffleRows_cons_2 b0 b1 b2 r s t' π hπ.2]
          have hne : shuffleRows b0 b1 (!b2) r s t' (fun j : Fin (r + s + t') => π ⟨j.1 + 1, by omega⟩) ≠ [] := by
            simp [shuffleRows]
          cases hsh : shuffleRows b0 b1 (!b2) r s t' (fun j : Fin (r + s + t') => π ⟨j.1 + 1, by omega⟩) with
          | nil => exact absurd hsh hne
          | cons τ rest =>
            simp only [tableRedRaw, map_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← hsh]
            exact (surjProjRem_prependRaw_surjProjRem' rem (rem \ (row.take c.1).toFinset)
              (row.take (c.1 + 1)) _ (fun u hu x hx => (tableRedRaw_support_mem _ _ hne u hu x).mpr hx)).symm
      rw [hstep]
      trans (∑ π' : Fin (r + s + t') → Fin 3, ∑ c : Fin row.length,
        if IsShuffle3 r s t' π' then
          surjProjRem rem (prependRaw (row.take (c.1 + 1))
            (surjProjRem (rem \ (row.take c.1).toFinset)
              (tableRedRaw (rem \ (row.take c.1).toFinset) (shuffleRows b0 b1 (!b2) r s t' π'))))
        else 0)
      · refine Finset.sum_congr rfl fun π' _ => by split_ifs <;> simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold barCompRem; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun π' _ => by split_ifs <;> simp
    · have ht0 : t = 0 := by omega
      subst ht0
      simp only [lt_irrefl, ↓reduceIte, LinearMap.map_zero, Finset.sum_const_zero]
      apply Finset.sum_eq_zero; intro π _
      split_ifs with h
      · exfalso
        have hmem : (⟨0, hpos⟩ : Fin (r + s + 0)) ∈ Finset.univ.filter (fun k => π k = 2) := by simp [h.2]
        have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
        rw [h.1.2.2] at hcard; omega
      · rfl
  rw [hsplit_pi, hbranch0, hbranch1, hbranch2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [LinearMap.map_add]; rfl

/-! ### Part 5: Block-swap symmetry & `surjCompRem` recurrence -/

/-- The involution `(0 2)(1 3)` swapping block A `{0, 1}` with block B `{2, 3}`. -/
def swapBlock : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

lemma swapBlock_mulBits (b0 b1 b2 : Bool) :
    swapBlock * mulBits b0 b1 b2 = mulBits (!b0) b2 b1 := by
  unfold swapBlock mulBits
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma swapBlock_vals :
    swapBlock 0 = 2 ∧ swapBlock 1 = 3 ∧ swapBlock 2 = 0 ∧ swapBlock 3 = 1 ∧
    swapBlock.symm 0 = 2 ∧ swapBlock.symm 1 = 3 ∧ swapBlock.symm 2 = 0 ∧ swapBlock.symm 3 = 1 := by
  unfold swapBlock; decide

lemma map_swapBlock_blockA (rem : Finset (Fin 4)) (b1 : Bool) :
    (blockA rem b1).map swapBlock = blockB (rem.map swapBlock.toEmbedding) b1 := by
  unfold blockA blockB
  have hv := swapBlock_vals
  have hmem : ∀ x : Fin 4, swapBlock x ∈ rem.map swapBlock.toEmbedding ↔ x ∈ rem := fun x => by
    simp [Finset.mem_map]
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
      List.map_cons, List.map_nil]
    rw [← hv.1, ← hv.2.1]; simp only [hmem]
    by_cases h0 : (0 : Fin 4) ∈ rem <;> by_cases h1 : (1 : Fin 4) ∈ rem <;> simp [h0, h1, hv.1, hv.2.1]
  · simp only [↓reduceIte, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil]
    rw [← hv.1, ← hv.2.1]; simp only [hmem]
    by_cases h0 : (0 : Fin 4) ∈ rem <;> by_cases h1 : (1 : Fin 4) ∈ rem <;> simp [h0, h1, hv.1, hv.2.1]

lemma map_swapBlock_blockB (rem : Finset (Fin 4)) (b2 : Bool) :
    (blockB rem b2).map swapBlock = blockA (rem.map swapBlock.toEmbedding) b2 := by
  unfold blockA blockB
  have hv := swapBlock_vals
  have hmem : ∀ x : Fin 4, swapBlock x ∈ rem.map swapBlock.toEmbedding ↔ x ∈ rem := fun x => by
    simp [Finset.mem_map]
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
      List.map_cons, List.map_nil]
    rw [← hv.2.2.1, ← hv.2.2.2.1]; simp only [hmem]
    by_cases h2 : (2 : Fin 4) ∈ rem <;> by_cases h3 : (3 : Fin 4) ∈ rem <;> simp [h2, h3, hv.2.2.1, hv.2.2.2.1]
  · simp only [↓reduceIte, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil]
    rw [← hv.2.2.1, ← hv.2.2.2.1]; simp only [hmem]
    by_cases h2 : (2 : Fin 4) ∈ rem <;> by_cases h3 : (3 : Fin 4) ∈ rem <;> simp [h2, h3, hv.2.2.1, hv.2.2.2.1]

lemma map_altWord (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) (k : ℕ) :
    (altWord a b k).map σ = altWord (σ a) (σ b) k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [altWord, ih]

lemma map_surjSplits (σ : Equiv.Perm (Fin 4)) (m : ℕ) (w : List (Fin 4)) :
    surjSplits m (w.map σ) = (surjSplits m w).map (List.map (List.map σ)) := by
  induction m generalizing w with
  | zero => cases w <;> simp [surjSplits]
  | succ m ihm =>
    induction w with
    | nil => simp [surjSplits]
    | cons a rest ihw =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, surjSplits, List.map_map]
        rw [show [σ a] = [a].map σ from rfl, ihm [a], List.map_map]
        rfl
      | cons b rest' =>
        simp only [List.map_cons, surjSplits, List.map_append, List.map_map]
        congr 1
        · rw [show σ a :: σ b :: rest'.map σ = (a :: b :: rest').map σ from rfl, ihm, List.map_map]
          rfl
        · rw [show σ b :: rest'.map σ = (b :: rest').map σ from rfl, ihw, List.map_map]
          refine List.map_congr_left fun sp _ => ?_
          cases sp <;> simp

lemma map_interleave (σ : Equiv.Perm (Fin 4)) :
    ∀ (b0 : Bool) (spA spB : List (List (Fin 4))),
      (interleave b0 spA spB).map σ =
        interleave (!b0) (spB.map (List.map σ)) (spA.map (List.map σ))
  | false, [], _ => by simp [interleave]
  | true, _, [] => by simp [interleave]
  | false, p :: ps, qs => by
    simp only [interleave, Bool.not_false, List.map_cons, List.map_append]
    rw [map_interleave σ true ps qs]; rfl
  | true, ps, q :: qs => by
    simp only [interleave, Bool.not_true, List.map_cons, List.map_append]
    rw [map_interleave σ false ps qs]; rfl

private lemma wordsChain_flatMap_swap {α β : Type} (l₁ : List α) (l₂ : List β)
    (f : α → β → List (Fin 4)) :
    wordsChain (l₁.flatMap fun x => l₂.map fun y => f x y) =
      wordsChain (l₂.flatMap fun y => l₁.map fun x => f x y) := by
  induction l₁ with
  | nil =>
    simp only [List.flatMap_nil, wordsChain_nil]
    induction l₂ with
    | nil => rfl
    | cons y ys ih => simp [List.flatMap_cons, wordsChain_append, ih, wordsChain_nil]
  | cons x xs ih =>
    simp only [List.flatMap_cons, wordsChain_append, ih]
    clear ih
    induction l₂ with
    | nil => simp [wordsChain_nil]
    | cons y ys ih2 =>
      simp only [List.map_cons, List.flatMap_cons, wordsChain_append]
      rw [show wordsChain (f x y :: List.map (fun y => f x y) ys) =
          Finsupp.single (f x y) 1 + wordsChain (List.map (fun y => f x y) ys) by simp [wordsChain]]
      rw [show wordsChain (f x y :: List.map (fun x => f x y) xs) =
          Finsupp.single (f x y) 1 + wordsChain (List.map (fun x => f x y) xs) by simp [wordsChain]]
      rw [show wordsChain (ys.flatMap fun y => f x y :: List.map (fun x => f x y) xs) =
          wordsChain (ys.flatMap fun y => List.map (fun x => f x y) (x :: xs)) from rfl]
      rw [← ih2]; abel

lemma mapWordLinear_swapBlock_surjCompRem (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ) :
    mapWordLinear swapBlock (surjCompRem rem b0 b1 b2 r s t) =
      surjCompRem (rem.map swapBlock.toEmbedding) (!b0) b2 b1 r t s := by
  unfold surjCompRem
  rw [mapWordLinear_wordsChain]
  have hA := map_swapBlock_blockA rem b1
  have hB := map_swapBlock_blockB rem b2
  have hAs := blockA_spec rem b1
  have hBs := blockB_spec rem b2
  unfold surjCompWords
  dsimp only
  rw [← hA, ← hB]
  have hdiv1 : (if (!b0) = true then r / 2 else (r + 1) / 2) =
      (if b0 = true then (r + 1) / 2 else r / 2) := by cases b0 <;> rfl
  have hdiv2 : (if (!b0) = true then (r + 1) / 2 else r / 2) =
      (if b0 = true then r / 2 else (r + 1) / 2) := by cases b0 <;> rfl
  generalize hAe : blockA rem b1 = A at hAs ⊢
  generalize hBe : blockB rem b2 = B at hBs ⊢
  cases A with
  | nil =>
    cases B with
    | nil => simp
    | cons c cs =>
      cases cs with
      | nil =>
        by_cases h : r = 0 ∧ s = 0 ∧ t = 0
        · have h' : r = 0 ∧ t = 0 ∧ s = 0 := ⟨h.1, h.2.2, h.2.1⟩
          simp [h, h']
        · have h' : ¬ (r = 0 ∧ t = 0 ∧ s = 0) := fun x => h ⟨x.1, x.2.2, x.2.1⟩
          simp [h, h']
      | cons d ds =>
        cases ds with
        | nil =>
          by_cases h : r = 0 ∧ s = 0
          · simp [h, map_altWord]
          · simp [h]
        | cons e es => have := hBs.1; simp at this
  | cons a as =>
    cases as with
    | nil =>
      cases B with
      | nil =>
        by_cases h : r = 0 ∧ s = 0 ∧ t = 0
        · have h' : r = 0 ∧ t = 0 ∧ s = 0 := ⟨h.1, h.2.2, h.2.1⟩
          simp [h, h']
        · have h' : ¬ (r = 0 ∧ t = 0 ∧ s = 0) := fun x => h ⟨x.1, x.2.2, x.2.1⟩
          simp [h, h']
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [List.map_cons, List.map_nil]
          by_cases h : (0 < s) ∨ (0 < t)
          · have h' : (0 < t) ∨ (0 < s) := h.symm
            simp [h, h']
          · have h' : ¬ ((0 < t) ∨ (0 < s)) := fun x => h x.symm
            simp only [true_and, h, h', ↓reduceIte, hdiv1, hdiv2]
            simp [surjSplits_singleton, map_interleave]
        | cons d ds =>
          cases ds with
          | nil =>
            simp only [List.map_cons, List.map_nil]
            by_cases h : 0 < s
            · simp [h]
            · simp only [h, true_and, false_or, List.cons_ne_nil, false_and, or_false, ↓reduceIte,
                hdiv1, hdiv2]
              rw [← map_altWord swapBlock c d (t + 2), map_surjSplits]
              simp only [surjSplits_singleton, List.map_flatMap, List.flatMap_map, List.map_map,
                Function.comp_def, map_interleave, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.map_singleton]
              congr 1; symm
              induction surjSplits (if b0 = true then (r + 1) / 2 else r / 2) (altWord c d (t + 2)) with
              | nil => rfl
              | cons _ _ ih => simp [ih]
          | cons e es => have := hBs.1; simp at this
    | cons b bs =>
      cases bs with
      | nil =>
        cases B with
        | nil =>
          by_cases h : r = 0 ∧ t = 0
          · simp [h, map_altWord]
          · simp [h]
        | cons c cs =>
          cases cs with
          | nil =>
            simp only [List.map_cons, List.map_nil]
            by_cases h : 0 < t
            · simp [h]
            · simp only [h, true_and, false_or, List.cons_ne_nil, false_and, or_false, ↓reduceIte,
                hdiv1, hdiv2]
              rw [← map_altWord swapBlock a b (s + 2), map_surjSplits]
              simp only [surjSplits_singleton, List.map_flatMap, List.flatMap_map, List.map_map,
                Function.comp_def, map_interleave, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.map_singleton]
              congr 1
              induction surjSplits (if b0 = true then r / 2 else (r + 1) / 2) (altWord a b (s + 2)) with
              | nil => rfl
              | cons _ _ ih => simp only [List.map_replicate, List.map_singleton] at ih; simp [ih, List.map_replicate]
          | cons d ds =>
            cases ds with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons_ne_nil, false_and, or_self,
                ↓reduceIte, hdiv1, hdiv2]
              rw [← map_altWord swapBlock a b (s + 2), ← map_altWord swapBlock c d (t + 2),
                map_surjSplits, map_surjSplits]
              simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
              rw [wordsChain_flatMap_swap]
              congr 1
              refine List.flatMap_congr fun spB _ => ?_
              refine List.map_congr_left fun spA _ => ?_
              exact map_interleave swapBlock b0 spA spB
            | cons e es => have := hBs.1; simp at this
      | cons e es => have := hAs.1; simp at this

/-- Helper: `wordsChain` of a `flatMap` distributes over `++`. -/
private lemma wordsChain_flatMap_append {α : Type} (l₁ l₂ : List α) (f : α → List (List (Fin 4))) :
    wordsChain ((l₁ ++ l₂).flatMap f) = wordsChain (l₁.flatMap f) + wordsChain (l₂.flatMap f) := by
  rw [List.flatMap_append, wordsChain_append]

/-- Helper: reindex `Fin row.length` on the `surjCompRem_rec_false` RHS when `permRow ... = l`. -/
private lemma sum_fin_row_eq {rem : Finset (Fin 4)} {b1 b2 : Bool} {r s t : ℕ} {l : List (Fin 4)}
    (h : permRow (mulBits false b1 b2) rem = l) :
    (∑ c : Fin (permRow (mulBits false b1 b2) rem).length,
      surjProjRem rem (prependRaw ((permRow (mulBits false b1 b2) rem).take (c.1 + 1))
        ((if 0 < r then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
            true b1 b2 (r - 1) s t else 0) +
         (if 0 < s then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
            false (!b1) b2 r (s - 1) t else 0) +
         (if 0 < t then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
            false b1 (!b2) r s (t - 1) else 0)))) =
    ∑ c : Fin l.length,
      surjProjRem rem (prependRaw (l.take (c.1 + 1))
        ((if 0 < r then surjCompRem (rem \ (l.take c.1).toFinset)
            true b1 b2 (r - 1) s t else 0) +
         (if 0 < s then surjCompRem (rem \ (l.take c.1).toFinset)
            false (!b1) b2 r (s - 1) t else 0) +
         (if 0 < t then surjCompRem (rem \ (l.take c.1).toFinset)
            false b1 (!b2) r s (t - 1) else 0))) := by
  generalize permRow (mulBits false b1 b2) rem = row at h ⊢
  subst h; rfl

/-- Helper: `blockB (rem \ S) b2' = blockB rem b2'` when `S ⊆ {0, 1}`. -/
private lemma blockB_sdiff_A (rem S : Finset (Fin 4)) (hS : ∀ x ∈ S, x.1 < 2) (b2' : Bool) :
    blockB (rem \ S) b2' = blockB rem b2' := by
  unfold blockB
  refine List.filter_congr fun x hx => ?_
  have hx2 : 2 ≤ x.1 := by
    cases b2' <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> decide
  have hxS : x ∉ S := fun h => by have := hS x h; omega
  simp [Finset.mem_sdiff, hxS]

/-- Helper: if `blockA rem b1 = []`, then `blockA (rem \ S) b1' = []`. -/
private lemma blockA_empty_of_empty (rem S : Finset (Fin 4)) (b1 b1' : Bool)
    (hA : blockA rem b1 = []) : blockA (rem \ S) b1' = [] := by
  have hAs := blockA_spec rem b1
  cases h1 : blockA (rem \ S) b1' with
  | nil => rfl
  | cons x _ =>
    have hx := (blockA_spec (rem \ S) b1').2.1 x (by rw [h1]; simp)
    exact absurd (hAs.2.2.1 x (Finset.mem_sdiff.mp hx.1).1 hx.2) (by rw [hA]; simp)

/-- Helper: if `blockB rem b2 = []`, then `blockB (rem \ S) b2' = []`. -/
private lemma blockB_empty_of_empty (rem S : Finset (Fin 4)) (b2 b2' : Bool)
    (hB : blockB rem b2 = []) : blockB (rem \ S) b2' = [] := by
  have hBs := blockB_spec rem b2
  cases h1 : blockB (rem \ S) b2' with
  | nil => rfl
  | cons x _ =>
    have hx := (blockB_spec (rem \ S) b2').2.1 x (by rw [h1]; simp)
    exact absurd (hBs.2.2.1 x (Finset.mem_sdiff.mp hx.1).1 hx.2) (by rw [hB]; simp)

/-- Helper: if `blockB rem b2 = [c]`, then `blockB rem b2' = [c]`. -/
private lemma blockB_singleton_any (rem : Finset (Fin 4)) (b2 b2' : Bool) (c : Fin 4)
    (hB : blockB rem b2 = [c]) : blockB rem b2' = [c] := by
  have hBs := blockB_spec rem b2
  have hc_sp := hBs.2.1 c (by rw [hB]; simp)
  have hmem : ∀ x, x ∈ blockB rem b2' ↔ x = c := fun x => by
    constructor
    · intro hx
      have := (blockB_spec rem b2').2.1 x hx
      have := hBs.2.2.1 x this.1 this.2; rw [hB] at this; simpa using this
    · intro hx; rw [hx]; exact (blockB_spec rem b2').2.2.1 c hc_sp.1 hc_sp.2
  cases h1 : blockB rem b2' with
  | nil => exact absurd ((hmem c).mpr rfl) (by rw [h1]; simp)
  | cons x xs =>
    have hxc : x = c := (hmem x).mp (by rw [h1]; simp)
    rw [hxc] at h1 ⊢
    cases xs with
    | nil => rfl
    | cons y _ =>
      have hyc : y = c := (hmem y).mp (by rw [h1]; simp)
      rw [hyc] at h1
      have hnd := (blockB_spec rem b2').2.2.2; rw [h1] at hnd; simp at hnd

/-- Helper: if `blockA rem b1 = [a]`, then `blockA rem b1' = [a]`. -/
private lemma blockA_singleton_any (rem : Finset (Fin 4)) (b1 b1' : Bool) (a : Fin 4)
    (hA : blockA rem b1 = [a]) : blockA rem b1' = [a] := by
  have hAs := blockA_spec rem b1
  have ha_sp := hAs.2.1 a (by rw [hA]; simp)
  have hmem : ∀ x, x ∈ blockA rem b1' ↔ x = a := fun x => by
    constructor
    · intro hx
      have := (blockA_spec rem b1').2.1 x hx
      have := hAs.2.2.1 x this.1 this.2; rw [hA] at this; simpa using this
    · intro hx; rw [hx]; exact (blockA_spec rem b1').2.2.1 a ha_sp.1 ha_sp.2
  cases h1 : blockA rem b1' with
  | nil => exact absurd ((hmem a).mpr rfl) (by rw [h1]; simp)
  | cons x xs =>
    have hxa : x = a := (hmem x).mp (by rw [h1]; simp)
    rw [hxa] at h1 ⊢
    cases xs with
    | nil => rfl
    | cons y _ =>
      have hya : y = a := (hmem y).mp (by rw [h1]; simp)
      rw [hya] at h1
      have hnd := (blockA_spec rem b1').2.2.2; rw [h1] at hnd; simp at hnd

/-- Helper: if `blockB rem b2 = [c, d]`, then `blockB rem (!b2) = [d, c]`. -/
private lemma blockB_pair_flip (rem : Finset (Fin 4)) (b2 : Bool) (c d : Fin 4)
    (hB : blockB rem b2 = [c, d]) : blockB rem (!b2) = [d, c] := by
  unfold blockB at hB ⊢
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, Bool.not_false] at hB ⊢
    by_cases h2 : (2 : Fin 4) ∈ rem <;> by_cases h3 : (3 : Fin 4) ∈ rem <;> simp_all
  · simp only [↓reduceIte, List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true] at hB ⊢
    by_cases h2 : (2 : Fin 4) ∈ rem <;> by_cases h3 : (3 : Fin 4) ∈ rem <;> simp_all

/-- Helper: if `blockA rem b1 = [a, b]`, then `blockA rem (!b1) = [b, a]`. -/
private lemma blockA_pair_flip (rem : Finset (Fin 4)) (b1 : Bool) (a b : Fin 4)
    (hA : blockA rem b1 = [a, b]) : blockA rem (!b1) = [b, a] := by
  unfold blockA at hA ⊢
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, Bool.not_false] at hA ⊢
    by_cases h0 : (0 : Fin 4) ∈ rem <;> by_cases h1 : (1 : Fin 4) ∈ rem <;> simp_all
  · simp only [↓reduceIte, List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true] at hA ⊢
    by_cases h0 : (0 : Fin 4) ∈ rem <;> by_cases h1 : (1 : Fin 4) ∈ rem <;> simp_all

/-- Helper: if `blockB rem b2 = [c, d]` and `c ∈ S`, `d ∉ S`, then `blockB (rem \ S) b2' = [d]`. -/
private lemma blockB_pair_rm_fst (rem S : Finset (Fin 4)) (b2 b2' : Bool) (c d : Fin 4)
    (hB : blockB rem b2 = [c, d]) (hcS : c ∈ S) (hdS : d ∉ S) :
    blockB (rem \ S) b2' = [d] := by
  have hBs := blockB_spec rem b2
  have hd_sp := hBs.2.1 d (by rw [hB]; simp)
  have hmem : ∀ x, x ∈ blockB (rem \ S) b2' ↔ x = d := fun x => by
    constructor
    · intro hx
      have h1 := (blockB_spec (rem \ S) b2').2.1 x hx
      have h2 := hBs.2.2.1 x (Finset.mem_sdiff.mp h1.1).1 h1.2
      rw [hB] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact absurd hcS (Finset.mem_sdiff.mp h1.1).2
      · rfl
    · intro hx; rw [hx]
      exact (blockB_spec (rem \ S) b2').2.2.1 d (Finset.mem_sdiff.mpr ⟨hd_sp.1, hdS⟩) hd_sp.2
  cases h1 : blockB (rem \ S) b2' with
  | nil => exact absurd ((hmem d).mpr rfl) (by rw [h1]; simp)
  | cons x xs =>
    have hxd : x = d := (hmem x).mp (by rw [h1]; simp)
    rw [hxd] at h1 ⊢
    cases xs with
    | nil => rfl
    | cons y _ =>
      have hyd : y = d := (hmem y).mp (by rw [h1]; simp)
      rw [hyd] at h1
      have hnd := (blockB_spec (rem \ S) b2').2.2.2; rw [h1] at hnd; simp at hnd

/-- Helper: if `blockA rem b1 = [a, b]` and `a ∈ S`, `b ∉ S`, then `blockA (rem \ S) b1' = [b]`. -/
private lemma blockA_pair_rm_fst (rem S : Finset (Fin 4)) (b1 b1' : Bool) (a b : Fin 4)
    (hA : blockA rem b1 = [a, b]) (haS : a ∈ S) (hbS : b ∉ S) :
    blockA (rem \ S) b1' = [b] := by
  have hAs := blockA_spec rem b1
  have hb_sp := hAs.2.1 b (by rw [hA]; simp)
  have hmem : ∀ x, x ∈ blockA (rem \ S) b1' ↔ x = b := fun x => by
    constructor
    · intro hx
      have h1 := (blockA_spec (rem \ S) b1').2.1 x hx
      have h2 := hAs.2.2.1 x (Finset.mem_sdiff.mp h1.1).1 h1.2
      rw [hA] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact absurd haS (Finset.mem_sdiff.mp h1.1).2
      · rfl
    · intro hx; rw [hx]
      exact (blockA_spec (rem \ S) b1').2.2.1 b (Finset.mem_sdiff.mpr ⟨hb_sp.1, hbS⟩) hb_sp.2
  cases h1 : blockA (rem \ S) b1' with
  | nil => exact absurd ((hmem b).mpr rfl) (by rw [h1]; simp)
  | cons x xs =>
    have hxb : x = b := (hmem x).mp (by rw [h1]; simp)
    rw [hxb] at h1 ⊢
    cases xs with
    | nil => rfl
    | cons y _ =>
      have hyb : y = b := (hmem y).mp (by rw [h1]; simp)
      rw [hyb] at h1
      have hnd := (blockA_spec (rem \ S) b1').2.2.2; rw [h1] at hnd; simp at hnd

/-- Shape 1 of `surjCompRem_rec_false`: `blockA rem b1 = []`. -/
private lemma surjCompRem_rec_false_A0 (rem : Finset (Fin 4)) (b1 b2 : Bool) (r s t : ℕ)
    (hpos : 0 < r + s + t) (hA : blockA rem b1 = []) :
    surjCompRem rem false b1 b2 r s t =
      ∑ c : Fin (permRow (mulBits false b1 b2) rem).length,
        surjProjRem rem (prependRaw ((permRow (mulBits false b1 b2) rem).take (c.1 + 1))
          ((if 0 < r then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              true b1 b2 (r - 1) s t else 0) +
           (if 0 < s then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false (!b1) b2 r (s - 1) t else 0) +
           (if 0 < t then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false b1 (!b2) r s (t - 1) else 0))) := by
  have hrow := permRow_mulBits rem false b1 b2
  simp only [Bool.false_eq_true, ↓reduceIte, hA, List.nil_append] at hrow
  have hBs := blockB_spec rem b2
  cases hB : blockB rem b2 with
  | nil =>
    rw [sum_fin_row_eq (hrow.trans hB)]
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB]; rfl
  | cons c cs =>
    cases cs with
    | nil =>
      rw [sum_fin_row_eq (hrow.trans hB)]
      change _ = ∑ idx : Fin 1, _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, List.take_zero, List.toFinset_nil, Finset.sdiff_empty,
        List.take_succ_cons, LinearMap.map_add]
      have hlhs : surjCompRem rem false b1 b2 r s t = 0 := by
        unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB]; dsimp only
        rw [if_neg (by omega)]; rfl
      rw [hlhs]
      have hhd : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') rem).head? = some ([c].getLast (by simp)) := by
        intro b0' b1' b2'
        rw [permRow_mulBits, show blockA rem b1' = [] by simpa using blockA_empty_of_empty rem ∅ b1 b1' hA,
          blockB_singleton_any rem b2 b2' c hB]
        cases b0' <;> rfl
      have k0 : surjProjRem rem (prependRaw [c] (if 0 < r then surjCompRem rem true b1 b2 (r - 1) s t else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem rem [c] (by simp) true b1 b2 _ _ _ (hhd true b1 b2); simp
      have k1 : surjProjRem rem (prependRaw [c] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem rem [c] (by simp) false (!b1) b2 _ _ _ (hhd false (!b1) b2); simp
      have k2 : surjProjRem rem (prependRaw [c] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem rem [c] (by simp) false b1 (!b2) _ _ _ (hhd false b1 (!b2)); simp
      rw [k0, k1, k2]; simp
    | cons d ds =>
      cases ds with
      | nil =>
        have hcd : c ≠ d := by have := hBs.2.2.2; rw [hB] at this; simp at this; exact this
        have hB_flip := blockB_pair_flip rem b2 c d hB
        rw [sum_fin_row_eq (hrow.trans hB)]
        change _ = ∑ idx : Fin 2, _
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, List.take_zero, List.take_succ_cons,
          List.toFinset_nil, List.toFinset_cons, Finset.sdiff_empty, insert_emptyc_eq,
          LinearMap.map_add]
        -- idx = 1: rem \ {c} has A' = [], B' = [d], all 3 killed
        have hhd1 : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') (rem \ {c})).head? = some ([c, d].getLast (by simp)) := by
          intro b0' b1' b2'
          rw [permRow_mulBits, blockA_empty_of_empty rem {c} b1 b1' hA,
            blockB_pair_rm_fst rem {c} b2 b2' c d hB (by simp) (by simp [hcd.symm])]
          cases b0' <;> rfl
        have j1_0 : surjProjRem rem (prependRaw [c, d] (if 0 < r then surjCompRem (rem \ {c}) true b1 b2 (r - 1) s t else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [c, d] (by simp) true b1 b2 _ _ _ (hhd1 true b1 b2); simp
        have j1_1 : surjProjRem rem (prependRaw [c, d] (if 0 < s then surjCompRem (rem \ {c}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [c, d] (by simp) false (!b1) b2 _ _ _ (hhd1 false (!b1) b2); simp
        have j1_2 : surjProjRem rem (prependRaw [c, d] (if 0 < t then surjCompRem (rem \ {c}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [c, d] (by simp) false b1 (!b2) _ _ _ (hhd1 false b1 (!b2)); simp
        rw [j1_0, j1_1, j1_2, zero_add, zero_add, add_zero]
        -- idx = 0: r and s branches killed
        have j0_0 : surjProjRem rem (prependRaw [c] (if 0 < r then surjCompRem rem true b1 b2 (r - 1) s t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [c] (by simp) true b1 b2 _ _ _ (by
              rw [permRow_mulBits, hA, hB]; rfl)
          · simp
        have j0_1 : surjProjRem rem (prependRaw [c] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [c] (by simp) false (!b1) b2 _ _ _ (by
              rw [permRow_mulBits, show blockA rem (!b1) = [] by simpa using blockA_empty_of_empty rem ∅ b1 (!b1) hA, hB]; rfl)
          · simp
        rw [j0_0, j0_1, zero_add, zero_add]
        by_cases hrt : r = 0 ∧ s = 0
        · rcases hrt with ⟨rfl, rfl⟩
          have ht : 0 < t := by omega
          rw [if_pos ht]
          unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB, hB_flip]; dsimp only
          simp only [true_and, ↓reduceIte, prependRaw_wordsChain, List.map_singleton, List.singleton_append]
          rw [show c :: altWord d c (t - 1 + 2) = altWord c d (t + 2) by
            have hte : t - 1 + 2 = t + 1 := by omega
            rw [hte]; rfl]
          rw [surjProjRem_wordsChain_of_good]
          intro w hw; simp only [List.mem_singleton] at hw; subst hw
          exact surjCompWords_good rem false b1 b2 0 0 t _ (by unfold surjCompWords; dsimp only; rw [hA, hB]; simp)
        · unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB, hB_flip]; dsimp only
          rw [if_neg hrt]
          split_ifs with ht <;> simp [hrt, wordsChain_nil]
      | cons _ _ => exact absurd (by rw [hB]; simp : 3 ≤ (blockB rem b2).length) (by have := hBs.1; omega)

/-- Shape 2 of `surjCompRem_rec_false`: `blockA rem b1 = [a]`. -/
private lemma surjCompRem_rec_false_A1 (rem : Finset (Fin 4)) (b1 b2 : Bool) (r s t : ℕ)
    (hpos : 0 < r + s + t) (a : Fin 4) (hA : blockA rem b1 = [a]) :
    surjCompRem rem false b1 b2 r s t =
      ∑ c : Fin (permRow (mulBits false b1 b2) rem).length,
        surjProjRem rem (prependRaw ((permRow (mulBits false b1 b2) rem).take (c.1 + 1))
          ((if 0 < r then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              true b1 b2 (r - 1) s t else 0) +
           (if 0 < s then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false (!b1) b2 r (s - 1) t else 0) +
           (if 0 < t then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false b1 (!b2) r s (t - 1) else 0))) := by
  have hrow := permRow_mulBits rem false b1 b2
  simp only [Bool.false_eq_true, ↓reduceIte, hA] at hrow
  have hAs := blockA_spec rem b1
  have hBs := blockB_spec rem b2
  have ha_sp := hAs.2.1 a (by rw [hA]; simp)
  have hA_rm_a : ∀ (S : Finset (Fin 4)), a ∈ S → ∀ b1', blockA (rem \ S) b1' = [] := fun S haS b1' => by
    cases h1 : blockA (rem \ S) b1' with
    | nil => rfl
    | cons x _ =>
      have hx := (blockA_spec (rem \ S) b1').2.1 x (by rw [h1]; simp)
      have hxa : x = a := by
        have := hAs.2.2.1 x (Finset.mem_sdiff.mp hx.1).1 hx.2; rw [hA] at this; simpa using this
      subst hxa; exact absurd haS (Finset.mem_sdiff.mp hx.1).2
  have hB_rm_a : ∀ b2', blockB (rem \ {a}) b2' = blockB rem b2' :=
    blockB_sdiff_A rem {a} (fun x hx => by simp at hx; subst hx; exact ha_sp.2)
  cases hB : blockB rem b2 with
  | nil =>
    rw [sum_fin_row_eq (by rw [hrow, hB]; rfl : permRow (mulBits false b1 b2) rem = [a])]
    change _ = ∑ idx : Fin 1, _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, List.take_zero, List.toFinset_nil, Finset.sdiff_empty,
      List.take_succ_cons, LinearMap.map_add]
    have hlhs : surjCompRem rem false b1 b2 r s t = 0 := by
      unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB]; dsimp only
      rw [if_neg (by omega)]; rfl
    rw [hlhs]
    have hhd : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') rem).head? = some ([a].getLast (by simp)) := by
      intro b0' b1' b2'
      rw [permRow_mulBits, blockA_singleton_any rem b1 b1' a hA,
        show blockB rem b2' = [] by simpa using blockB_empty_of_empty rem ∅ b2 b2' hB]
      cases b0' <;> rfl
    have k0 : surjProjRem rem (prependRaw [a] (if 0 < r then surjCompRem rem true b1 b2 (r - 1) s t else 0)) = 0 := by
      split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) true b1 b2 _ _ _ (hhd true b1 b2); simp
    have k1 : surjProjRem rem (prependRaw [a] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0)) = 0 := by
      split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false (!b1) b2 _ _ _ (hhd false (!b1) b2); simp
    have k2 : surjProjRem rem (prependRaw [a] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
      split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false b1 (!b2) _ _ _ (hhd false b1 (!b2)); simp
    rw [k0, k1, k2]; simp
  | cons c cs =>
    cases cs with
    | nil =>
      rw [sum_fin_row_eq (by rw [hrow, hB]; rfl : permRow (mulBits false b1 b2) rem = [a, c])]
      change _ = ∑ idx : Fin 2, _
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, List.take_zero, List.take_succ_cons,
        List.toFinset_nil, List.toFinset_cons, Finset.sdiff_empty, insert_emptyc_eq,
        LinearMap.map_add]
      -- idx = 1: all 3 killed
      have hhd1 : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') (rem \ {a})).head? = some ([a, c].getLast (by simp)) := by
        intro b0' b1' b2'
        rw [permRow_mulBits, hA_rm_a {a} (by simp), hB_rm_a, blockB_singleton_any rem b2 b2' c hB]
        cases b0' <;> rfl
      have j1_0 : surjProjRem rem (prependRaw [a, c] (if 0 < r then surjCompRem (rem \ {a}) true b1 b2 (r - 1) s t else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c] (by simp) true b1 b2 _ _ _ (hhd1 true b1 b2); simp
      have j1_1 : surjProjRem rem (prependRaw [a, c] (if 0 < s then surjCompRem (rem \ {a}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c] (by simp) false (!b1) b2 _ _ _ (hhd1 false (!b1) b2); simp
      have j1_2 : surjProjRem rem (prependRaw [a, c] (if 0 < t then surjCompRem (rem \ {a}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c] (by simp) false b1 (!b2) _ _ _ (hhd1 false b1 (!b2)); simp
      rw [j1_0, j1_1, j1_2, zero_add, zero_add, add_zero]
      -- idx = 0: s and t killed
      have j0_1 : surjProjRem rem (prependRaw [a] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0)) = 0 := by
        split_ifs
        · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false (!b1) b2 _ _ _ (by
            rw [permRow_mulBits, blockA_singleton_any rem b1 (!b1) a hA]; rfl)
        · simp
      have j0_2 : surjProjRem rem (prependRaw [a] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
        split_ifs
        · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false b1 (!b2) _ _ _ (by
            rw [permRow_mulBits, hA]; rfl)
        · simp
      rw [j0_1, j0_2, add_zero, add_zero]
      by_cases hst : 0 < s ∨ 0 < t
      · unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB]; dsimp only
        simp only [true_and, hst, ↓reduceIte, wordsChain_nil]
        split_ifs <;> simp
      · have hr : 0 < r := by omega
        rw [if_pos hr]
        unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB]; dsimp only
        simp only [true_and, hst, ↓reduceIte, Bool.false_eq_true, prependRaw_wordsChain]
        have hdiv1 : (r + 1) / 2 = (r - 1) / 2 + 1 := by omega
        have hdiv2 : r / 2 = (r - 1 + 1) / 2 := by omega
        rw [hdiv1, hdiv2]
        have hlist : ((surjSplits ((r - 1) / 2) [a]).flatMap fun spA =>
            (surjSplits ((r - 1 + 1) / 2) [c]).map fun spB => interleave true spA spB).map ([a] ++ ·) =
          (surjSplits ((r - 1) / 2 + 1) [a]).flatMap fun spA =>
            (surjSplits ((r - 1 + 1) / 2) [c]).map fun spB => interleave false spA spB := by
          simp [surjSplits, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, interleave]
        rw [hlist, surjProjRem_wordsChain_of_good]
        intro w hw
        have := surjCompWords_good rem false b1 b2 r s t w
        unfold surjCompWords at this; dsimp only at this; rw [hA, hB] at this; dsimp only at this
        simp only [true_and, hst, ↓reduceIte, Bool.false_eq_true, hdiv1, hdiv2] at this
        exact this hw
    | cons d ds =>
      cases ds with
      | nil =>
        have hcd : c ≠ d := by have := hBs.2.2.2; rw [hB] at this; simp at this; exact this
        have hda : d ≠ a := by have := hBs.2.1 d (by rw [hB]; simp); intro h; subst h; omega
        have hB_flip := blockB_pair_flip rem b2 c d hB
        rw [sum_fin_row_eq (by rw [hrow, hB]; rfl : permRow (mulBits false b1 b2) rem = [a, c, d])]
        change _ = ∑ idx : Fin 3, _
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.take_zero, List.take_succ_cons,
          List.toFinset_nil, List.toFinset_cons, Finset.sdiff_empty, insert_emptyc_eq,
          LinearMap.map_add]
        -- idx = 2: rem \ {a, c} has A' = [], B' = [d], all 3 killed
        have hhd2 : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') (rem \ {a, c})).head? = some ([a, c, d].getLast (by simp)) := by
          intro b0' b1' b2'
          rw [permRow_mulBits, hA_rm_a {a, c} (by simp),
            blockB_pair_rm_fst rem {a, c} b2 b2' c d hB (by simp) (by simp [hda, hcd.symm])]
          cases b0' <;> rfl
        have j2_0 : surjProjRem rem (prependRaw [a, c, d] (if 0 < r then surjCompRem (rem \ {a, c}) true b1 b2 (r - 1) s t else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c, d] (by simp) true b1 b2 _ _ _ (hhd2 true b1 b2); simp
        have j2_1 : surjProjRem rem (prependRaw [a, c, d] (if 0 < s then surjCompRem (rem \ {a, c}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c, d] (by simp) false (!b1) b2 _ _ _ (hhd2 false (!b1) b2); simp
        have j2_2 : surjProjRem rem (prependRaw [a, c, d] (if 0 < t then surjCompRem (rem \ {a, c}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c, d] (by simp) false b1 (!b2) _ _ _ (hhd2 false b1 (!b2)); simp
        rw [j2_0, j2_1, j2_2, zero_add, zero_add, add_zero]
        -- idx = 1: r and s killed
        have j1_0 : surjProjRem rem (prependRaw [a, c] (if 0 < r then surjCompRem (rem \ {a}) true b1 b2 (r - 1) s t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c] (by simp) true b1 b2 _ _ _ (by
              rw [permRow_mulBits, hA_rm_a {a} (by simp), hB_rm_a, hB]; rfl)
          · simp
        have j1_1 : surjProjRem rem (prependRaw [a, c] (if 0 < s then surjCompRem (rem \ {a}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, c] (by simp) false (!b1) b2 _ _ _ (by
              rw [permRow_mulBits, hA_rm_a {a} (by simp), hB_rm_a, hB]; rfl)
          · simp
        rw [j1_0, j1_1, zero_add, zero_add]
        -- idx = 0: s and t killed
        have j0_1 : surjProjRem rem (prependRaw [a] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false (!b1) b2 _ _ _ (by
              rw [permRow_mulBits, blockA_singleton_any rem b1 (!b1) a hA]; rfl)
          · simp
        have j0_2 : surjProjRem rem (prependRaw [a] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false b1 (!b2) _ _ _ (by
              rw [permRow_mulBits, hA]; rfl)
          · simp
        rw [j0_1, j0_2, add_zero, add_zero]
        by_cases hs : 0 < s
        · unfold surjCompRem surjCompWords; dsimp only
          rw [hA, hB, hA_rm_a {a} (by simp), hB_rm_a, hB_flip]; dsimp only
          simp only [true_and, hs, true_or, ↓reduceIte, wordsChain_nil]
          have hne0 : ¬ (r = 0 ∧ s = 0) := by omega
          split_ifs <;> simp [hne0, wordsChain_nil]
        · have hs0 : s = 0 := by omega
          subst hs0
          by_cases hr : 0 < r
          · rw [if_pos hr]
            have h1_zero : surjProjRem rem (prependRaw [a, c] (if 0 < t then surjCompRem (rem \ {a}) false b1 (!b2) r 0 (t - 1) else 0)) = 0 := by
              split_ifs
              · unfold surjCompRem surjCompWords; dsimp only
                rw [hA_rm_a {a} (by simp), hB_rm_a, hB_flip]; dsimp only
                rw [if_neg (by omega)]; simp [wordsChain_nil]
              · simp
            rw [h1_zero, add_zero]
            unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB]; dsimp only
            simp only [true_and, lt_irrefl, List.cons_ne_nil, false_and, or_self, ↓reduceIte,
              Bool.false_eq_true, prependRaw_wordsChain]
            have hdiv1 : (r + 1) / 2 = (r - 1) / 2 + 1 := by omega
            have hdiv2 : r / 2 = (r - 1 + 1) / 2 := by omega
            rw [hdiv1, hdiv2]
            have hlist : ((surjSplits ((r - 1) / 2) [a]).flatMap fun spA =>
                (surjSplits ((r - 1 + 1) / 2) (altWord c d (t + 2))).map fun spB => interleave true spA spB).map ([a] ++ ·) =
              (surjSplits ((r - 1) / 2 + 1) [a]).flatMap fun spA =>
                (surjSplits ((r - 1 + 1) / 2) (altWord c d (t + 2))).map fun spB => interleave false spA spB := by
              simp [surjSplits, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, interleave]
            rw [hlist, surjProjRem_wordsChain_of_good]
            intro w hw
            have := surjCompWords_good rem false b1 b2 r 0 t w
            unfold surjCompWords at this; dsimp only at this; rw [hA, hB] at this; dsimp only at this
            simp only [true_and, lt_irrefl, List.cons_ne_nil, false_and, or_self, ↓reduceIte,
              Bool.false_eq_true, hdiv1, hdiv2] at this
            exact this hw
          · have hr0 : r = 0 := by omega
            subst hr0
            have ht : 0 < t := by omega
            rw [if_neg (lt_irrefl 0), LinearMap.map_zero, LinearMap.map_zero, zero_add, if_pos ht]
            unfold surjCompRem surjCompWords; dsimp only
            rw [hA, hB, hA_rm_a {a} (by simp), hB_rm_a, hB_flip]; dsimp only
            simp only [true_and, lt_irrefl, List.cons_ne_nil, false_and, or_self, ↓reduceIte,
              Bool.false_eq_true, Nat.zero_div, prependRaw_wordsChain, List.map_singleton]
            have hlen : t - 1 + 2 = t + 1 := by omega
            have hword : [a, c] ++ altWord d c (t - 1 + 2) = a :: altWord c d (t + 2) := by rw [hlen]; rfl
            have hsing : ((surjSplits 0 [a]).flatMap fun spA =>
                (surjSplits 0 (altWord c d (t + 2))).map fun spB => interleave false spA spB) =
                [a :: altWord c d (t + 2)] := by simp [surjSplits, altWord, interleave]
            rw [hword, hsing, surjProjRem_wordsChain_of_good]
            intro w hw
            have := surjCompWords_good rem false b1 b2 0 0 t w
            unfold surjCompWords at this; dsimp only at this; rw [hA, hB] at this; dsimp only at this
            simp only [true_and, lt_irrefl, List.cons_ne_nil, false_and, or_self, ↓reduceIte,
              Bool.false_eq_true, Nat.zero_div, hsing] at this
            exact this hw
      | cons _ _ => exact absurd (by rw [hB]; simp : 3 ≤ (blockB rem b2).length) (by have := hBs.1; omega)

/-- Shape 3 of `surjCompRem_rec_false`: `blockA rem b1 = [a, b]`. -/
private lemma surjCompRem_rec_false_A2 (rem : Finset (Fin 4)) (b1 b2 : Bool) (r s t : ℕ)
    (hpos : 0 < r + s + t) (a b : Fin 4) (hA : blockA rem b1 = [a, b]) :
    surjCompRem rem false b1 b2 r s t =
      ∑ c : Fin (permRow (mulBits false b1 b2) rem).length,
        surjProjRem rem (prependRaw ((permRow (mulBits false b1 b2) rem).take (c.1 + 1))
          ((if 0 < r then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              true b1 b2 (r - 1) s t else 0) +
           (if 0 < s then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false (!b1) b2 r (s - 1) t else 0) +
           (if 0 < t then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false b1 (!b2) r s (t - 1) else 0))) := by
  have hrow := permRow_mulBits rem false b1 b2
  simp only [Bool.false_eq_true, ↓reduceIte, hA] at hrow
  have hAs := blockA_spec rem b1
  have hBs := blockB_spec rem b2
  have hab : a ≠ b := by have := hAs.2.2.2; rw [hA] at this; simp at this; exact this
  have ha_sp := hAs.2.1 a (by rw [hA]; simp)
  have hb_sp := hAs.2.1 b (by rw [hA]; simp)
  have hA_flip := blockA_pair_flip rem b1 a b hA
  have hA_rm_a : ∀ b1', blockA (rem \ {a}) b1' = [b] := fun b1' =>
    blockA_pair_rm_fst rem {a} b1 b1' a b hA (by simp) (by simp [hab.symm])
  have hA_rm_ab : ∀ (S : Finset (Fin 4)), a ∈ S → b ∈ S → ∀ b1', blockA (rem \ S) b1' = [] :=
    fun S haS hbS b1' => by
      cases h1 : blockA (rem \ S) b1' with
      | nil => rfl
      | cons x _ =>
        have hx := (blockA_spec (rem \ S) b1').2.1 x (by rw [h1]; simp)
        have h2 := hAs.2.2.1 x (Finset.mem_sdiff.mp hx.1).1 hx.2
        rw [hA] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact absurd haS (Finset.mem_sdiff.mp hx.1).2
        · exact absurd hbS (Finset.mem_sdiff.mp hx.1).2
  have hB_rm_a : ∀ b2', blockB (rem \ {a}) b2' = blockB rem b2' :=
    blockB_sdiff_A rem {a} (fun x hx => by simp at hx; subst hx; exact ha_sp.2)
  have hB_rm_ab : ∀ b2', blockB (rem \ {a, b}) b2' = blockB rem b2' :=
    blockB_sdiff_A rem {a, b} (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact ha_sp.2; exact hb_sp.2)
  cases hB : blockB rem b2 with
  | nil =>
    rw [sum_fin_row_eq (by rw [hrow, hB]; rfl : permRow (mulBits false b1 b2) rem = [a, b])]
    change _ = ∑ idx : Fin 2, _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, List.take_zero, List.take_succ_cons,
      List.toFinset_nil, List.toFinset_cons, Finset.sdiff_empty, insert_emptyc_eq,
      LinearMap.map_add]
    have hhd1 : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') (rem \ {a})).head? = some ([a, b].getLast (by simp)) := by
      intro b0' b1' b2'
      rw [permRow_mulBits, hA_rm_a b1', hB_rm_a,
        show blockB rem b2' = [] by simpa using blockB_empty_of_empty rem ∅ b2 b2' hB]
      cases b0' <;> rfl
    have j1_0 : surjProjRem rem (prependRaw [a, b] (if 0 < r then surjCompRem (rem \ {a}) true b1 b2 (r - 1) s t else 0)) = 0 := by
      split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) true b1 b2 _ _ _ (hhd1 true b1 b2); simp
    have j1_1 : surjProjRem rem (prependRaw [a, b] (if 0 < s then surjCompRem (rem \ {a}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
      split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) false (!b1) b2 _ _ _ (hhd1 false (!b1) b2); simp
    have j1_2 : surjProjRem rem (prependRaw [a, b] (if 0 < t then surjCompRem (rem \ {a}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
      split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) false b1 (!b2) _ _ _ (hhd1 false b1 (!b2)); simp
    rw [j1_0, j1_1, j1_2, zero_add, zero_add, add_zero]
    have j0_0 : surjProjRem rem (prependRaw [a] (if 0 < r then surjCompRem rem true b1 b2 (r - 1) s t else 0)) = 0 := by
      split_ifs
      · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) true b1 b2 _ _ _ (by
          rw [permRow_mulBits, hA, hB]; rfl)
      · simp
    have j0_2 : surjProjRem rem (prependRaw [a] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
      split_ifs
      · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false b1 (!b2) _ _ _ (by
          rw [permRow_mulBits, hA]; rfl)
      · simp
    rw [j0_0, zero_add, j0_2, add_zero]
    by_cases hrt : r = 0 ∧ t = 0
    · rcases hrt with ⟨rfl, rfl⟩
      have hs : 0 < s := by omega
      rw [if_pos hs]
      unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB, hA_flip]; dsimp only
      simp only [true_and, ↓reduceIte, prependRaw_wordsChain, List.map_singleton, List.singleton_append]
      rw [show a :: altWord b a (s - 1 + 2) = altWord a b (s + 2) by
        have hse : s - 1 + 2 = s + 1 := by omega
        rw [hse]; rfl]
      rw [surjProjRem_wordsChain_of_good]
      intro w hw; simp only [List.mem_singleton] at hw; subst hw
      exact surjCompWords_good rem false b1 b2 0 s 0 _ (by unfold surjCompWords; dsimp only; rw [hA, hB]; simp)
    · unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB, hA_flip]; dsimp only
      rw [if_neg hrt]
      split_ifs with hs <;> simp [hrt, wordsChain_nil]
  | cons c cs =>
    -- Shared helper for `r > 0` when B = c :: cs (length 1 or 2) and `¬ (cs = [] ∧ 0 < t)`
    have hr_pos_combine : ∀ (wB : List (Fin 4))
        (hwB_eq : (match cs with | [] => [c] | d :: _ => altWord c d (t + 2)) = wB)
        (ht_ok : ¬ (cs = [] ∧ 0 < t)) (hr : 0 < r),
        (surjProjRem rem (prependRaw [a] (surjCompRem rem true b1 b2 (r - 1) s t)) +
          surjProjRem rem (prependRaw [a] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0))) +
        surjProjRem rem (prependRaw [a, b] (surjCompRem (rem \ {a}) true b1 b2 (r - 1) s t)) =
        surjCompRem rem false b1 b2 r s t := by
      intro wB hwB_eq ht_ok hr
      have hcs_shape : cs = [] ∨ ∃ d, cs = [d] := by
        cases cs with
        | nil => exact Or.inl rfl
        | cons d ds =>
          cases ds with
          | nil => exact Or.inr ⟨d, rfl⟩
          | cons _ _ => have := hBs.1; rw [hB] at this; simp at this
      have hdiv1 : (r + 1) / 2 = (r - 1) / 2 + 1 := by omega
      have hdiv2 : r / 2 = (r - 1 + 1) / 2 := by omega
      have hscw : ∀ (rem' : Finset (Fin 4)) (b0' b1' b2' : Bool) (r' s' : ℕ)
          (A' : List (Fin 4)), blockA rem' b1' = A' → blockB rem' b2' = c :: cs →
          (A' = [a, b] ∨ A' = [b, a] ∨ A' = [b]) →
          surjCompWords rem' b0' b1' b2' r' s' t =
            match A' with
            | [x, y] =>
              (surjSplits (if b0' = true then r' / 2 else (r' + 1) / 2) (altWord x y (s' + 2))).flatMap
                fun spA => (surjSplits (if b0' = true then (r' + 1) / 2 else r' / 2) wB).map
                  fun spB => interleave b0' spA spB
            | [x] =>
              if 0 < s' then []
              else (surjSplits (if b0' = true then r' / 2 else (r' + 1) / 2) [x]).flatMap
                fun spA => (surjSplits (if b0' = true then (r' + 1) / 2 else r' / 2) wB).map
                  fun spB => interleave b0' spA spB
            | _ => [] := by
        intro rem' b0' b1' b2' r' s' A' hA' hB' hshape
        subst hwB_eq
        rcases hcs_shape with rfl | ⟨d, rfl⟩
        · have ht0 : ¬ 0 < t := fun h => ht_ok ⟨rfl, h⟩
          rcases hshape with rfl | rfl | rfl <;> (unfold surjCompWords; dsimp only; rw [hA', hB']; simp [ht0])
        · rcases hshape with rfl | rfl | rfl <;> (unfold surjCompWords; dsimp only; rw [hA', hB']; simp)
      have hterm_r : surjProjRem rem (prependRaw [a] (surjCompRem rem true b1 b2 (r - 1) s t)) =
          wordsChain (((surjSplits ((r - 1) / 2) (altWord a b (s + 2))).map (fun sp => [a] :: sp)).flatMap
            fun spA => (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave false spA spB) := by
        unfold surjCompRem
        rw [hscw rem true b1 b2 (r - 1) s [a, b] hA hB (Or.inl rfl)]
        simp only [↓reduceIte, prependRaw_wordsChain]
        have hl : ((surjSplits ((r - 1) / 2) (altWord a b (s + 2))).flatMap fun spA =>
            (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave true spA spB).map ([a] ++ ·) =
          ((surjSplits ((r - 1) / 2) (altWord a b (s + 2))).map (fun sp => [a] :: sp)).flatMap fun spA =>
            (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave false spA spB := by
          simp [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, interleave]
        rw [hl, surjProjRem_wordsChain_of_good]
        intro w hw
        have hgood := surjCompWords_good rem false b1 b2 r s t w
        rw [hscw rem false b1 b2 r s [a, b] hA hB (Or.inl rfl)] at hgood
        simp only [↓reduceIte, Bool.false_eq_true, hdiv1, hdiv2] at hgood
        apply hgood
        simp only [List.mem_flatMap, List.mem_map] at hw ⊢
        rcases hw with ⟨spA, ⟨spA', hspA', rfl⟩, spB, hspB, rfl⟩
        refine ⟨[a] :: spA', ?_, spB, hspB, rfl⟩
        change [a] :: spA' ∈ surjSplits ((r - 1) / 2 + 1) (a :: b :: altWord a b s)
        simp only [surjSplits, List.mem_append, List.mem_map]
        exact Or.inl ⟨spA', hspA', rfl⟩
      have hbranch2_eq :
          surjProjRem rem (prependRaw [a] (if 0 < s then surjCompRem rem false (!b1) b2 r (s - 1) t else 0)) +
          surjProjRem rem (prependRaw [a, b] (surjCompRem (rem \ {a}) true b1 b2 (r - 1) s t)) =
          wordsChain (((surjSplits ((r - 1) / 2 + 1) (altWord b a (s + 1))).map
            (fun sp => match sp with | [] => [] | p :: ps => (a :: p) :: ps)).flatMap
            fun spA => (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave false spA spB) := by
        by_cases hs : 0 < s
        · rw [if_pos hs]
          have h1_zero : surjProjRem rem (prependRaw [a, b] (surjCompRem (rem \ {a}) true b1 b2 (r - 1) s t)) = 0 := by
            unfold surjCompRem
            rw [hscw (rem \ {a}) true b1 b2 (r - 1) s [b] (hA_rm_a b1) (by rw [hB_rm_a, hB]) (Or.inr (Or.inr rfl))]
            simp [hs, wordsChain_nil]
          rw [h1_zero, add_zero]
          unfold surjCompRem
          rw [hscw rem false (!b1) b2 r (s - 1) [b, a] hA_flip hB (Or.inr (Or.inl rfl))]
          simp only [↓reduceIte, Bool.false_eq_true, hdiv1, hdiv2, prependRaw_wordsChain]
          have hslen : s - 1 + 2 = s + 1 := by omega
          rw [hslen]
          have hl : ((surjSplits ((r - 1) / 2 + 1) (altWord b a (s + 1))).flatMap fun spA =>
              (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave false spA spB).map ([a] ++ ·) =
            ((surjSplits ((r - 1) / 2 + 1) (altWord b a (s + 1))).map
              (fun sp => match sp with | [] => [] | p :: ps => (a :: p) :: ps)).flatMap fun spA =>
              (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave false spA spB := by
            simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
            refine List.flatMap_congr fun spA hspA => ?_
            refine List.map_congr_left fun spB _ => ?_
            rcases surjSplits_head_piece _ b (altWord a b s) spA hspA with ⟨_, ps, u, rfl, _⟩
            simp [interleave]
          rw [hl, surjProjRem_wordsChain_of_good]
          intro w hw
          have hgood := surjCompWords_good rem false b1 b2 r s t w
          rw [hscw rem false b1 b2 r s [a, b] hA hB (Or.inl rfl)] at hgood
          simp only [↓reduceIte, Bool.false_eq_true, hdiv1, hdiv2] at hgood
          apply hgood
          simp only [List.mem_flatMap, List.mem_map] at hw ⊢
          rcases hw with ⟨spA, ⟨spA', hspA', rfl⟩, spB, hspB, rfl⟩
          refine ⟨_, ?_, spB, hspB, rfl⟩
          change _ ∈ surjSplits ((r - 1) / 2 + 1) (a :: b :: altWord a b s)
          simp only [surjSplits, List.mem_append, List.mem_map]
          exact Or.inr ⟨spA', hspA', rfl⟩
        · have hs0 : s = 0 := by omega
          subst hs0
          rw [if_neg (lt_irrefl 0), LinearMap.map_zero, LinearMap.map_zero, zero_add]
          unfold surjCompRem
          rw [hscw (rem \ {a}) true b1 b2 (r - 1) 0 [b] (hA_rm_a b1) (by rw [hB_rm_a, hB]) (Or.inr (Or.inr rfl))]
          simp only [lt_irrefl, ↓reduceIte, prependRaw_wordsChain]
          have hl : ((surjSplits ((r - 1) / 2) [b]).flatMap fun spA =>
              (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave true spA spB).map ([a, b] ++ ·) =
            ((surjSplits ((r - 1) / 2 + 1) [b]).map
              (fun sp => match sp with | [] => [] | p :: ps => (a :: p) :: ps)).flatMap fun spA =>
              (surjSplits ((r - 1 + 1) / 2) wB).map fun spB => interleave false spA spB := by
            simp [surjSplits_singleton, List.replicate_succ, interleave, List.map_map, Function.comp_def]
          rw [show altWord b a (0 + 1) = [b] from rfl, hl, surjProjRem_wordsChain_of_good]
          intro w hw
          have hgood := surjCompWords_good rem false b1 b2 r 0 t w
          rw [hscw rem false b1 b2 r 0 [a, b] hA hB (Or.inl rfl)] at hgood
          simp only [↓reduceIte, Bool.false_eq_true, hdiv1, hdiv2] at hgood
          apply hgood
          simp only [List.mem_flatMap, List.mem_map] at hw ⊢
          rcases hw with ⟨spA, ⟨spA', hspA', rfl⟩, spB, hspB, rfl⟩
          refine ⟨_, ?_, spB, hspB, rfl⟩
          change _ ∈ surjSplits ((r - 1) / 2 + 1) (a :: b :: [])
          rw [surjSplits, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨spA', hspA', rfl⟩)
      rw [add_assoc, hterm_r, hbranch2_eq, ← wordsChain_flatMap_append]
      unfold surjCompRem
      rw [hscw rem false b1 b2 r s [a, b] hA hB (Or.inl rfl)]
      simp only [↓reduceIte, Bool.false_eq_true, hdiv1, hdiv2]
      congr 2
      rw [show altWord a b (s + 2) = a :: b :: altWord a b s from rfl, surjSplits]
      rfl
    cases cs with
    | nil =>
      -- A = [a, b], B = [c]
      rw [sum_fin_row_eq (by rw [hrow, hB]; rfl : permRow (mulBits false b1 b2) rem = [a, b, c])]
      change _ = ∑ idx : Fin 3, _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.take_zero, List.take_succ_cons,
        List.toFinset_nil, List.toFinset_cons, Finset.sdiff_empty, insert_emptyc_eq,
        LinearMap.map_add]
      -- idx = 2: all 3 killed
      have hhd2 : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') (rem \ {a, b})).head? = some ([a, b, c].getLast (by simp)) := by
        intro b0' b1' b2'
        rw [permRow_mulBits, hA_rm_ab {a, b} (by simp) (by simp), hB_rm_ab,
          blockB_singleton_any rem b2 b2' c hB]
        cases b0' <;> rfl
      have j2_0 : surjProjRem rem (prependRaw [a, b, c] (if 0 < r then surjCompRem (rem \ {a, b}) true b1 b2 (r - 1) s t else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c] (by simp) true b1 b2 _ _ _ (hhd2 true b1 b2); simp
      have j2_1 : surjProjRem rem (prependRaw [a, b, c] (if 0 < s then surjCompRem (rem \ {a, b}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c] (by simp) false (!b1) b2 _ _ _ (hhd2 false (!b1) b2); simp
      have j2_2 : surjProjRem rem (prependRaw [a, b, c] (if 0 < t then surjCompRem (rem \ {a, b}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
        split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c] (by simp) false b1 (!b2) _ _ _ (hhd2 false b1 (!b2)); simp
      rw [j2_0, j2_1, j2_2, zero_add, zero_add, add_zero]
      -- idx = 1: s and t killed; idx = 0: t killed
      have j1_1 : surjProjRem rem (prependRaw [a, b] (if 0 < s then surjCompRem (rem \ {a}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
        split_ifs
        · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) false (!b1) b2 _ _ _ (by
            rw [permRow_mulBits, hA_rm_a (!b1)]; rfl)
        · simp
      have j1_2 : surjProjRem rem (prependRaw [a, b] (if 0 < t then surjCompRem (rem \ {a}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
        split_ifs
        · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) false b1 (!b2) _ _ _ (by
            rw [permRow_mulBits, hA_rm_a b1]; rfl)
        · simp
      have j0_2 : surjProjRem rem (prependRaw [a] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
        split_ifs
        · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false b1 (!b2) _ _ _ (by
            rw [permRow_mulBits, hA]; rfl)
        · simp
      rw [j1_1, j1_2, j0_2, add_zero, add_zero, add_zero]
      by_cases ht : 0 < t
      · unfold surjCompRem surjCompWords; dsimp only
        rw [hA, hB, hA_flip, hA_rm_a b1, hB_rm_a b2, hB]; dsimp only
        simp only [List.cons_ne_nil, false_and, true_and, ht, or_true, ↓reduceIte, wordsChain_nil]
        split_ifs <;> simp
      · by_cases hr : 0 < r
        · rw [if_pos hr, if_pos hr]
          exact (hr_pos_combine [c] rfl (by simp [ht]) hr).symm
        · have hr0 : r = 0 := by omega
          have ht0 : t = 0 := by omega
          subst hr0; subst ht0
          have hs : 0 < s := by omega
          simp only [lt_irrefl, ↓reduceIte, LinearMap.map_zero, zero_add, add_zero, hs]
          unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB, hA_flip]; dsimp only
          simp only [List.cons_ne_nil, false_and, true_and, lt_irrefl, or_self, ↓reduceIte,
            Bool.false_eq_true, Nat.zero_div, prependRaw_wordsChain]
          have hslen : s - 1 + 2 = s + 1 := by omega
          have hsing1 : ((surjSplits 0 (altWord b a (s - 1 + 2))).flatMap fun spA =>
              (surjSplits 0 [c]).map fun spB => interleave false spA spB) =
              [altWord b a (s + 1) ++ [c]] := by
            rw [hslen, show altWord b a (s + 1) = b :: altWord a b s from rfl, surjSplits, surjSplits] <;>
              simp [interleave, altWord]
          have hsing2 : ((surjSplits 0 (altWord a b (s + 2))).flatMap fun spA =>
              (surjSplits 0 [c]).map fun spB => interleave false spA spB) =
              [altWord a b (s + 2) ++ [c]] := by
            rw [show altWord a b (s + 2) = a :: altWord b a (s + 1) from rfl, surjSplits, surjSplits] <;>
              simp [interleave, altWord]
          rw [hsing1, hsing2]
          simp only [List.map_singleton, List.singleton_append, List.cons_append]
          change wordsChain [altWord a b (s + 2) ++ [c]] =
            surjProjRem rem (wordsChain [altWord a b (s + 2) ++ [c]])
          rw [surjProjRem_wordsChain_of_good]
          intro w hw
          have := surjCompWords_good rem false b1 b2 0 s 0 w
          unfold surjCompWords at this; dsimp only at this; rw [hA, hB] at this; dsimp only at this
          simp only [List.cons_ne_nil, false_and, true_and, lt_irrefl, or_self, ↓reduceIte,
            Bool.false_eq_true, Nat.zero_div, hsing2] at this
          exact this hw
    | cons d ds =>
      cases ds with
      | nil =>
        -- A = [a, b], B = [c, d]
        have hcd : c ≠ d := by have := hBs.2.2.2; rw [hB] at this; simp at this; exact this
        have hda : d ≠ a := by have := hBs.2.1 d (by rw [hB]; simp); intro h; subst h; omega
        have hdb : d ≠ b := by have := hBs.2.1 d (by rw [hB]; simp); intro h; subst h; omega
        have hB_flip := blockB_pair_flip rem b2 c d hB
        rw [sum_fin_row_eq (by rw [hrow, hB]; rfl : permRow (mulBits false b1 b2) rem = [a, b, c, d])]
        change _ = ∑ idx : Fin 4, _
        rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
          List.take_zero, List.take_succ_cons, List.toFinset_nil, List.toFinset_cons,
          Finset.sdiff_empty, insert_emptyc_eq, LinearMap.map_add]
        -- idx = 3: rem \ {a, b, c} has A' = [], B' = [d], all 3 killed
        have hhd3 : ∀ b0' b1' b2', (permRow (mulBits b0' b1' b2') (rem \ {a, b, c})).head? = some ([a, b, c, d].getLast (by simp)) := by
          intro b0' b1' b2'
          rw [permRow_mulBits, hA_rm_ab {a, b, c} (by simp) (by simp),
            blockB_pair_rm_fst rem {a, b, c} b2 b2' c d hB (by simp) (by simp [hda, hdb, hcd.symm])]
          cases b0' <;> rfl
        have j3_0 : surjProjRem rem (prependRaw [a, b, c, d] (if 0 < r then surjCompRem (rem \ {a, b, c}) true b1 b2 (r - 1) s t else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c, d] (by simp) true b1 b2 _ _ _ (hhd3 true b1 b2); simp
        have j3_1 : surjProjRem rem (prependRaw [a, b, c, d] (if 0 < s then surjCompRem (rem \ {a, b, c}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c, d] (by simp) false (!b1) b2 _ _ _ (hhd3 false (!b1) b2); simp
        have j3_2 : surjProjRem rem (prependRaw [a, b, c, d] (if 0 < t then surjCompRem (rem \ {a, b, c}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
          split_ifs; exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c, d] (by simp) false b1 (!b2) _ _ _ (hhd3 false b1 (!b2)); simp
        rw [j3_0, j3_1, j3_2, zero_add, zero_add, add_zero]
        -- idx = 2: r and s killed
        have j2_0 : surjProjRem rem (prependRaw [a, b, c] (if 0 < r then surjCompRem (rem \ {a, b}) true b1 b2 (r - 1) s t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c] (by simp) true b1 b2 _ _ _ (by
              rw [permRow_mulBits, hA_rm_ab {a, b} (by simp) (by simp), hB_rm_ab, hB]; rfl)
          · simp
        have j2_1 : surjProjRem rem (prependRaw [a, b, c] (if 0 < s then surjCompRem (rem \ {a, b}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b, c] (by simp) false (!b1) b2 _ _ _ (by
              rw [permRow_mulBits, hA_rm_ab {a, b} (by simp) (by simp), hB_rm_ab, hB]; rfl)
          · simp
        rw [j2_0, j2_1, zero_add, zero_add]
        -- idx = 1: s and t killed; idx = 0: t killed
        have j1_1 : surjProjRem rem (prependRaw [a, b] (if 0 < s then surjCompRem (rem \ {a}) false (!b1) b2 r (s - 1) t else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) false (!b1) b2 _ _ _ (by
              rw [permRow_mulBits, hA_rm_a (!b1)]; rfl)
          · simp
        have j1_2 : surjProjRem rem (prependRaw [a, b] (if 0 < t then surjCompRem (rem \ {a}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem _ [a, b] (by simp) false b1 (!b2) _ _ _ (by
              rw [permRow_mulBits, hA_rm_a b1]; rfl)
          · simp
        have j0_2 : surjProjRem rem (prependRaw [a] (if 0 < t then surjCompRem rem false b1 (!b2) r s (t - 1) else 0)) = 0 := by
          split_ifs
          · exact surjProjRem_prependRaw_surjCompRem_kill rem rem [a] (by simp) false b1 (!b2) _ _ _ (by
              rw [permRow_mulBits, hA]; rfl)
          · simp
        rw [j1_1, j1_2, j0_2, add_zero, add_zero, add_zero]
        by_cases hr : 0 < r
        · rw [if_pos hr, if_pos hr]
          have j2_2 : surjProjRem rem (prependRaw [a, b, c] (if 0 < t then surjCompRem (rem \ {a, b}) false b1 (!b2) r s (t - 1) else 0)) = 0 := by
            split_ifs
            · unfold surjCompRem surjCompWords; dsimp only
              rw [hA_rm_ab {a, b} (by simp) (by simp), hB_rm_ab, hB_flip]; dsimp only
              rw [if_neg (by omega)]; simp [wordsChain_nil]
            · simp
          rw [j2_2, add_zero]
          exact (hr_pos_combine (altWord c d (t + 2)) rfl (by simp) hr).symm
        · have hr0 : r = 0 := by omega
          subst hr0
          simp only [lt_irrefl, ↓reduceIte, LinearMap.map_zero, zero_add, add_zero]
          by_cases hs : 0 < s
          · rw [if_pos hs]
            have j2_2 : surjProjRem rem (prependRaw [a, b, c] (if 0 < t then surjCompRem (rem \ {a, b}) false b1 (!b2) 0 s (t - 1) else 0)) = 0 := by
              split_ifs
              · unfold surjCompRem surjCompWords; dsimp only
                rw [hA_rm_ab {a, b} (by simp) (by simp), hB_rm_ab, hB_flip]; dsimp only
                rw [if_neg (by omega)]; simp [wordsChain_nil]
              · simp
            rw [j2_2, add_zero]
            unfold surjCompRem surjCompWords; dsimp only; rw [hA, hB, hA_flip]; dsimp only
            simp only [List.cons_ne_nil, false_and, or_self, ↓reduceIte, Bool.false_eq_true,
              Nat.zero_div, prependRaw_wordsChain]
            have hslen : s - 1 + 2 = s + 1 := by omega
            have hsing1 : ((surjSplits 0 (altWord b a (s - 1 + 2))).flatMap fun spA =>
                (surjSplits 0 (altWord c d (t + 2))).map fun spB => interleave false spA spB) =
                [altWord b a (s + 1) ++ altWord c d (t + 2)] := by
              rw [hslen, show altWord b a (s + 1) = b :: altWord a b s from rfl,
                show altWord c d (t + 2) = c :: altWord d c (t + 1) from rfl, surjSplits, surjSplits] <;>
                simp [interleave, altWord]
            have hsing2 : ((surjSplits 0 (altWord a b (s + 2))).flatMap fun spA =>
                (surjSplits 0 (altWord c d (t + 2))).map fun spB => interleave false spA spB) =
                [altWord a b (s + 2) ++ altWord c d (t + 2)] := by
              rw [show altWord a b (s + 2) = a :: altWord b a (s + 1) from rfl,
                show altWord c d (t + 2) = c :: altWord d c (t + 1) from rfl, surjSplits, surjSplits] <;>
                simp [interleave, altWord]
            rw [hsing1, hsing2]
            simp only [List.map_singleton, List.singleton_append, List.cons_append]
            change wordsChain [altWord a b (s + 2) ++ altWord c d (t + 2)] =
              surjProjRem rem (wordsChain [altWord a b (s + 2) ++ altWord c d (t + 2)])
            rw [surjProjRem_wordsChain_of_good]
            intro w hw
            have := surjCompWords_good rem false b1 b2 0 s t w
            unfold surjCompWords at this; dsimp only at this; rw [hA, hB] at this; dsimp only at this
            simp only [List.cons_ne_nil, false_and, or_self, ↓reduceIte, Bool.false_eq_true,
              Nat.zero_div, hsing2] at this
            exact this hw
          · have hs0 : s = 0 := by omega
            subst hs0
            have ht : 0 < t := by omega
            rw [if_neg (lt_irrefl 0), LinearMap.map_zero, LinearMap.map_zero, zero_add, if_pos ht]
            unfold surjCompRem surjCompWords; dsimp only
            rw [hA, hB, hA_rm_ab {a, b} (by simp) (by simp), hB_rm_ab, hB_flip]; dsimp only
            simp only [List.cons_ne_nil, false_and, or_self, true_and, ↓reduceIte,
              Bool.false_eq_true, Nat.zero_div, prependRaw_wordsChain, List.map_singleton]
            have htlen : t - 1 + 2 = t + 1 := by omega
            have hword : [a, b, c] ++ altWord d c (t - 1 + 2) = altWord a b 2 ++ altWord c d (t + 2) := by
              rw [htlen]; rfl
            have hsing : ((surjSplits 0 (altWord a b 2)).flatMap fun spA =>
                (surjSplits 0 (altWord c d (t + 2))).map fun spB => interleave false spA spB) =
                [altWord a b 2 ++ altWord c d (t + 2)] := by
              rw [show altWord a b 2 = [a, b] from rfl,
                show altWord c d (t + 2) = c :: altWord d c (t + 1) from rfl, surjSplits, surjSplits] <;>
                simp [interleave, altWord]
            rw [hword, hsing, surjProjRem_wordsChain_of_good]
            intro w hw
            have := surjCompWords_good rem false b1 b2 0 0 t w
            unfold surjCompWords at this; dsimp only at this; rw [hA, hB] at this; dsimp only at this
            simp only [List.cons_ne_nil, false_and, or_self, ↓reduceIte, Bool.false_eq_true,
              Nat.zero_div, hsing] at this
            exact this hw
      | cons _ _ => exact absurd (by rw [hB]; simp : 3 ≤ (blockB rem b2).length) (by have := hBs.1; omega)

private lemma surjCompRem_rec_false (rem : Finset (Fin 4)) (b1 b2 : Bool) (r s t : ℕ)
    (hpos : 0 < r + s + t) :
    surjCompRem rem false b1 b2 r s t =
      ∑ c : Fin (permRow (mulBits false b1 b2) rem).length,
        surjProjRem rem (prependRaw ((permRow (mulBits false b1 b2) rem).take (c.1 + 1))
          ((if 0 < r then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              true b1 b2 (r - 1) s t else 0) +
           (if 0 < s then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false (!b1) b2 r (s - 1) t else 0) +
           (if 0 < t then surjCompRem (rem \ ((permRow (mulBits false b1 b2) rem).take c.1).toFinset)
              false b1 (!b2) r s (t - 1) else 0))) := by
  have hAs := blockA_spec rem b1
  cases hA : blockA rem b1 with
  | nil => exact surjCompRem_rec_false_A0 rem b1 b2 r s t hpos hA
  | cons a as =>
    cases as with
    | nil => exact surjCompRem_rec_false_A1 rem b1 b2 r s t hpos a hA
    | cons b bs =>
      cases bs with
      | nil => exact surjCompRem_rec_false_A2 rem b1 b2 r s t hpos a b hA
      | cons _ _ => exact absurd (by rw [hA]; simp : 3 ≤ (blockA rem b1).length) (by have := hAs.1; omega)

/-- Full recurrence for `surjCompRem` for both `b0 = false` and `b0 = true`
(the `b0 = true` case follows by `swapBlock` symmetry). -/
private lemma surjCompRem_rec (rem : Finset (Fin 4)) (b0 b1 b2 : Bool) (r s t : ℕ)
    (hpos : 0 < r + s + t) :
    surjCompRem rem b0 b1 b2 r s t =
      ∑ c : Fin (permRow (mulBits b0 b1 b2) rem).length,
        surjProjRem rem (prependRaw ((permRow (mulBits b0 b1 b2) rem).take (c.1 + 1))
          ((if 0 < r then surjCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
              (!b0) b1 b2 (r - 1) s t else 0) +
           (if 0 < s then surjCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
              b0 (!b1) b2 r (s - 1) t else 0) +
           (if 0 < t then surjCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
              b0 b1 (!b2) r s (t - 1) else 0))) := by
  cases b0 with
  | false => exact surjCompRem_rec_false rem b1 b2 r s t hpos
  | true =>
    have hinv : swapBlock * swapBlock = 1 := by unfold swapBlock; decide
    have hrem_idem : (rem.map swapBlock.toEmbedding).map swapBlock.toEmbedding = rem := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have : swapBlock (swapBlock z) = z := by
          change (swapBlock * swapBlock) z = z; rw [hinv]; rfl
        rw [this]; exact hz
      · intro hx
        refine ⟨swapBlock x, ⟨x, hx, rfl⟩, ?_⟩
        change (swapBlock * swapBlock) x = x; rw [hinv]; rfl
    let rem' := rem.map swapBlock.toEmbedding
    have hrem'_idem : rem'.map swapBlock.toEmbedding = rem := hrem_idem
    have himg_eq : Finset.image swapBlock rem' = rem := by
      rw [← hrem'_idem]; ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    have hbase := surjCompRem_rec_false rem' b2 b1 r t s (by omega)
    have hconj := congrArg (mapWordLinear swapBlock) hbase
    rw [mapWordLinear_swapBlock_surjCompRem, hrem'_idem, Bool.not_false] at hconj
    rw [hconj, map_sum]
    have hrow_map : (permRow (mulBits false b2 b1) rem').map swapBlock =
        permRow (mulBits true b1 b2) rem := by
      rw [← permRow_map swapBlock (mulBits false b2 b1) rem', swapBlock_mulBits, Bool.not_false,
        himg_eq]
    have hlen_eq : (permRow (mulBits false b2 b1) rem').length =
        (permRow (mulBits true b1 b2) rem).length := by
      rw [← hrow_map, List.length_map]
    refine Finset.sum_nbij (fun c => ⟨c.1, hlen_eq ▸ c.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
      (fun c _ => ⟨⟨c.1, hlen_eq.symm ▸ c.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun c _ => ?_)
    dsimp only
    rw [mapWordLinear_surjProjRem, himg_eq, mapWordLinear_prependRaw,
      List.map_take, hrow_map]
    congr 2
    simp only [LinearMap.map_add]
    have hsdiff_map : (rem' \ ((permRow (mulBits false b2 b1) rem').take c.1).toFinset).map
        swapBlock.toEmbedding =
        rem \ ((permRow (mulBits true b1 b2) rem).take c.1).toFinset := by
      ext x
      simp only [Finset.mem_map, Finset.mem_sdiff, List.mem_toFinset, Equiv.coe_toEmbedding,
        ← hrow_map, ← List.map_take, List.mem_map]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← hrem'_idem]; exact Finset.mem_map.mpr ⟨y, hy1, rfl⟩
        · rintro ⟨z, hz, hzy⟩
          exact hy2 ((swapBlock.injective hzy) ▸ hz)
      · rintro ⟨hx1, hx2⟩
        rw [← hrem'_idem] at hx1
        rcases Finset.mem_map.mp hx1 with ⟨y, hy1, rfl⟩
        exact ⟨y, ⟨hy1, fun hy2 => hx2 ⟨y, hy2, rfl⟩⟩, rfl⟩
    have hb0 : mapWordLinear swapBlock (if 0 < r then surjCompRem (rem' \ ((permRow (mulBits false b2 b1) rem').take c.1).toFinset) true b2 b1 (r - 1) t s else 0) =
        if 0 < r then surjCompRem (rem \ ((permRow (mulBits true b1 b2) rem).take c.1).toFinset) false b1 b2 (r - 1) s t else 0 := by
      split_ifs
      · rw [mapWordLinear_swapBlock_surjCompRem, hsdiff_map, Bool.not_true]
      · simp
    have hb1 : mapWordLinear swapBlock (if 0 < t then surjCompRem (rem' \ ((permRow (mulBits false b2 b1) rem').take c.1).toFinset) false (!b2) b1 r (t - 1) s else 0) =
        if 0 < t then surjCompRem (rem \ ((permRow (mulBits true b1 b2) rem).take c.1).toFinset) true b1 (!b2) r s (t - 1) else 0 := by
      split_ifs
      · rw [mapWordLinear_swapBlock_surjCompRem, hsdiff_map, Bool.not_false]
      · simp
    have hb2 : mapWordLinear swapBlock (if 0 < s then surjCompRem (rem' \ ((permRow (mulBits false b2 b1) rem').take c.1).toFinset) false b2 (!b1) r t (s - 1) else 0) =
        if 0 < s then surjCompRem (rem \ ((permRow (mulBits true b1 b2) rem).take c.1).toFinset) true (!b1) b2 r (s - 1) t else 0 := by
      split_ifs
      · rw [mapWordLinear_swapBlock_surjCompRem, hsdiff_map, Bool.not_false]
      · simp
    rw [hb0, hb1, hb2, Bool.not_true]; abel

/-! ### Part 6: Main theorem `tableRed_barComp22` -/

/-- Main induction: `barCompRem rem b0 b1 b2 r s t = surjCompRem rem b0 b1 b2 r s t`
for all nonempty subsets `rem`, parity bits `(b0, b1, b2)`, and degrees `(r, s, t)`. -/
theorem barCompRem_eq_surjCompRem (rem : Finset (Fin 4)) (hrem : rem.Nonempty)
    (b0 b1 b2 : Bool) (r s t : ℕ) :
    barCompRem rem b0 b1 b2 r s t = surjCompRem rem b0 b1 b2 r s t := by
  generalize hd : r + s + t = d
  induction d using Nat.strong_induction_on generalizing rem b0 b1 b2 r s t with
  | h d ih =>
    by_cases h0 : d = 0
    · have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      have ht0 : t = 0 := by omega
      subst hr0; subst hs0; subst ht0
      unfold barCompRem
      have huniv : (Finset.univ : Finset (Fin (0 + 0 + 0) → Fin 3)) = {Fin.elim0} := by
        ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton]
      have hsh : IsShuffle3 0 0 0 (Fin.elim0 : Fin (0 + 0 + 0) → Fin 3) := by
        unfold IsShuffle3; simp
      rw [if_pos hsh]
      have hrows : shuffleRows b0 b1 b2 0 0 0 Fin.elim0 = [mulBits b0 b1 b2] := by
        unfold shuffleRows
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hi0 : i = 0 := by simp at h2; exact h2
          subst hi0; simp [shuffleIdx_zero]
      rw [hrows, tableRedRaw]
      have hrow_eq := permRow_mulBits rem b0 b1 b2
      have hgood_row : IsGoodFor rem (permRow (mulBits b0 b1 b2) rem) := by
        refine ⟨fun x hx => (mem_permRow _ rem x).mpr hx, ?_⟩
        intro i hi
        have hnd := nodup_permRow' (mulBits b0 b1 b2) rem
        exact fun heq => absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (by omega)
      rw [surjProjRem_single, if_pos hgood_row]
      have hAs := blockA_spec rem b1
      have hBs := blockB_spec rem b2
      unfold surjCompRem surjCompWords; dsimp only
      rw [hrow_eq]
      cases hA : blockA rem b1 with
      | nil =>
        cases hB : blockB rem b2 with
        | nil =>
          exfalso
          rcases hrem with ⟨x, hx⟩
          by_cases hlt : x.1 < 2
          · exact absurd (hAs.2.2.1 x hx hlt) (by rw [hA]; simp)
          · exact absurd (hBs.2.2.1 x hx (by omega)) (by rw [hB]; simp)
        | cons c cs =>
          cases cs with
          | nil => cases b0 <;> simp [wordsChain_singleton]
          | cons d ds =>
            cases ds with
            | nil => cases b0 <;> simp [wordsChain_singleton, altWord]
            | cons _ _ => exact absurd (by rw [hB]; simp : 3 ≤ (blockB rem b2).length) (by have := hBs.1; omega)
      | cons a as =>
        cases as with
        | nil =>
          cases hB : blockB rem b2 with
          | nil => cases b0 <;> simp [wordsChain_singleton]
          | cons c cs =>
            cases cs with
            | nil => cases b0 <;> simp [surjSplits, interleave, wordsChain_singleton]
            | cons d ds =>
              cases ds with
              | nil => cases b0 <;> simp [surjSplits, interleave, altWord, wordsChain_singleton]
              | cons _ _ => exact absurd (by rw [hB]; simp : 3 ≤ (blockB rem b2).length) (by have := hBs.1; omega)
        | cons b bs =>
          cases bs with
          | nil =>
            cases hB : blockB rem b2 with
            | nil => cases b0 <;> simp [wordsChain_singleton, altWord]
            | cons c cs =>
              cases cs with
              | nil => cases b0 <;> simp [surjSplits, interleave, altWord, wordsChain_singleton]
              | cons d ds =>
                cases ds with
                | nil => cases b0 <;> simp [surjSplits, interleave, altWord, wordsChain_singleton]
                | cons _ _ => exact absurd (by rw [hB]; simp : 3 ≤ (blockB rem b2).length) (by have := hBs.1; omega)
          | cons _ _ => exact absurd (by rw [hA]; simp : 3 ≤ (blockA rem b1).length) (by have := hAs.1; omega)
    · have hpos : 0 < r + s + t := by omega
      rw [barCompRem_rec rem b0 b1 b2 r s t hpos, surjCompRem_rec rem b0 b1 b2 r s t hpos]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hrem_c : (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset).Nonempty := by
        let x := (permRow (mulBits b0 b1 b2) rem)[c.1]'c.2
        refine ⟨x, Finset.mem_sdiff.mpr ⟨(mem_permRow _ rem x).mp (List.getElem_mem c.2), ?_⟩⟩
        rw [List.mem_toFinset]
        intro hmem
        rcases List.getElem_of_mem hmem with ⟨k, hk, hkx⟩
        have hkl : k < c.1 := by rw [List.length_take] at hk; omega
        rw [List.getElem_take] at hkx
        have hnd := nodup_permRow' (mulBits b0 b1 b2) rem
        exact absurd ((List.Nodup.getElem_inj_iff hnd).mp hkx) (by omega)
      congr 2
      have h1 : (if 0 < r then barCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
          (!b0) b1 b2 (r - 1) s t else 0) =
        (if 0 < r then surjCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
          (!b0) b1 b2 (r - 1) s t else 0) := by
        split_ifs with hr
        · exact ih (r - 1 + s + t) (by omega) _ hrem_c (!b0) b1 b2 (r - 1) s t rfl
        · rfl
      have h2 : (if 0 < s then barCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
          b0 (!b1) b2 r (s - 1) t else 0) =
        (if 0 < s then surjCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
          b0 (!b1) b2 r (s - 1) t else 0) := by
        split_ifs with hs
        · exact ih (r + (s - 1) + t) (by omega) _ hrem_c b0 (!b1) b2 r (s - 1) t rfl
        · rfl
      have h3 : (if 0 < t then barCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
          b0 b1 (!b2) r s (t - 1) else 0) =
        (if 0 < t then surjCompRem (rem \ ((permRow (mulBits b0 b1 b2) rem).take c.1).toFinset)
          b0 b1 (!b2) r s (t - 1) else 0) := by
        split_ifs with ht
        · exact ih (r + s + (t - 1)) (by omega) _ hrem_c b0 b1 (!b2) r s (t - 1) rfl
        · rfl
      rw [h1, h2, h3]

/-- **Main theorem of `TableRedComp`**: the table reduction of
`barComp22 r s t (tildeX r) (tildeX s) (tildeX t)` equals `surjComp22 r s t`. -/
theorem tableRed_barComp22 (r s t : ℕ) :
    tableRed (r + s + t) (barComp22 r s t (tildeX r) (tildeX s) (tildeX t)) = surjComp22 r s t := by
  rw [← barCompRem_univ_eq_tableRed]
  exact barCompRem_eq_surjCompRem Finset.univ Finset.univ_nonempty false false false r s t

end HopfInvariantOne.Impl.SteenrodSquares.Adem
