import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS.PageRing

/-!
# Spectral Sequence Page Differentials `dE r`

Constructs `dE r : E r →ₗ[ZMod 2] E r` and proves `dE_mem`, `dE_sq`, `dE_leibniz`,
and coordinate projection `dE_apply_coord`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

open scoped DirectSum Classical

namespace BigradedDGA

variable (D : BigradedDGA)

lemma ofEpq_apply_same (r p q : ℕ) (v : D.Epq r p q) :
    (D.ofEpq r p q v) (p, q) = v := by
  exact DirectSum.of_eq_same (β := fun i : ℕ × ℕ => D.Epq r i.1 i.2) (p, q) v

lemma ofEpq_apply_ne (r p q : ℕ) (v : D.Epq r p q) (pq : ℕ × ℕ) (h : (p, q) ≠ pq) :
    (D.ofEpq r p q v) pq = 0 := by
  exact DirectSum.of_eq_of_ne (β := fun i : ℕ × ℕ => D.Epq r i.1 i.2) (p, q) pq v h

lemma mkEpq_eq_zero (r p q : ℕ) (z : D.Z r p q) :
    D.mkEpq r p q z = 0 ↔ z.1 ∈ D.B r p q :=
  Submodule.Quotient.mk_eq_zero _

lemma mkEpq_eq (r p q : ℕ) (z₁ z₂ : D.Z r p q) :
    D.mkEpq r p q z₁ = D.mkEpq r p q z₂ ↔ z₁.1 - z₂.1 ∈ D.B r p q :=
  Submodule.Quotient.eq _

lemma Z_succ_le_Z (r p q : ℕ) : D.Z (r + 1) p q ≤ D.Z r p q :=
  fun _ hx => ⟨hx.1, D.F_antitone (by omega) hx.2⟩

lemma d_mem_Z {r p q : ℕ} (h : r ≤ q + 1) {x : D.T} (hx : x ∈ D.Z r p q) :
    D.d x ∈ D.Z r (p + r) (q + 1 - r) := by
  refine ⟨⟨hx.2, ?_⟩, ?_⟩
  · have ht := D.d_mem_totPiece hx.1.2
    have heq : p + q + 1 = (p + r) + (q + 1 - r) := by omega
    rwa [heq] at ht
  · show D.d (D.d x) ∈ D.F _; rw [D.d_sq]; exact Submodule.zero_mem _

lemma d_eq_zero_of_lt {r p q : ℕ} (h : q + 1 < r) {x : D.T} (hx : x ∈ D.Z r p q) :
    D.d x = 0 := by
  have hmem : D.d x ∈ D.F (p + r) ⊓ D.totPiece (p + q + 1) :=
    ⟨hx.2, D.d_mem_totPiece hx.1.2⟩
  rw [D.F_inf_totPiece_eq_bot (by omega)] at hmem
  exact hmem

lemma d_mem_B {r p q : ℕ} (h : r ≤ q + 1) {x : D.T} (hx : x ∈ D.B r p q) :
    D.d x ∈ D.B r (p + r) (q + 1 - r) := by
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.mem_sup_right ⟨D.d_mem_Z h hu.1, ⟨u, D.F_antitone (by omega) hu.2, rfl⟩⟩
  · rcases hv.2 with ⟨z, _, rfl⟩
    rw [D.d_sq]; exact Submodule.zero_mem _

/-- Differential on a single bidegree piece when `r ≤ q + 1`. -/
def dEpqRaw (r p q : ℕ) (h : r ≤ q + 1) :
    D.Epq r p q →ₗ[ZMod 2] D.Epq r (p + r) (q + 1 - r) :=
  Submodule.liftQ ((D.B r p q).comap (D.Z r p q).subtype)
    { toFun := fun x => D.mkEpq r (p + r) (q + 1 - r) ⟨D.d x.1, D.d_mem_Z h x.2⟩
      map_add' := fun x y => by
        dsimp only; rw [← map_add]; congr 1; exact Subtype.ext (map_add D.d x.1 y.1)
      map_smul' := fun c x => by
        dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1
        exact Subtype.ext (map_smul D.d c x.1) }
    (fun x hx => (D.mkEpq_eq_zero r (p + r) (q + 1 - r) _).mpr (D.d_mem_B h hx))

/-- Differential on a single bidegree piece landing in `E r`. -/
noncomputable def dEpq (r p q : ℕ) : D.Epq r p q →ₗ[ZMod 2] D.E r :=
  if h : r ≤ q + 1 then (D.ofEpq r (p + r) (q + 1 - r)).comp (D.dEpqRaw r p q h) else 0

/-- The `r`-th page differential `d_r : E r →ₗ[ZMod 2] E r`. -/
noncomputable def dE (r : ℕ) : D.E r →ₗ[ZMod 2] D.E r :=
  DirectSum.toModule (ZMod 2) (ℕ × ℕ) (D.E r) fun pq => D.dEpq r pq.1 pq.2

lemma dE_ofEpq (r p q : ℕ) (v : D.Epq r p q) :
    D.dE r (D.ofEpq r p q v) = D.dEpq r p q v :=
  DirectSum.toModule_lof (R := ZMod 2) (ι := ℕ × ℕ)
    (M := fun i : ℕ × ℕ => D.Epq r i.1 i.2) (p, q) v

lemma dE_of_mk (r p q : ℕ) (x : D.Z r p q) :
    D.dE r (D.ofEpq r p q (D.mkEpq r p q x)) =
      if h : r ≤ q + 1 then
        D.ofEpq r (p + r) (q + 1 - r) (D.mkEpq r (p + r) (q + 1 - r) ⟨D.d x.1, D.d_mem_Z h x.2⟩)
      else 0 := by
  rw [D.dE_ofEpq]
  dsimp only [dEpq]
  split_ifs with h <;> rfl

lemma dE_mem (r p q : ℕ) {x : D.E r} (hx : x ∈ D.E_piece r p q) :
    if r ≤ q + 1 then D.dE r x ∈ D.E_piece r (p + r) (q + 1 - r) else D.dE r x = 0 := by
  rcases hx with ⟨v, rfl⟩
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    by_cases h : r ≤ q + 1
    · rw [if_pos h]
      change D.dE r (D.ofEpq r p q (D.mkEpq r p q z)) ∈ _
      rw [D.dE_of_mk, dif_pos h]
      exact ⟨_, rfl⟩
    · rw [if_neg h]
      change D.dE r (D.ofEpq r p q (D.mkEpq r p q z)) = 0
      rw [D.dE_of_mk, dif_neg h]

lemma dE_sq (r : ℕ) (x : D.E r) : D.dE r (D.dE r x) = 0 := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | H_basic pq v =>
    induction v using Submodule.Quotient.induction_on with
    | _ z =>
      change D.dE r (D.dE r (D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2 z))) = 0
      rw [D.dE_of_mk]
      split_ifs with h1
      · rw [D.dE_of_mk]
        split_ifs with h2
        · have h0 : (⟨D.d (D.d z.1), D.d_mem_Z h2 (D.d_mem_Z h1 z.2)⟩ :
              D.Z r (pq.1 + r + r) (pq.2 + 1 - r + 1 - r)) = 0 := Subtype.ext (D.d_sq z.1)
          rw [h0, map_zero, map_zero]
        · rfl
      · exact map_zero _

private lemma dE_leibniz_basic (r p₁ q₁ p₂ q₂ : ℕ) (a : D.Z r p₁ q₁) (b : D.Z r p₂ q₂) :
    D.dE r (D.mulE r (D.ofEpq r p₁ q₁ (D.mkEpq r p₁ q₁ a))
        (D.ofEpq r p₂ q₂ (D.mkEpq r p₂ q₂ b))) =
      D.mulE r (D.dE r (D.ofEpq r p₁ q₁ (D.mkEpq r p₁ q₁ a)))
        (D.ofEpq r p₂ q₂ (D.mkEpq r p₂ q₂ b)) +
      D.mulE r (D.ofEpq r p₁ q₁ (D.mkEpq r p₁ q₁ a))
        (D.dE r (D.ofEpq r p₂ q₂ (D.mkEpq r p₂ q₂ b))) := by
  rw [D.mulE_of_mk, D.dE_of_mk, D.dE_of_mk, D.dE_of_mk]
  by_cases h1 : r ≤ q₁ + 1
  · by_cases h2 : r ≤ q₂ + 1
    · have h12 : r ≤ q₁ + q₂ + 1 := by omega
      rw [dif_pos h12, dif_pos h1, dif_pos h2, D.mulE_of_mk, D.mulE_of_mk]
      have hL := D.ofEpq_mkEpq_cast (r := r) (p₁ := p₁ + r + p₂) (q₁ := q₁ + 1 - r + q₂)
        (p₂ := p₁ + p₂ + r) (q₂ := q₁ + q₂ + 1 - r) (by omega) (by omega)
        ⟨D.d a.1 * b.1, D.Z_mul_Z (D.d_mem_Z h1 a.2) b.2⟩
        ⟨D.d a.1 * b.1, by
          have := D.Z_mul_Z (D.d_mem_Z h1 a.2) b.2
          rwa [show p₁ + r + p₂ = p₁ + p₂ + r by omega,
            show q₁ + 1 - r + q₂ = q₁ + q₂ + 1 - r by omega] at this⟩ rfl
      have hR := D.ofEpq_mkEpq_cast (r := r) (p₁ := p₁ + (p₂ + r)) (q₁ := q₁ + (q₂ + 1 - r))
        (p₂ := p₁ + p₂ + r) (q₂ := q₁ + q₂ + 1 - r) (by omega) (by omega)
        ⟨a.1 * D.d b.1, D.Z_mul_Z a.2 (D.d_mem_Z h2 b.2)⟩
        ⟨a.1 * D.d b.1, by
          have := D.Z_mul_Z a.2 (D.d_mem_Z h2 b.2)
          rwa [show p₁ + (p₂ + r) = p₁ + p₂ + r by omega,
            show q₁ + (q₂ + 1 - r) = q₁ + q₂ + 1 - r by omega] at this⟩ rfl
      rw [hL, hR, ← map_add, ← map_add]
      congr 2; exact Subtype.ext (D.d_leibniz a.1 b.1)
    · have h12 : r ≤ q₁ + q₂ + 1 := by omega
      have hdb : D.d b.1 = 0 := D.d_eq_zero_of_lt (by omega) b.2
      rw [dif_pos h12, dif_pos h1, dif_neg h2, map_zero, add_zero, D.mulE_of_mk]
      refine (D.ofEpq_mkEpq_cast (by omega) (by omega) _ _ ?_).symm
      show D.d a.1 * b.1 = D.d (a.1 * b.1)
      rw [D.d_leibniz, hdb, mul_zero, add_zero]
  · by_cases h2 : r ≤ q₂ + 1
    · have h12 : r ≤ q₁ + q₂ + 1 := by omega
      have hda : D.d a.1 = 0 := D.d_eq_zero_of_lt (by omega) a.2
      rw [dif_pos h12, dif_neg h1, dif_pos h2, map_zero, LinearMap.zero_apply, zero_add,
        D.mulE_of_mk]
      refine (D.ofEpq_mkEpq_cast (by omega) (by omega) _ _ ?_).symm
      show a.1 * D.d b.1 = D.d (a.1 * b.1)
      rw [D.d_leibniz, hda, zero_mul, zero_add]
    · have hda : D.d a.1 = 0 := D.d_eq_zero_of_lt (by omega) a.2
      have hdb : D.d b.1 = 0 := D.d_eq_zero_of_lt (by omega) b.2
      rw [dif_neg h1, dif_neg h2, map_zero, LinearMap.zero_apply, map_zero, add_zero]
      split_ifs with h12
      · have h0 : (⟨D.d (a.1 * b.1), D.d_mem_Z h12 (D.Z_mul_Z a.2 b.2)⟩ :
            D.Z r (p₁ + p₂ + r) (q₁ + q₂ + 1 - r)) = 0 := by
          apply Subtype.ext
          show D.d (a.1 * b.1) = 0
          rw [D.d_leibniz, hda, hdb, zero_mul, mul_zero, add_zero]
        rw [h0, map_zero, map_zero]
      · rfl

lemma dE_leibniz (r : ℕ) (x y : D.E r) :
    D.dE r (D.mulE r x y) = D.mulE r (D.dE r x) y + D.mulE r x (D.dE r y) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x₁ x₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply,
      map_add, LinearMap.add_apply]; abel
  | H_basic pq₁ v₁ =>
    induction y using DirectSum.induction_on with
    | H_zero => simp
    | H_plus y₁ y₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add, map_add, map_add]; abel
    | H_basic pq₂ v₂ =>
      induction v₁ using Submodule.Quotient.induction_on with
      | _ a =>
        induction v₂ using Submodule.Quotient.induction_on with
        | _ b => exact D.dE_leibniz_basic r pq₁.1 pq₁.2 pq₂.1 pq₂.2 a b

lemma dE_apply_coord (r p q : ℕ) (x : D.E r) (h : r ≤ q + 1) :
    (D.dE r x) (p + r, q + 1 - r) = D.dEpqRaw r p q h (x (p, q)) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x y hx hy => rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, hx, hy]
  | H_basic pq v =>
    change (D.dE r (D.ofEpq r pq.1 pq.2 v)) (p + r, q + 1 - r) =
      D.dEpqRaw r p q h ((D.ofEpq r pq.1 pq.2 v) (p, q))
    rw [D.dE_ofEpq]
    by_cases h1 : pq = (p, q)
    · subst h1
      rw [D.ofEpq_apply_same]
      dsimp only [dEpq]
      rw [dif_pos h, LinearMap.comp_apply, D.ofEpq_apply_same]
    · rw [D.ofEpq_apply_ne r pq.1 pq.2 v (p, q) h1, map_zero]
      dsimp only [dEpq]
      split_ifs with h2
      · rw [LinearMap.comp_apply]
        refine D.ofEpq_apply_ne r (pq.1 + r) (pq.2 + 1 - r) _ (p + r, q + 1 - r) ?_
        intro heq; apply h1
        have hp := congrArg Prod.fst heq
        have hq := congrArg Prod.snd heq
        dsimp at hp hq; ext <;> omega
      · rfl

lemma dEpq_eq_zero_of_dE_eq_zero {r : ℕ} {x : D.E r} (hx : D.dE r x = 0) (p q : ℕ) :
    D.dEpq r p q (x (p, q)) = 0 := by
  dsimp only [dEpq]
  split_ifs with h
  · rw [LinearMap.comp_apply, ← D.dE_apply_coord r p q x h, hx]
    exact map_zero _
  · rfl

lemma dE_apply_eq_zero_of_out_of_range (r : ℕ) (y : D.E r) (pq : ℕ × ℕ)
    (h : pq.1 < r ∨ pq.2 + r = 0) : (D.dE r y) pq = 0 := by
  induction y using DirectSum.induction_on with
  | H_zero => simp
  | H_plus a b ha hb => rw [map_add, DFinsupp.add_apply, ha, hb, add_zero]
  | H_basic i v =>
    change (D.dE r (D.ofEpq r i.1 i.2 v)) pq = 0
    rw [D.dE_ofEpq]
    dsimp only [dEpq]
    split_ifs with h1
    · rw [LinearMap.comp_apply]
      refine D.ofEpq_apply_ne r (i.1 + r) (i.2 + 1 - r) _ pq ?_
      intro heq
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp at hfst hsnd
      rcases h with hlt | hzero <;> omega
    · rfl

end BigradedDGA

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS
