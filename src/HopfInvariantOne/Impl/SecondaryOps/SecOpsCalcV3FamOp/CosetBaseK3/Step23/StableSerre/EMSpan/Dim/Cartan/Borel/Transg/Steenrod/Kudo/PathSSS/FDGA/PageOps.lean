import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

/-!
# Page-Level Operations for a `BoundedFilteredMod2DGA`

Develops the bidegree-piece operations on `filtPage A r p q` (`r ≥ 1`):
- unit `filtPageOne A r : filtPage A r 0 0`,
- bigraded multiplication `filtMul A r hr p₁ q₁ p₂ q₂` with associativity, unitality,
  and (for `r ≥ 2` given `w.e2_comm`) commutativity,
- spectral sequence differential `filtDiff A r hr p q hq` with `d² = 0` and Leibniz rule,
- page transition `filtNextPiece A r hr p q` identifying `E_{r+1}^{p,q} ≅ H(E_r, d_r)^{p,q}`,
- abutment vanishing at `r = max p q + 2` for `(p, q) ≠ (0, 0)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageOps

open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

section Helpers

variable (A : BoundedFilteredMod2DGA)

lemma mkFiltPage_surjective (r p q : ℕ) : Function.Surjective (mkFiltPage A r p q) :=
  Submodule.Quotient.mk_surjective _

lemma dga_add_self {m : ℕ} (x : A.cochain m) : x + x = 0 := by
  have h : ((2 : ZMod 2)) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

lemma dga_neg_eq {m : ℕ} (x : A.cochain m) : -x = x :=
  (eq_neg_of_add_eq_zero_left (dga_add_self A x)).symm

lemma dga_sub_eq_add {m : ℕ} (x y : A.cochain m) : x - y = x + y := by
  rw [sub_eq_add_neg, dga_neg_eq]

lemma filtPage_add_self {r p q : ℕ} (x : filtPage A r p q) : x + x = 0 := by
  have h : ((2 : ZMod 2)) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

lemma cochainCastDGA_rfl {m : ℕ} (x : A.cochain m) :
    cochainCastDGA A rfl x = x := rfl

lemma cochainCastDGA_comp {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃) (x : A.cochain m₁) :
    cochainCastDGA A h2 (cochainCastDGA A h1 x) = cochainCastDGA A (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cochainCastDGA_eqRec' {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃) (x : A.cochain m₁) :
    cochainCastDGA A h2 (h1 ▸ x) = cochainCastDGA A (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma mem_filt_eqRec {p m₁ m₂ : ℕ} (h : m₁ = m₂) {x : A.cochain m₁} (hx : x ∈ A.filt p m₁) :
    (h ▸ x) ∈ A.filt p m₂ := by
  subst h; exact hx

lemma mul_cochainCastDGA_left' {m₁ m₂ k l : ℕ} (h1 : m₁ = m₂) (h2 : m₂ + k = l) (h3 : m₁ + k = l)
    (x : A.cochain m₁) (y : A.cochain k) :
    cochainCastDGA A h2 (A.mul m₂ k (cochainCastDGA A h1 x) y) =
      cochainCastDGA A h3 (A.mul m₁ k x y) := by
  subst h1; rfl

lemma mul_cochainCastDGA_right' {m k₁ k₂ l : ℕ} (h1 : k₁ = k₂) (h2 : m + k₂ = l) (h3 : m + k₁ = l)
    (x : A.cochain m) (y : A.cochain k₁) :
    cochainCastDGA A h2 (A.mul m k₂ x (cochainCastDGA A h1 y)) =
      cochainCastDGA A h3 (A.mul m k₁ x y) := by
  subst h1; rfl

lemma filtPageCast_rfl {r p q : ℕ} (x : filtPage A r p q) :
    filtPageCast A rfl rfl x = x := rfl

lemma filtPageCast_comp {r p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hp1 : p₁ = p₂) (hp2 : p₂ = p₃) (hq1 : q₁ = q₂) (hq2 : q₂ = q₃)
    (x : filtPage A r p₁ q₁) :
    filtPageCast A hp2 hq2 (filtPageCast A hp1 hq1 x) =
      filtPageCast A (hp1.trans hp2) (hq1.trans hq2) x := by
  subst hp1; subst hp2; subst hq1; subst hq2; rfl

lemma filtPageCast_mk {r p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : filtZ A r p₁ q₁) :
    filtPageCast A hp hq (mkFiltPage A r p₁ q₁ x) =
      mkFiltPage A r p₂ q₂
        ⟨cochainCastDGA A (by omega : p₁ + q₁ = p₂ + q₂) x.1,
         by subst hp; subst hq; exact x.2.1,
         by subst hp; subst hq; exact x.2.2⟩ := by
  subst hp; subst hq; rfl

lemma filtB_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p q : ℕ) :
    filtB A r₁ p q ≤ filtB A r₂ p q := by
  intro x hx
  refine ⟨hx.1, hx.2.1, fun m hm => ?_⟩
  obtain ⟨z, hz, hdz⟩ := hx.2.2 m hm
  exact ⟨z, filt_mono A (by omega) m hz, hdz⟩

lemma filtB_eq_of_lt {r p q : ℕ} (hpr : p < r) :
    filtB A (r + 1) p q = filtB A r p q := by
  apply le_antisymm
  · intro x hx
    refine ⟨hx.1, hx.2.1, fun m hm => ?_⟩
    obtain ⟨z, hz, hdz⟩ := hx.2.2 m hm
    have hsub : p - (r - 1) = p - r := by omega
    exact ⟨z, hsub ▸ hz, hdz⟩
  · exact filtB_mono A (Nat.le_succ r) p q

lemma filtZ_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p q : ℕ) :
    filtZ A r₂ p q ≤ filtZ A r₁ p q := by
  intro x hx
  exact ⟨hx.1, filt_mono A (by omega) _ hx.2⟩

lemma filtDenom_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p q : ℕ)
    (x : filtZ A r₂ p q)
    (hx : (⟨x.1, filtZ_mono A hr p q x.2⟩ : filtZ A r₁ p q) ∈ filtDenom A r₁ p q) :
    x ∈ filtDenom A r₂ p q := by
  change x.1 ∈ A.filt (p + 1) (p + q) ⊔ filtB A r₂ p q
  exact (sup_le_sup_left (filtB_mono A hr p q) _) hx

lemma filtDenom_iff_of_lt {r p q : ℕ} (hpr : p < r) (x : filtZ A (r + 1) p q) :
    x ∈ filtDenom A (r + 1) p q ↔
      (⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩ : filtZ A r p q) ∈ filtDenom A r p q := by
  change x.1 ∈ A.filt (p + 1) (p + q) ⊔ filtB A (r + 1) p q ↔
    x.1 ∈ A.filt (p + 1) (p + q) ⊔ filtB A r p q
  rw [filtB_eq_of_lt A hpr]

lemma filtZ_d_eq_zero_of_lt {r p q : ℕ} (hgt : q + 1 < r) (x : filtZ A r p q) :
    A.d (p + q) x.1 = 0 := by
  have hbot : A.filt (p + r) (p + q + 1) = ⊥ := A.filt_bounded (p + r) (p + q + 1) (by omega)
  have hx := x.2.2
  rw [hbot] at hx
  exact hx

/-- Unit element `1 ∈ E_r^{0,0}`. -/
def filtPageOne (r : ℕ) : filtPage A r 0 0 :=
  mkFiltPage A r 0 0 ⟨A.one, by rw [A.filt_zero]; trivial, by
    rw [A.d_one]; exact (A.filt _ _).zero_mem⟩

lemma filtPageOne_two : filtPageOne A 2 = e2One A := rfl

end Helpers

/-! ## Bigraded Multiplication on `E_r` (`r ≥ 1`) -/

section Multiplication

variable (A : BoundedFilteredMod2DGA)

/-- Multiplication on `Z_r` cycles (`r ≥ 0`). -/
def filtZMul (r p₁ q₁ p₂ q₂ : ℕ) :
    filtZ A r p₁ q₁ →ₗ[ZMod 2] filtZ A r p₂ q₂ →ₗ[ZMod 2] filtZ A r (p₁ + p₂) (q₁ + q₂) :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y =>
      ⟨cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
          (A.mul (p₁ + q₁) (p₂ + q₂) x.1 y.1),
       cochainCastDGA_mem_filt A _ (A.mul_filt p₁ p₂ _ _ x.1 y.1 x.2.1 y.2.1),
       by
         rw [d_cochainCastDGA, A.d_mul, map_add]
         apply (A.filt _ _).add_mem
         · have h1 := A.mul_filt (p₁ + r) p₂ _ _ _ _ x.2.2 y.2.1
           have h2 := filt_mono A (by omega : (p₁ + p₂) + r ≤ (p₁ + r) + p₂) _ h1
           have h3 : ((by omega : (p₁ + q₁ + 1) + (p₂ + q₂) = ((p₁ + q₁) + (p₂ + q₂)) + 1) ▸
               A.mul (p₁ + q₁ + 1) (p₂ + q₂) (A.d (p₁ + q₁) x.1) y.1) ∈
               A.filt ((p₁ + p₂) + r) (((p₁ + q₁) + (p₂ + q₂)) + 1) :=
             cochainCastDGA_mem_filt A (by omega) h2
           exact cochainCastDGA_mem_filt A _ h3
         · have h1 := A.mul_filt p₁ (p₂ + r) _ _ _ _ x.2.1 y.2.2
           have h2 := filt_mono A (by omega : (p₁ + p₂) + r ≤ p₁ + (p₂ + r)) _ h1
           exact cochainCastDGA_mem_filt A _ h2⟩)
    (fun x₁ x₂ y => by apply Subtype.ext; simp [map_add])
    (fun c x y => by apply Subtype.ext; simp [map_smul])
    (fun x y₁ y₂ => by apply Subtype.ext; simp [map_add])
    (fun c x y => by apply Subtype.ext; simp [map_smul])

private lemma filtZMul_mem_denom_left (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ : ℕ)
    (x : filtZ A r p₁ q₁) (hx : x ∈ filtDenom A r p₁ q₁) (y : filtZ A r p₂ q₂) :
    filtZMul A r p₁ q₁ p₂ q₂ x y ∈ filtDenom A r (p₁ + p₂) (q₁ + q₂) := by
  change (filtZMul A r p₁ q₁ p₂ q₂ x y).1 ∈
    A.filt (p₁ + p₂ + 1) ((p₁ + p₂) + (q₁ + q₂)) ⊔ filtB A r (p₁ + p₂) (q₁ + q₂)
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
  change u + v = x.1 at huv
  have hsplit : (filtZMul A r p₁ q₁ p₂ q₂ x y).1 =
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) u y.1) +
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) := by
    change cochainCastDGA A _ (A.mul _ _ x.1 y.1) = _
    rw [← huv, map_add, LinearMap.add_apply, map_add]
  rw [hsplit]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    exact cochainCastDGA_mem_filt A _
      (filt_mono A (by omega) _ (A.mul_filt (p₁ + 1) p₂ _ _ u y.1 hu y.2.1))
  · rcases eq_or_ne (p₁ + q₁) 0 with h0 | hne
    · have hv0 : v = 0 := hv.2.1 h0
      rw [hv0, map_zero, LinearMap.zero_apply, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hm : m + 1 = p₁ + q₁ := hm'.symm
      obtain ⟨z, hz, hdz⟩ := hv.2.2 m hm
      have hdm := A.d_mul m (p₂ + q₂) z y.1
      have hm_eq : (m + (p₂ + q₂)) + 1 = (p₁ + p₂) + (q₁ + q₂) := by omega
      have hmul_eq : cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) =
          cochainCastDGA A hm_eq (A.d (m + (p₂ + q₂)) (A.mul m (p₂ + q₂) z y.1)) +
          cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) := by
        rw [hdm, map_add]
        simp only [cochainCastDGA_eqRec']
        rw [add_assoc (cochainCastDGA A _ _)]
        have hself : cochainCastDGA A hm_eq (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) +
            cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
              (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) = 0 := dga_add_self A _
        rw [hself, add_zero, ← hdz]
        exact mul_cochainCastDGA_left' A hm _ _ _ _
      rw [hmul_eq]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_right
        refine ⟨?_, fun h0' => by omega, fun m' hm' => ?_⟩
        · have h1 := cochainCastDGA_mem_filt A
            (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul_filt p₁ p₂ _ _ v y.1 hv.1 y.2.1)
          have h2 := cochainCastDGA_mem_filt A
            (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
            (filt_mono A (by omega : p₁ + p₂ ≤ (p₁ - (r - 1)) + (p₂ + r)) _
              (A.mul_filt (p₁ - (r - 1)) (p₂ + r) _ _ z _ hz y.2.2))
          have h3 : cochainCastDGA A hm_eq (A.d (m + (p₂ + q₂)) (A.mul m (p₂ + q₂) z y.1)) =
              cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
                (A.mul (p₁ + q₁) (p₂ + q₂) v y.1) +
              cochainCastDGA A (by omega : m + (p₂ + q₂ + 1) = (p₁ + p₂) + (q₁ + q₂))
                (A.mul m (p₂ + q₂ + 1) z (A.d (p₂ + q₂) y.1)) := by
            rw [hmul_eq, add_assoc (cochainCastDGA A hm_eq _), dga_add_self, add_zero]
          rw [h3]; exact (A.filt _ _).add_mem h1 h2
        · have heqm : m + (p₂ + q₂) = m' := by omega
          refine ⟨cochainCastDGA A heqm (A.mul m (p₂ + q₂) z y.1),
            cochainCastDGA_mem_filt A heqm
              (filt_mono A (by omega : (p₁ + p₂) - (r - 1) ≤ (p₁ - (r - 1)) + p₂) _
                (A.mul_filt (p₁ - (r - 1)) p₂ _ _ z y.1 hz y.2.1)), ?_⟩
          rw [d_cochainCastDGA]; subst heqm; rfl
      · apply Submodule.mem_sup_left
        exact cochainCastDGA_mem_filt A _
          (filt_mono A (by omega : p₁ + p₂ + 1 ≤ (p₁ - (r - 1)) + (p₂ + r)) _
            (A.mul_filt (p₁ - (r - 1)) (p₂ + r) _ _ z _ hz y.2.2))

private lemma filtZMul_mem_denom_right (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ : ℕ)
    (x : filtZ A r p₁ q₁) (y : filtZ A r p₂ q₂) (hy : y ∈ filtDenom A r p₂ q₂) :
    filtZMul A r p₁ q₁ p₂ q₂ x y ∈ filtDenom A r (p₁ + p₂) (q₁ + q₂) := by
  change (filtZMul A r p₁ q₁ p₂ q₂ x y).1 ∈
    A.filt (p₁ + p₂ + 1) ((p₁ + p₂) + (q₁ + q₂)) ⊔ filtB A r (p₁ + p₂) (q₁ + q₂)
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, huv⟩
  change u + v = y.1 at huv
  have hsplit : (filtZMul A r p₁ q₁ p₂ q₂ x y).1 =
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) x.1 u) +
      cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
        (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) := by
    change cochainCastDGA A _ (A.mul _ _ x.1 y.1) = _
    rw [← huv, map_add, map_add]
  rw [hsplit]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    exact cochainCastDGA_mem_filt A _
      (filt_mono A (by omega) _ (A.mul_filt p₁ (p₂ + 1) _ _ x.1 u x.2.1 hu))
  · rcases eq_or_ne (p₂ + q₂) 0 with h0 | hne
    · have hv0 : v = 0 := hv.2.1 h0
      rw [hv0, map_zero, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hm : m + 1 = p₂ + q₂ := hm'.symm
      obtain ⟨z, hz, hdz⟩ := hv.2.2 m hm
      have hdm := A.d_mul (p₁ + q₁) m x.1 z
      have hm_eq : ((p₁ + q₁) + m) + 1 = (p₁ + p₂) + (q₁ + q₂) := by omega
      have hmul_eq : cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) =
          cochainCastDGA A hm_eq (A.d ((p₁ + q₁) + m) (A.mul (p₁ + q₁) m x.1 z)) +
          cochainCastDGA A (by omega : ((p₁ + q₁) + 1) + m = (p₁ + p₂) + (q₁ + q₂))
            (A.mul ((p₁ + q₁) + 1) m (A.d (p₁ + q₁) x.1) z) := by
        rw [hdm, map_add]
        simp only [cochainCastDGA_eqRec']
        rw [add_comm (cochainCastDGA A _ (A.mul ((p₁ + q₁) + 1) m _ _)),
          add_assoc (cochainCastDGA A _ _), dga_add_self, add_zero]
        rw [← hdz]
        exact mul_cochainCastDGA_right' A hm _ _ _ _
      rw [hmul_eq]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_right
        refine ⟨?_, fun h0' => by omega, fun m' hm' => ?_⟩
        · have h1 := cochainCastDGA_mem_filt A
            (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
            (A.mul_filt p₁ p₂ _ _ x.1 v x.2.1 hv.1)
          have h2 := cochainCastDGA_mem_filt A
            (by omega : ((p₁ + q₁) + 1) + m = (p₁ + p₂) + (q₁ + q₂))
            (filt_mono A (by omega : p₁ + p₂ ≤ (p₁ + r) + (p₂ - (r - 1))) _
              (A.mul_filt (p₁ + r) (p₂ - (r - 1)) _ _ _ z x.2.2 hz))
          have h3 : cochainCastDGA A hm_eq (A.d ((p₁ + q₁) + m) (A.mul (p₁ + q₁) m x.1 z)) =
              cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))
                (A.mul (p₁ + q₁) (p₂ + q₂) x.1 v) +
              cochainCastDGA A (by omega : ((p₁ + q₁) + 1) + m = (p₁ + p₂) + (q₁ + q₂))
                (A.mul ((p₁ + q₁) + 1) m (A.d (p₁ + q₁) x.1) z) := by
            rw [hmul_eq, add_assoc (cochainCastDGA A hm_eq _), dga_add_self, add_zero]
          rw [h3]; exact (A.filt _ _).add_mem h1 h2
        · have heqm : (p₁ + q₁) + m = m' := by omega
          refine ⟨cochainCastDGA A heqm (A.mul (p₁ + q₁) m x.1 z),
            cochainCastDGA_mem_filt A heqm
              (filt_mono A (by omega : (p₁ + p₂) - (r - 1) ≤ p₁ + (p₂ - (r - 1))) _
                (A.mul_filt p₁ (p₂ - (r - 1)) _ _ x.1 z x.2.1 hz)), ?_⟩
          rw [d_cochainCastDGA]; subst heqm; rfl
      · apply Submodule.mem_sup_left
        exact cochainCastDGA_mem_filt A _
          (filt_mono A (by omega : p₁ + p₂ + 1 ≤ (p₁ + r) + (p₂ - (r - 1))) _
            (A.mul_filt (p₁ + r) (p₂ - (r - 1)) _ _ _ z x.2.2 hz))

/-- Bigraded multiplication `E_r^{p₁,q₁} →ₗ E_r^{p₂,q₂} →ₗ E_r^{p₁+p₂, q₁+q₂}` for `r ≥ 1`. -/
def filtMul (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ : ℕ) :
    filtPage A r p₁ q₁ →ₗ[ZMod 2] filtPage A r p₂ q₂ →ₗ[ZMod 2]
      filtPage A r (p₁ + p₂) (q₁ + q₂) :=
  Submodule.liftQ (filtDenom A r p₁ q₁)
    { toFun := fun x =>
        Submodule.liftQ (filtDenom A r p₂ q₂)
          ((mkFiltPage A r (p₁ + p₂) (q₁ + q₂)).comp (filtZMul A r p₁ q₁ p₂ q₂ x))
          (fun y hy => by
            change Submodule.Quotient.mk (filtZMul A r p₁ q₁ p₂ q₂ x y) = 0
            exact (Submodule.Quotient.mk_eq_zero _).mpr
              (filtZMul_mem_denom_right A r hr p₁ q₁ p₂ q₂ x y hy))
      map_add' := fun x₁ x₂ => by
        apply Submodule.linearMap_qext; ext y; simp [map_add]
      map_smul' := fun c x => by
        apply Submodule.linearMap_qext; ext y; simp [map_smul] }
    (fun x hx => by
      apply Submodule.linearMap_qext; ext y
      change Submodule.Quotient.mk (filtZMul A r p₁ q₁ p₂ q₂ x y) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (filtZMul_mem_denom_left A r hr p₁ q₁ p₂ q₂ x hx y))

lemma filtMul_mk (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ : ℕ)
    (x : filtZ A r p₁ q₁) (y : filtZ A r p₂ q₂) :
    filtMul A r hr p₁ q₁ p₂ q₂ (mkFiltPage A r p₁ q₁ x) (mkFiltPage A r p₂ q₂ y) =
      mkFiltPage A r (p₁ + p₂) (q₁ + q₂) (filtZMul A r p₁ q₁ p₂ q₂ x y) := rfl

lemma filtMul_two_eq_e2Mul (p₁ q₁ p₂ q₂ : ℕ) :
    filtMul A 2 (by omega) p₁ q₁ p₂ q₂ = e2Mul A p₁ q₁ p₂ q₂ := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro x
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro y
  rfl

lemma filtMul_one_left (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (u : filtPage A r p q) :
    filtMul A r hr 0 0 p q (filtPageOne A r) u =
      filtPageCast A (Nat.zero_add p).symm (Nat.zero_add q).symm u := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A r p q u
  rw [filtPageOne, filtMul_mk, filtPageCast_mk]
  congr 1; apply Subtype.ext
  change cochainCastDGA A _ (A.mul 0 (p + q) A.one x.1) = cochainCastDGA A _ x.1
  rw [A.one_mul, cochainCastDGA_eqRec']

lemma filtMul_one_right (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (u : filtPage A r p q) :
    filtMul A r hr p q 0 0 u (filtPageOne A r) =
      filtPageCast A (Nat.add_zero p).symm (Nat.add_zero q).symm u := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A r p q u
  rw [filtPageOne, filtMul_mk, filtPageCast_mk]
  congr 1; apply Subtype.ext
  change cochainCastDGA A _ (A.mul (p + q) 0 x.1 A.one) = cochainCastDGA A _ x.1
  rw [A.mul_one]
  rfl

lemma filtMul_assoc (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ)
    (u : filtPage A r p₁ q₁) (v : filtPage A r p₂ q₂) (w : filtPage A r p₃ q₃) :
    filtMul A r hr (p₁ + p₂) (q₁ + q₂) p₃ q₃ (filtMul A r hr p₁ q₁ p₂ q₂ u v) w =
      filtPageCast A (Nat.add_assoc p₁ p₂ p₃).symm (Nat.add_assoc q₁ q₂ q₃).symm
        (filtMul A r hr p₁ q₁ (p₂ + p₃) (q₂ + q₃) u (filtMul A r hr p₂ q₂ p₃ q₃ v w)) := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A r p₁ q₁ u
  obtain ⟨y, rfl⟩ := mkFiltPage_surjective A r p₂ q₂ v
  obtain ⟨z, rfl⟩ := mkFiltPage_surjective A r p₃ q₃ w
  rw [filtMul_mk, filtMul_mk, filtMul_mk, filtMul_mk, filtPageCast_mk]
  congr 1; apply Subtype.ext
  change cochainCastDGA A _ (A.mul _ _ (cochainCastDGA A _ (A.mul _ _ x.1 y.1)) z.1) =
    cochainCastDGA A _ (cochainCastDGA A _ (A.mul _ _ x.1 (cochainCastDGA A _ (A.mul _ _ y.1 z.1))))
  rw [mul_cochainCastDGA_left' A _ _ (by omega : (p₁ + q₁ + (p₂ + q₂)) + (p₃ + q₃) = _)]
  rw [cochainCastDGA_comp]
  rw [mul_cochainCastDGA_right' A _ _ (by omega : (p₁ + q₁) + ((p₂ + q₂) + (p₃ + q₃)) = _)]
  rw [A.mul_assoc, cochainCastDGA_eqRec']

lemma filtMul_comm (he2_comm : ∀ p₁ q₁ p₂ q₂ (u : filtPage A 2 p₁ q₁) (v : filtPage A 2 p₂ q₂),
      e2Mul A p₁ q₁ p₂ q₂ u v =
        filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁) (e2Mul A p₂ q₂ p₁ q₁ v u))
    (r : ℕ) (hr : 2 ≤ r) (p₁ q₁ p₂ q₂ : ℕ)
    (u : filtPage A r p₁ q₁) (v : filtPage A r p₂ q₂) :
    filtMul A r (by omega) p₁ q₁ p₂ q₂ u v =
      filtPageCast A (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁)
        (filtMul A r (by omega) p₂ q₂ p₁ q₁ v u) := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A r p₁ q₁ u
  obtain ⟨y, rfl⟩ := mkFiltPage_surjective A r p₂ q₂ v
  rw [filtMul_mk, filtMul_mk, filtPageCast_mk]
  let x₂ : filtZ A 2 p₁ q₁ := ⟨x.1, filtZ_mono A hr p₁ q₁ x.2⟩
  let y₂ : filtZ A 2 p₂ q₂ := ⟨y.1, filtZ_mono A hr p₂ q₂ y.2⟩
  have h2 := he2_comm p₁ q₁ p₂ q₂ (mkFiltPage A 2 p₁ q₁ x₂) (mkFiltPage A 2 p₂ q₂ y₂)
  rw [← filtMul_two_eq_e2Mul, ← filtMul_two_eq_e2Mul, filtMul_mk, filtMul_mk, filtPageCast_mk] at h2
  have hsub2 := (Submodule.Quotient.eq (filtDenom A 2 (p₁ + p₂) (q₁ + q₂))).mp h2
  apply (Submodule.Quotient.eq (filtDenom A r (p₁ + p₂) (q₁ + q₂))).mpr
  exact filtDenom_mono A hr (p₁ + p₂) (q₁ + q₂) _ hsub2

end Multiplication

/-! ## Spectral Sequence Differential `d_r` on `E_r` (`r ≥ 1`) -/

section Differential

variable (A : BoundedFilteredMod2DGA)

/-- Differential on `Z_r` cycles when `r ≤ q + 1`. -/
def filtZDiff (r p q : ℕ) (hq : r ≤ q + 1) :
    filtZ A r p q →ₗ[ZMod 2] filtZ A r (p + r) (q + 1 - r) where
  toFun x :=
    ⟨cochainCastDGA A (by omega : p + q + 1 = (p + r) + (q + 1 - r)) (A.d (p + q) x.1),
     cochainCastDGA_mem_filt A _ x.2.2,
     by rw [d_cochainCastDGA, A.d_sq, map_zero]; exact (A.filt _ _).zero_mem⟩
  map_add' x y := by apply Subtype.ext; simp [map_add]
  map_smul' c x := by apply Subtype.ext; simp [map_smul]

private lemma filtZDiff_mem_denom (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (hq : r ≤ q + 1)
    (x : filtZ A r p q) (hx : x ∈ filtDenom A r p q) :
    filtZDiff A r p q hq x ∈ filtDenom A r (p + r) (q + 1 - r) := by
  change (filtZDiff A r p q hq x).1 ∈
    A.filt (p + r + 1) ((p + r) + (q + 1 - r)) ⊔ filtB A r (p + r) (q + 1 - r)
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
  change u + v = x.1 at huv
  have hdv : A.d (p + q) v = 0 := by
    rcases eq_or_ne (p + q) 0 with h0 | hne
    · rw [hv.2.1 h0, map_zero]
    · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hne
      obtain ⟨z, _, hdz⟩ := hv.2.2 m hm'.symm
      rw [← hdz, d_cochainCastDGA, A.d_sq, map_zero]
  have hdu : A.d (p + q) x.1 = A.d (p + q) u := by
    rw [← huv, map_add, hdv, add_zero]
  apply Submodule.mem_sup_right
  refine ⟨cochainCastDGA_mem_filt A _ x.2.2, fun h0 => by omega, fun m hm => ?_⟩
  have heqm : p + q = m := by omega
  refine ⟨cochainCastDGA A heqm u,
    cochainCastDGA_mem_filt A heqm (filt_mono A (by omega : (p + r) - (r - 1) ≤ p + 1) _ hu), ?_⟩
  rw [d_cochainCastDGA]
  change cochainCastDGA A hm (cochainCastDGA A _ (A.d (p + q) u)) =
    cochainCastDGA A _ (A.d (p + q) x.1)
  rw [cochainCastDGA_comp, hdu]

/-- Spectral sequence differential `d_r : E_r^{p,q} →ₗ E_r^{p+r, q+1-r}` (for `r ≥ 1`, `r ≤ q + 1`). -/
def filtDiff (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (hq : r ≤ q + 1) :
    filtPage A r p q →ₗ[ZMod 2] filtPage A r (p + r) (q + 1 - r) :=
  Submodule.liftQ (filtDenom A r p q)
    ((mkFiltPage A r (p + r) (q + 1 - r)).comp (filtZDiff A r p q hq))
    (fun x hx => by
      change Submodule.Quotient.mk (filtZDiff A r p q hq x) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (filtZDiff_mem_denom A r hr p q hq x hx))

lemma filtDiff_mk (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (hq : r ≤ q + 1) (x : filtZ A r p q) :
    filtDiff A r hr p q hq (mkFiltPage A r p q x) =
      mkFiltPage A r (p + r) (q + 1 - r) (filtZDiff A r p q hq x) := rfl

lemma filtDiff_sq (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (hq1 : r ≤ q + 1) (hq2 : r ≤ (q + 1 - r) + 1)
    (u : filtPage A r p q) :
    filtDiff A r hr (p + r) (q + 1 - r) hq2 (filtDiff A r hr p q hq1 u) = 0 := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A r p q u
  rw [filtDiff_mk, filtDiff_mk]
  have hz : filtZDiff A r (p + r) (q + 1 - r) hq2 (filtZDiff A r p q hq1 x) = 0 := by
    apply Subtype.ext
    change cochainCastDGA A _ (A.d _ (cochainCastDGA A _ (A.d (p + q) x.1))) = 0
    rw [d_cochainCastDGA, A.d_sq, map_zero, map_zero]
  rw [hz, map_zero]

private def filtDiffMulTerm1 (r p₁ q₁ p₂ q₂ : ℕ) (hq : r ≤ q₁ + q₂ + 1)
    (x : filtZ A r p₁ q₁) (y : filtZ A r p₂ q₂) :
    filtZ A r (p₁ + p₂ + r) (q₁ + q₂ + 1 - r) :=
  ⟨cochainCastDGA A (by omega : (p₁ + q₁ + 1) + (p₂ + q₂) = (p₁ + p₂ + r) + (q₁ + q₂ + 1 - r))
      (A.mul (p₁ + q₁ + 1) (p₂ + q₂) (A.d (p₁ + q₁) x.1) y.1),
   cochainCastDGA_mem_filt A _
     (filt_mono A (by omega : p₁ + p₂ + r ≤ (p₁ + r) + p₂) _
       (A.mul_filt (p₁ + r) p₂ _ _ _ _ x.2.2 y.2.1)),
   by
     rw [d_cochainCastDGA, A.d_mul, map_add]
     apply (A.filt _ _).add_mem
     · apply cochainCastDGA_mem_filt A
       apply mem_filt_eqRec A
       rw [A.d_sq, map_zero, LinearMap.zero_apply]
       exact (A.filt _ _).zero_mem
     · apply cochainCastDGA_mem_filt A
       exact filt_mono A (by omega) _ (A.mul_filt (p₁ + r) (p₂ + r) _ _ _ _ x.2.2 y.2.2)⟩

private def filtDiffMulTerm2 (r p₁ q₁ p₂ q₂ : ℕ) (hq : r ≤ q₁ + q₂ + 1)
    (x : filtZ A r p₁ q₁) (y : filtZ A r p₂ q₂) :
    filtZ A r (p₁ + p₂ + r) (q₁ + q₂ + 1 - r) :=
  ⟨cochainCastDGA A (by omega : (p₁ + q₁) + (p₂ + q₂ + 1) = (p₁ + p₂ + r) + (q₁ + q₂ + 1 - r))
      (A.mul (p₁ + q₁) (p₂ + q₂ + 1) x.1 (A.d (p₂ + q₂) y.1)),
   cochainCastDGA_mem_filt A _
     (filt_mono A (by omega : p₁ + p₂ + r ≤ p₁ + (p₂ + r)) _
       (A.mul_filt p₁ (p₂ + r) _ _ _ _ x.2.1 y.2.2)),
   by
     rw [d_cochainCastDGA, A.d_mul, map_add]
     apply (A.filt _ _).add_mem
     · apply cochainCastDGA_mem_filt A
       dsimp only
       apply mem_filt_eqRec A
       exact filt_mono A (by omega) _ (A.mul_filt (p₁ + r) (p₂ + r) _ _ _ _ x.2.2 y.2.2)
     · apply cochainCastDGA_mem_filt A
       rw [A.d_sq, map_zero]
       exact (A.filt _ _).zero_mem⟩

lemma filtDiff_mul (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ : ℕ) (hq : r ≤ q₁ + q₂ + 1)
    (u : filtPage A r p₁ q₁) (v : filtPage A r p₂ q₂) :
    filtDiff A r hr (p₁ + p₂) (q₁ + q₂) hq (filtMul A r hr p₁ q₁ p₂ q₂ u v) =
      (if h1 : r ≤ q₁ + 1 then
        filtPageCast A (by omega) (by omega)
          (filtMul A r hr (p₁ + r) (q₁ + 1 - r) p₂ q₂ (filtDiff A r hr p₁ q₁ h1 u) v)
       else 0) +
      (if h2 : r ≤ q₂ + 1 then
        filtPageCast A (by omega) (by omega)
          (filtMul A r hr p₁ q₁ (p₂ + r) (q₂ + 1 - r) u (filtDiff A r hr p₂ q₂ h2 v))
       else 0) := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A r p₁ q₁ u
  obtain ⟨y, rfl⟩ := mkFiltPage_surjective A r p₂ q₂ v
  rw [filtMul_mk, filtDiff_mk]
  have hterm1 : (if h1 : r ≤ q₁ + 1 then
        filtPageCast A (by omega) (by omega)
          (filtMul A r hr (p₁ + r) (q₁ + 1 - r) p₂ q₂
            (filtDiff A r hr p₁ q₁ h1 (mkFiltPage A r p₁ q₁ x)) (mkFiltPage A r p₂ q₂ y))
      else 0) = mkFiltPage A r (p₁ + p₂ + r) (q₁ + q₂ + 1 - r) (filtDiffMulTerm1 A r p₁ q₁ p₂ q₂ hq x y) := by
    split_ifs with h1
    · rw [filtDiff_mk, filtMul_mk, filtPageCast_mk]
      congr 1; apply Subtype.ext
      change cochainCastDGA A _ (cochainCastDGA A _
        (A.mul _ _ (cochainCastDGA A _ (A.d (p₁ + q₁) x.1)) y.1)) = _
      rw [cochainCastDGA_comp, mul_cochainCastDGA_left' A _ _ (by omega)]
      rfl
    · have hdx : A.d (p₁ + q₁) x.1 = 0 := filtZ_d_eq_zero_of_lt A (by omega) x
      symm
      have hz : filtDiffMulTerm1 A r p₁ q₁ p₂ q₂ hq x y = 0 := by
        apply Subtype.ext; simp [filtDiffMulTerm1, hdx]
      rw [hz, map_zero]
  have hterm2 : (if h2 : r ≤ q₂ + 1 then
        filtPageCast A (by omega) (by omega)
          (filtMul A r hr p₁ q₁ (p₂ + r) (q₂ + 1 - r)
            (mkFiltPage A r p₁ q₁ x) (filtDiff A r hr p₂ q₂ h2 (mkFiltPage A r p₂ q₂ y)))
      else 0) = mkFiltPage A r (p₁ + p₂ + r) (q₁ + q₂ + 1 - r) (filtDiffMulTerm2 A r p₁ q₁ p₂ q₂ hq x y) := by
    split_ifs with h2
    · rw [filtDiff_mk, filtMul_mk, filtPageCast_mk]
      congr 1; apply Subtype.ext
      change cochainCastDGA A _ (cochainCastDGA A _
        (A.mul _ _ x.1 (cochainCastDGA A _ (A.d (p₂ + q₂) y.1)))) = _
      rw [cochainCastDGA_comp, mul_cochainCastDGA_right' A _ _ (by omega)]
      rfl
    · have hdy : A.d (p₂ + q₂) y.1 = 0 := filtZ_d_eq_zero_of_lt A (by omega) y
      symm
      have hz : filtDiffMulTerm2 A r p₁ q₁ p₂ q₂ hq x y = 0 := by
        apply Subtype.ext; simp [filtDiffMulTerm2, hdy]
      rw [hz, map_zero]
  rw [hterm1, hterm2, ← map_add]
  congr 1; apply Subtype.ext
  change cochainCastDGA A _ (A.d _ (cochainCastDGA A _ (A.mul _ _ x.1 y.1))) =
    (filtDiffMulTerm1 A r p₁ q₁ p₂ q₂ hq x y).1 + (filtDiffMulTerm2 A r p₁ q₁ p₂ q₂ hq x y).1
  rw [d_cochainCastDGA, A.d_mul, map_add, map_add, cochainCastDGA_comp, cochainCastDGA_comp]
  simp only [cochainCastDGA_eqRec']
  rfl

end Differential

/-! ## Page Transition `E_r → E_{r+1}` and Abutment Vanishing -/

section NextAndAbutment

variable (A : BoundedFilteredMod2DGA)

/-- Every `d_r`-cycle in `E_r^{p,q}` (`r ≥ 1`) has a representative in `Z_{r+1}^{p,q}`. -/
lemma exists_rep_in_filtZ_succ (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (u : filtPage A r p q)
    (hu : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq u = 0) :
    ∃ x : filtZ A (r + 1) p q,
      mkFiltPage A r p q ⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩ = u := by
  obtain ⟨x₀, rfl⟩ := mkFiltPage_surjective A r p q u
  by_cases hq : r ≤ q + 1
  · have hzero := hu hq
    rw [filtDiff_mk] at hzero
    have hmem : filtZDiff A r p q hq x₀ ∈ filtDenom A r (p + r) (q + 1 - r) :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    change a + b = cochainCastDGA A (by omega : p + q + 1 = (p + r) + (q + 1 - r)) (A.d (p + q) x₀.1) at hab
    obtain ⟨z, hz, hdz⟩ := hb.2.2 (p + q) (by omega)
    have hz_filt : z ∈ A.filt (p + 1) (p + q) := filt_mono A (by omega : p + 1 ≤ (p + r) - (r - 1)) _ hz
    have hdx_eq : cochainCastDGA A (by omega : p + q + 1 = (p + r) + (q + 1 - r))
        (A.d (p + q) (x₀.1 + z)) = a := by
      rw [map_add, map_add, hdz, ← hab, add_assoc a b b, dga_add_self A b, add_zero]
    have hdx_filt : A.d (p + q) (x₀.1 + z) ∈ A.filt (p + (r + 1)) (p + q + 1) := by
      have ha' : cochainCastDGA A (by omega : (p + r) + (q + 1 - r) = p + q + 1) a ∈
          A.filt (p + (r + 1)) (p + q + 1) :=
        cochainCastDGA_mem_filt A _ (filt_mono A (by omega) _ ha)
      rw [← hdx_eq, cochainCastDGA_comp, cochainCastDGA_rfl] at ha'
      exact ha'
    refine ⟨⟨x₀.1 + z, (A.filt p _).add_mem x₀.2.1 (filt_mono A (by omega) _ hz_filt), hdx_filt⟩, ?_⟩
    apply (Submodule.Quotient.eq (filtDenom A r p q)).mpr
    change (x₀.1 + z) - x₀.1 ∈ A.filt (p + 1) (p + q) ⊔ filtB A r p q
    rw [dga_sub_eq_add, add_comm x₀.1 z, add_assoc, dga_add_self, add_zero]
    exact Submodule.mem_sup_left hz_filt
  · have hdx0 : A.d (p + q) x₀.1 = 0 := filtZ_d_eq_zero_of_lt A (by omega) x₀
    refine ⟨⟨x₀.1, x₀.2.1, by rw [hdx0]; exact (A.filt _ _).zero_mem⟩, rfl⟩

/-- Two `Z_{r+1}` representatives of the same `E_r` class define the same `E_{r+1}` class. -/
lemma mkFiltPage_succ_eq_of_mkFiltPage_eq (r p q : ℕ)
    (x y : filtZ A (r + 1) p q)
    (h : mkFiltPage A r p q ⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩ =
      mkFiltPage A r p q ⟨y.1, filtZ_mono A (Nat.le_succ r) p q y.2⟩) :
    mkFiltPage A (r + 1) p q x = mkFiltPage A (r + 1) p q y := by
  have hmem := (Submodule.Quotient.eq (filtDenom A r p q)).mp h
  exact (Submodule.Quotient.eq (filtDenom A (r + 1) p q)).mpr
    (filtDenom_mono A (Nat.le_succ r) p q (x - y) hmem)

/-- Canonical homology projection `ker(d_r^{p,q}) → E_{r+1}^{p,q}` (`r ≥ 1`). -/
noncomputable def filtNextPiece (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    (u : filtPage A r p q) (hu : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq u = 0) :
    filtPage A (r + 1) p q :=
  mkFiltPage A (r + 1) p q (Classical.choose (exists_rep_in_filtZ_succ A r hr p q u hu))

lemma filtNextPiece_mk (r : ℕ) (hr : 1 ≤ r) (p q : ℕ) (x : filtZ A (r + 1) p q)
    (hu : ∀ hq : r ≤ q + 1,
      filtDiff A r hr p q hq (mkFiltPage A r p q ⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩) = 0) :
    filtNextPiece A r hr p q (mkFiltPage A r p q ⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩) hu =
      mkFiltPage A (r + 1) p q x := by
  apply mkFiltPage_succ_eq_of_mkFiltPage_eq A r p q
  exact Classical.choose_spec (exists_rep_in_filtZ_succ A r hr p q _ hu)

lemma filtNextPiece_zero (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    (hu : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq 0 = 0) :
    filtNextPiece A r hr p q 0 hu = 0 := by
  simpa using filtNextPiece_mk A r hr p q 0 hu

lemma filtNextPiece_add (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    (u v : filtPage A r p q)
    (hu : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq u = 0)
    (hv : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq v = 0)
    (huv : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq (u + v) = 0) :
    filtNextPiece A r hr p q (u + v) huv =
      filtNextPiece A r hr p q u hu + filtNextPiece A r hr p q v hv := by
  obtain ⟨x, hx⟩ := exists_rep_in_filtZ_succ A r hr p q u hu
  obtain ⟨y, hy⟩ := exists_rep_in_filtZ_succ A r hr p q v hv
  subst hx; subst hy
  rw [filtNextPiece_mk, filtNextPiece_mk]
  unfold filtNextPiece
  refine Eq.trans ?_ (map_add (mkFiltPage A (r + 1) p q) x y)
  apply mkFiltPage_succ_eq_of_mkFiltPage_eq A r p q _ (x + y)
  have hspec := Classical.choose_spec (exists_rep_in_filtZ_succ A r hr p q _ huv)
  exact hspec.trans (by rw [← map_add]; rfl)

lemma filtNextPiece_one (r : ℕ) (hr : 1 ≤ r)
    (h1 : ∀ hq : r ≤ 0 + 1, filtDiff A r hr 0 0 hq (filtPageOne A r) = 0) :
    filtNextPiece A r hr 0 0 (filtPageOne A r) h1 = filtPageOne A (r + 1) := by
  let o : filtZ A (r + 1) 0 0 :=
    ⟨A.one, by rw [A.filt_zero]; trivial, by rw [A.d_one]; exact (A.filt _ _).zero_mem⟩
  exact filtNextPiece_mk A r hr 0 0 o h1

lemma filtNextPiece_mul (r : ℕ) (hr : 1 ≤ r) (p₁ q₁ p₂ q₂ : ℕ)
    (u : filtPage A r p₁ q₁) (v : filtPage A r p₂ q₂)
    (hu : ∀ hq : r ≤ q₁ + 1, filtDiff A r hr p₁ q₁ hq u = 0)
    (hv : ∀ hq : r ≤ q₂ + 1, filtDiff A r hr p₂ q₂ hq v = 0)
    (huv : ∀ hq : r ≤ q₁ + q₂ + 1,
      filtDiff A r hr (p₁ + p₂) (q₁ + q₂) hq (filtMul A r hr p₁ q₁ p₂ q₂ u v) = 0) :
    filtNextPiece A r hr (p₁ + p₂) (q₁ + q₂) (filtMul A r hr p₁ q₁ p₂ q₂ u v) huv =
      filtMul A (r + 1) (by omega) p₁ q₁ p₂ q₂
        (filtNextPiece A r hr p₁ q₁ u hu) (filtNextPiece A r hr p₂ q₂ v hv) := by
  obtain ⟨x, hx⟩ := exists_rep_in_filtZ_succ A r hr p₁ q₁ u hu
  obtain ⟨y, hy⟩ := exists_rep_in_filtZ_succ A r hr p₂ q₂ v hv
  subst hx; subst hy
  rw [filtNextPiece_mk, filtNextPiece_mk]
  unfold filtNextPiece
  refine Eq.trans ?_ (filtMul_mk A (r + 1) (by omega) p₁ q₁ p₂ q₂ x y).symm
  apply mkFiltPage_succ_eq_of_mkFiltPage_eq A r (p₁ + p₂) (q₁ + q₂) _ (filtZMul A (r + 1) p₁ q₁ p₂ q₂ x y)
  have hspec := Classical.choose_spec (exists_rep_in_filtZ_succ A r hr (p₁ + p₂) (q₁ + q₂) _ huv)
  exact hspec.trans rfl

lemma filtNextPiece_eq_zero_iff (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)
    (u : filtPage A r p q) (hu : ∀ hq : r ≤ q + 1, filtDiff A r hr p q hq u = 0) :
    filtNextPiece A r hr p q u hu = 0 ↔
      u = 0 ∨ (∃ (hpr : r ≤ p) (w : filtPage A r (p - r) (q + r - 1)),
        filtPageCast A (by omega) (by omega) (filtDiff A r hr (p - r) (q + r - 1) (by omega) w) = u) := by
  obtain ⟨x, hx⟩ := exists_rep_in_filtZ_succ A r hr p q u hu
  subst hx
  rw [filtNextPiece_mk]
  constructor
  · intro h0
    have hmem : x ∈ filtDenom A (r + 1) p q := (Submodule.Quotient.mk_eq_zero _).mp h0
    by_cases hpr : r ≤ p
    · rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
      change a + b = x.1 at hab
      rcases eq_or_ne (p + q) 0 with hpq0 | hpqne
      · omega
      · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpqne
        have hm : m + 1 = p + q := hm'.symm
        obtain ⟨z, hz, hdz⟩ := hb.2.2 m hm
        have hz_filt : z ∈ A.filt (p - r) m := by simpa using hz
        have hzm : m = (p - r) + (q + r - 1) := by omega
        let z' : A.cochain ((p - r) + (q + r - 1)) := cochainCastDGA A hzm z
        have hz'1 : z' ∈ A.filt (p - r) ((p - r) + (q + r - 1)) :=
          cochainCastDGA_mem_filt A hzm hz_filt
        have hz'2 : A.d ((p - r) + (q + r - 1)) z' ∈
            A.filt ((p - r) + r) ((p - r) + (q + r - 1) + 1) := by
          have hdz' : cochainCastDGA A (by omega : (p - r) + (q + r - 1) + 1 = p + q)
              (A.d ((p - r) + (q + r - 1)) z') = b := by
            dsimp [z']
            rw [d_cochainCastDGA, cochainCastDGA_comp]
            exact hdz
          have hb' : cochainCastDGA A (by omega : p + q = (p - r) + (q + r - 1) + 1) b ∈
              A.filt ((p - r) + r) ((p - r) + (q + r - 1) + 1) :=
            cochainCastDGA_mem_filt A _ (filt_mono A (by omega) _ hb.1)
          rw [← hdz', cochainCastDGA_comp, cochainCastDGA_rfl] at hb'
          exact hb'
        right
        refine ⟨hpr, mkFiltPage A r (p - r) (q + r - 1) ⟨z', hz'1, hz'2⟩, ?_⟩
        rw [filtDiff_mk, filtPageCast_mk]
        apply (Submodule.Quotient.eq (filtDenom A r p q)).mpr
        change cochainCastDGA A _ (cochainCastDGA A _ (A.d _ z')) - x.1 ∈
          A.filt (p + 1) (p + q) ⊔ filtB A r p q
        have hdz'' : cochainCastDGA A (by omega : ((p - r) + r) + ((q + r - 1) + 1 - r) = p + q)
            (cochainCastDGA A (by omega) (A.d ((p - r) + (q + r - 1)) z')) = b := by
          dsimp [z']
          rw [cochainCastDGA_comp, d_cochainCastDGA, cochainCastDGA_comp]
          exact hdz
        rw [hdz'', ← hab, dga_sub_eq_add, add_comm a b, ← add_assoc, dga_add_self, zero_add]
        exact Submodule.mem_sup_left ha
    · left
      have hmem_r : (⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩ : filtZ A r p q) ∈
          filtDenom A r p q := (filtDenom_iff_of_lt A (by omega) x).mp hmem
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmem_r
  · rintro (h0 | ⟨hpr, w, hw⟩)
    · have hmem_r : (⟨x.1, filtZ_mono A (Nat.le_succ r) p q x.2⟩ : filtZ A r p q) ∈
          filtDenom A r p q := (Submodule.Quotient.mk_eq_zero _).mp h0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (filtDenom_mono A (Nat.le_succ r) p q x hmem_r)
    · obtain ⟨z, rfl⟩ := mkFiltPage_surjective A r (p - r) (q + r - 1) w
      rw [filtDiff_mk, filtPageCast_mk] at hw
      have hdiff := (Submodule.Quotient.eq (filtDenom A r p q)).mp hw
      have hdiff_succ : _ ∈ filtDenom A (r + 1) p q :=
        filtDenom_mono A (Nat.le_succ r) p q
          ⟨(cochainCastDGA A (by omega) (filtZDiff A r (p - r) (q + r - 1) (by omega) z).1) - x.1,
           by
             have h1 : cochainCastDGA A (by omega) (filtZDiff A r (p - r) (q + r - 1) (by omega) z).1 ∈
                 A.filt p (p + q) :=
               cochainCastDGA_mem_filt A _
                 (filt_mono A (by omega) _ (filtZDiff A r (p - r) (q + r - 1) (by omega) z).2.1)
             exact (A.filt p _).sub_mem h1 x.2.1,
           by
             rw [map_sub]
             have h1 : A.d (p + q) (cochainCastDGA A (by omega)
                 (filtZDiff A r (p - r) (q + r - 1) (by omega) z).1) = 0 := by
               change A.d (p + q) (cochainCastDGA A _ (cochainCastDGA A _ (A.d _ z.1))) = 0
               rw [cochainCastDGA_comp, d_cochainCastDGA, A.d_sq, map_zero]
             rw [h1, zero_sub, dga_neg_eq]
             exact x.2.2⟩
          hdiff
      have hdz_mem : cochainCastDGA A (by omega)
          (filtZDiff A r (p - r) (q + r - 1) (by omega) z).1 ∈ filtB A (r + 1) p q := by
        refine ⟨cochainCastDGA_mem_filt A _
          (filt_mono A (by omega) _ (filtZDiff A r (p - r) (q + r - 1) (by omega) z).2.1),
          fun h0 => by omega, fun m hm => ?_⟩
        have heqm : (p - r) + (q + r - 1) = m := by omega
        refine ⟨cochainCastDGA A heqm z.1,
          cochainCastDGA_mem_filt A heqm (filt_mono A (by omega) _ z.2.1), ?_⟩
        change cochainCastDGA A hm (A.d m (cochainCastDGA A heqm z.1)) =
          cochainCastDGA A _ (cochainCastDGA A _ (A.d _ z.1))
        rw [d_cochainCastDGA, cochainCastDGA_comp, cochainCastDGA_comp]
      have hx_mem : x ∈ filtDenom A (r + 1) p q := by
        change x.1 ∈ A.filt (p + 1) (p + q) ⊔ filtB A (r + 1) p q
        have hsum : x.1 = (cochainCastDGA A (by omega)
            (filtZDiff A r (p - r) (q + r - 1) (by omega) z).1 - x.1) +
            cochainCastDGA A (by omega)
              (filtZDiff A r (p - r) (q + r - 1) (by omega) z).1 := by
          rw [dga_sub_eq_add, add_comm _ x.1, add_assoc, dga_add_self, add_zero]
        rw [hsum]
        exact Submodule.add_mem _ hdiff_succ (Submodule.mem_sup_right hdz_mem)
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx_mem

/-- Abutment vanishing: for `(p, q) ≠ (0, 0)`, `E_{max p q + 2}^{p, q} = 0`. -/
lemma filtPage_abutment_vanish
    (htotal : ∀ (m : ℕ) (z : A.cochain (m + 1)), A.d (m + 1) z = 0 → ∃ w : A.cochain m, A.d m w = z)
    (p q : ℕ) (hpq : (p, q) ≠ (0, 0)) (u : filtPage A (max p q + 2) p q) : u = 0 := by
  obtain ⟨x, rfl⟩ := mkFiltPage_surjective A (max p q + 2) p q u
  have hdx : A.d (p + q) x.1 = 0 := filtZ_d_eq_zero_of_lt A (by omega) x
  have hpq_ne : p + q ≠ 0 := by
    intro h0; apply hpq; ext <;> omega
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpq_ne
  have hm : m + 1 = p + q := hm'.symm
  have hdx' : A.d (m + 1) (cochainCastDGA A hm.symm x.1) = 0 := by
    rw [d_cochainCastDGA, hdx, map_zero]
  obtain ⟨w, hw⟩ := htotal m (cochainCastDGA A hm.symm x.1) hdx'
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.mem_sup_right
  refine ⟨x.2.1, fun h0 => absurd h0 hpq_ne, fun m' hm'' => ?_⟩
  have heqm : m = m' := by omega
  refine ⟨cochainCastDGA A heqm w, ?_, ?_⟩
  · have hsub : p - (max p q + 2 - 1) = 0 := by omega
    rw [hsub, A.filt_zero]; trivial
  · rw [d_cochainCastDGA, hw, cochainCastDGA_comp, cochainCastDGA_comp, cochainCastDGA_rfl]
    rfl

end NextAndAbutment

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageOps
