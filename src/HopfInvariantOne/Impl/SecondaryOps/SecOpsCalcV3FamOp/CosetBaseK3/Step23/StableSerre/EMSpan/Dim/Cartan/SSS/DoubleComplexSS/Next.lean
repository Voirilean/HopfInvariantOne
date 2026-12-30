import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS.Diff

/-!
# Spectral Sequence Page Transitions `nextE r` and Abutment

Constructs `nextE r : ker (dE r) → E (r + 1)` and proves `nextE_add`, `nextE_one`,
`nextE_mul`, `nextE_mem`, `nextE_surj`, `nextE_ker`, commutativity propagation from `E 2`,
and abutment vanishing from positive-degree total acyclicity.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

open scoped DirectSum Classical

namespace BigradedDGA

variable (D : BigradedDGA)

lemma exists_lift_Z_succ {r p q : ℕ} {v : D.Epq r p q} (hv : D.dEpq r p q v = 0) :
    ∃ x : D.Z (r + 1) p q, D.mkEpq r p q ⟨x.1, D.Z_succ_le_Z r p q x.2⟩ = v := by
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    by_cases h : r ≤ q + 1
    · have hdz : D.d z.1 ∈ D.B r (p + r) (q + 1 - r) := by
        dsimp only [dEpq] at hv
        rw [dif_pos h, LinearMap.comp_apply] at hv
        have hv0 : D.dEpqRaw r p q h (D.mkEpq r p q z) = 0 := by
          have := congrArg (fun f : D.E r => f (p + r, q + 1 - r)) hv
          dsimp only at this
          rwa [D.ofEpq_apply_same] at this
        exact (D.mkEpq_eq_zero r (p + r) (q + 1 - r) ⟨D.d z.1, D.d_mem_Z h z.2⟩).mp hv0
      rcases Submodule.mem_sup.mp hdz with ⟨u, hu, w, hw, hsum⟩
      rcases hw.2 with ⟨y, hyF, rfl⟩
      let x : D.T := z.1 + D.totProj (p + q) y
      have hyF' : y ∈ D.F (p + 1) := D.F_antitone (by omega) hyF
      have hdx : D.d x = u := by
        have h1 : D.d x = D.d z.1 + D.totProj (p + q + 1) (D.d y) := by
          rw [map_add, D.d_totProj]
        have h2 : D.totProj (p + q + 1) (D.d z.1) = D.d z.1 :=
          D.totProj_of_mem (D.d_mem_totPiece z.2.1.2)
        have h3 : D.totProj (p + q + 1) u = u := by
          have huT := hu.1.1.2
          have heq : (p + r) + (q + 1 - r) = p + q + 1 := by omega
          rw [heq] at huT
          exact D.totProj_of_mem huT
        rw [h1, ← h2, ← hsum, map_add, h3, add_assoc, D.add_self_eq_zero, add_zero]
      have hxZ : x ∈ D.Z (r + 1) p q := by
        refine ⟨⟨Submodule.add_mem _ z.2.1.1 (D.F_antitone (by omega) (D.totProj_mem_F hyF')),
          Submodule.add_mem _ z.2.1.2 (D.totProj_mem (p + q) y)⟩, ?_⟩
        show D.d x ∈ D.F (p + (r + 1))
        rw [hdx]; exact D.F_antitone (by omega) hu.2
      refine ⟨⟨x, hxZ⟩, (D.mkEpq_eq r p q _ z).mpr ?_⟩
      show x - z.1 ∈ D.B r p q
      rw [D.sub_eq_add_zmod2]
      have hdiff : x + z.1 = D.totProj (p + q) y := by
        dsimp only [x]; rw [add_comm z.1, add_assoc, D.add_self_eq_zero, add_zero]
      rw [hdiff]
      refine Submodule.mem_sup_left ⟨?_, D.totProj_mem_F hyF'⟩
      rw [← hdiff]
      exact Submodule.add_mem _ (D.Z_succ_le_Z r p q hxZ) z.2
    · have hdz : D.d z.1 = 0 := D.d_eq_zero_of_lt (by omega) z.2
      refine ⟨⟨z.1, ⟨z.2.1, ?_⟩⟩, rfl⟩
      show D.d z.1 ∈ D.F (p + (r + 1))
      rw [hdz]; exact Submodule.zero_mem _

lemma B_of_Z_succ_and_B {r p q : ℕ} {x : D.T}
    (hxZ : x ∈ D.Z (r + 1) p q) (hxB : x ∈ D.B r p q) :
    x ∈ D.B (r + 1) p q := by
  rcases Submodule.mem_sup.mp hxB with ⟨u, hu, v, hv, rfl⟩
  rcases hv.2 with ⟨z, hzF, rfl⟩
  have huZ : u ∈ D.Z (r + 1) p q := by
    refine ⟨hu.1.1, ?_⟩
    show D.d u ∈ D.F (p + (r + 1))
    have hdu : D.d u = D.d (u + D.d z) := by rw [map_add, D.d_sq, add_zero]
    rw [hdu]; exact hxZ.2
  have hvZ : D.d z ∈ D.Z (r + 1) p q := by
    refine ⟨hv.1.1, ?_⟩
    show D.d (D.d z) ∈ D.F _; rw [D.d_sq]; exact Submodule.zero_mem _
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨huZ, hu.2⟩) ?_
  refine Submodule.mem_sup_right ⟨hvZ, ⟨z, D.F_antitone (by omega) hzF, rfl⟩⟩

/-- Coordinatewise page transition `nextEpq r p q`. -/
noncomputable def nextEpq (r p q : ℕ) (v : D.Epq r p q) (hv : D.dEpq r p q v = 0) :
    D.Epq (r + 1) p q :=
  D.mkEpq (r + 1) p q (Classical.choose (D.exists_lift_Z_succ hv))

lemma nextEpq_eq {r p q : ℕ} {v : D.Epq r p q} (hv : D.dEpq r p q v = 0)
    (x : D.Z (r + 1) p q) (hx : D.mkEpq r p q ⟨x.1, D.Z_succ_le_Z r p q x.2⟩ = v) :
    D.nextEpq r p q v hv = D.mkEpq (r + 1) p q x := by
  unfold nextEpq
  set y := Classical.choose (D.exists_lift_Z_succ hv)
  have hy : D.mkEpq r p q ⟨y.1, D.Z_succ_le_Z r p q y.2⟩ = v :=
    Classical.choose_spec (D.exists_lift_Z_succ hv)
  have hB : y.1 - x.1 ∈ D.B r p q := (D.mkEpq_eq r p q _ _).mp (hy.trans hx.symm)
  exact (D.mkEpq_eq (r + 1) p q y x).mpr
    (D.B_of_Z_succ_and_B (Submodule.sub_mem _ y.2 x.2) hB)

lemma nextEpq_zero {r p q : ℕ} {v : D.Epq r p q} (hv : D.dEpq r p q v = 0) (hv0 : v = 0) :
    D.nextEpq r p q v hv = 0 :=
  D.nextEpq_eq hv 0 (by rw [hv0]; rfl)

/-- Page transition map `nextE r : ker (dE r) → E (r + 1)`. -/
noncomputable def nextE (r : ℕ) (x : { x : D.E r // D.dE r x = 0 }) : D.E (r + 1) :=
  ∑ pq ∈ x.1.support,
    D.ofEpq (r + 1) pq.1 pq.2
      (D.nextEpq r pq.1 pq.2 (x.1 pq) (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2))

lemma nextE_apply (r : ℕ) (x : { x : D.E r // D.dE r x = 0 }) (pq : ℕ × ℕ) :
    (D.nextE r x) pq =
      D.nextEpq r pq.1 pq.2 (x.1 pq) (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2) := by
  unfold nextE
  rw [DFinsupp.finset_sum_apply]
  have hterm : ∀ i ∈ x.1.support,
      (D.ofEpq (r + 1) i.1 i.2
        (D.nextEpq r i.1 i.2 (x.1 i) (D.dEpq_eq_zero_of_dE_eq_zero x.2 i.1 i.2))) pq =
        if i = pq then
          D.nextEpq r pq.1 pq.2 (x.1 pq) (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2)
        else 0 := by
    intro i _
    by_cases h : i = pq
    · subst h; rw [if_pos rfl, D.ofEpq_apply_same]
    · rw [if_neg h, D.ofEpq_apply_ne (r + 1) i.1 i.2 _ pq h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · simp only [DFinsupp.mem_support_iff, ne_eq, not_not] at hmem
    exact (D.nextEpq_zero _ hmem).symm

lemma nextE_of_mk (r p q : ℕ) (z : D.Z (r + 1) p q)
    (hz : D.dE r (D.ofEpq r p q (D.mkEpq r p q ⟨z.1, D.Z_succ_le_Z r p q z.2⟩)) = 0) :
    D.nextE r ⟨D.ofEpq r p q (D.mkEpq r p q ⟨z.1, D.Z_succ_le_Z r p q z.2⟩), hz⟩ =
      D.ofEpq (r + 1) p q (D.mkEpq (r + 1) p q z) := by
  ext pq
  rw [D.nextE_apply]
  by_cases h : (p, q) = pq
  · subst h
    rw [D.nextEpq_eq _ z (D.ofEpq_apply_same r p q _).symm, D.ofEpq_apply_same]
  · rw [D.nextEpq_zero _ (D.ofEpq_apply_ne r p q _ pq h), D.ofEpq_apply_ne (r + 1) p q _ pq h]

lemma nextE_add (r : ℕ) (x y : { x : D.E r // D.dE r x = 0 }) :
    D.nextE r ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩ = D.nextE r x + D.nextE r y := by
  ext pq
  rw [DFinsupp.add_apply, D.nextE_apply, D.nextE_apply, D.nextE_apply]
  obtain ⟨a, ha⟩ := D.exists_lift_Z_succ (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2)
  obtain ⟨b, hb⟩ := D.exists_lift_Z_succ (D.dEpq_eq_zero_of_dE_eq_zero y.2 pq.1 pq.2)
  have h1 := D.nextEpq_eq (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2) a ha
  have h2 := D.nextEpq_eq (D.dEpq_eq_zero_of_dE_eq_zero y.2 pq.1 pq.2) b hb
  conv_rhs => rw [h1, h2, ← map_add]
  refine D.nextEpq_eq _ (a + b) ?_
  rw [DFinsupp.add_apply, ← ha, ← hb, ← map_add]
  congr 1

lemma nextE_zero (r : ℕ) : D.nextE r ⟨0, map_zero _⟩ = 0 := by
  ext pq; rw [D.nextE_apply]; exact D.nextEpq_zero _ rfl

/-- `nextE r` packaged as an `AddMonoidHom` on `LinearMap.ker (D.dE r)`. -/
noncomputable def nextEHom (r : ℕ) : LinearMap.ker (D.dE r) →+ D.E (r + 1) where
  toFun x := D.nextE r ⟨x.1, x.2⟩
  map_zero' := D.nextE_zero r
  map_add' x y := D.nextE_add r ⟨x.1, x.2⟩ ⟨y.1, y.2⟩

private lemma nextEHom_finset_sum {ι : Type*} (r : ℕ) (s : Finset ι)
    (f : ι → LinearMap.ker (D.dE r)) :
    D.nextEHom r (∑ i ∈ s, f i) = ∑ i ∈ s, D.nextEHom r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact D.nextE_zero r
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma nextE_one (r : ℕ) :
    D.nextE r ⟨D.oneE r, by
      unfold oneE; rw [D.dE_of_mk]; split_ifs with h
      · have h0 : (⟨D.d (1 : D.T), D.d_mem_Z h (D.one_mem_Z r)⟩ :
            D.Z r (0 + r) (0 + 1 - r)) = 0 := by
          apply Subtype.ext
          have h1 := D.d_leibniz (1 : D.T) 1
          rw [mul_one (1 : D.T), mul_one (D.d 1), one_mul (D.d 1), D.add_self_eq_zero] at h1
          exact h1
        rw [h0, map_zero, map_zero]
      · rfl⟩ = D.oneE (r + 1) :=
  D.nextE_of_mk r 0 0 ⟨1, D.one_mem_Z (r + 1)⟩ _

private lemma sum_ofEpq_eq (r : ℕ) (u : D.E r) :
    ∑ pq ∈ u.support, D.ofEpq r pq.1 pq.2 (u pq) = u := by
  ext pq
  rw [DFinsupp.finset_sum_apply]
  have ht : ∀ i ∈ u.support, (D.ofEpq r i.1 i.2 (u i)) pq = if i = pq then u pq else 0 := by
    intro i _
    by_cases h : i = pq
    · subst h; rw [if_pos rfl, D.ofEpq_apply_same]
    · rw [if_neg h, D.ofEpq_apply_ne r i.1 i.2 (u i) pq h]
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp only [DFinsupp.mem_support_iff, ne_eq, not_not] at hm; exact hm.symm

private lemma nextE_mul_ofEpq (r p₁ q₁ p₂ q₂ : ℕ)
    (v₁ : D.Epq r p₁ q₁) (hv₁ : D.dEpq r p₁ q₁ v₁ = 0)
    (v₂ : D.Epq r p₂ q₂) (hv₂ : D.dEpq r p₂ q₂ v₂ = 0)
    (hm : D.dE r (D.mulE r (D.ofEpq r p₁ q₁ v₁) (D.ofEpq r p₂ q₂ v₂)) = 0) :
    D.nextE r ⟨D.mulE r (D.ofEpq r p₁ q₁ v₁) (D.ofEpq r p₂ q₂ v₂), hm⟩ =
      D.mulE (r + 1) (D.ofEpq (r + 1) p₁ q₁ (D.nextEpq r p₁ q₁ v₁ hv₁))
        (D.ofEpq (r + 1) p₂ q₂ (D.nextEpq r p₂ q₂ v₂ hv₂)) := by
  obtain ⟨a, ha⟩ := D.exists_lift_Z_succ hv₁
  obtain ⟨b, hb⟩ := D.exists_lift_Z_succ hv₂
  have h1 := D.nextEpq_eq hv₁ a ha
  have h2 := D.nextEpq_eq hv₂ b hb
  conv_rhs => rw [h1, h2, D.mulE_of_mk (r + 1)]
  have hmul_eq : D.mulE r (D.ofEpq r p₁ q₁ v₁) (D.ofEpq r p₂ q₂ v₂) =
      D.ofEpq r (p₁ + p₂) (q₁ + q₂)
        (D.mkEpq r (p₁ + p₂) (q₁ + q₂)
          ⟨a.1 * b.1, D.Z_succ_le_Z r _ _ (D.Z_mul_Z a.2 b.2)⟩) := by
    rw [← ha, ← hb, D.mulE_of_mk]
  have hsub : (⟨D.mulE r (D.ofEpq r p₁ q₁ v₁) (D.ofEpq r p₂ q₂ v₂), hm⟩ :
      { u : D.E r // D.dE r u = 0 }) =
      ⟨D.ofEpq r (p₁ + p₂) (q₁ + q₂)
        (D.mkEpq r (p₁ + p₂) (q₁ + q₂)
          ⟨a.1 * b.1, D.Z_succ_le_Z r _ _ (D.Z_mul_Z a.2 b.2)⟩), by
        rw [← hmul_eq]; exact hm⟩ := Subtype.ext hmul_eq
  rw [hsub]
  exact D.nextE_of_mk r (p₁ + p₂) (q₁ + q₂) ⟨a.1 * b.1, D.Z_mul_Z a.2 b.2⟩ _

private lemma nextE_eq_of_val_eq (r : ℕ) {a b : D.E r} (ha : D.dE r a = 0) (hb : D.dE r b = 0)
    (h : a = b) : D.nextE r ⟨a, ha⟩ = D.nextE r ⟨b, hb⟩ := by
  subst h; rfl

private lemma nextE_mul_left_sum (r : ℕ) (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → D.E r)
    (hf : ∀ pq ∈ s, D.dE r (f pq) = 0)
    (y : { u : D.E r // D.dE r u = 0 })
    (hstep : ∀ pq (hpq : pq ∈ s) (hm : D.dE r (D.mulE r (f pq) y.1) = 0),
      D.nextE r ⟨D.mulE r (f pq) y.1, hm⟩ =
        D.mulE (r + 1) (D.nextE r ⟨f pq, hf pq hpq⟩) (D.nextE r y))
    (hsum : D.dE r (∑ pq ∈ s, f pq) = 0)
    (hm : D.dE r (D.mulE r (∑ pq ∈ s, f pq) y.1) = 0) :
    D.nextE r ⟨D.mulE r (∑ pq ∈ s, f pq) y.1, hm⟩ =
      D.mulE (r + 1) (D.nextE r ⟨∑ pq ∈ s, f pq, hsum⟩) (D.nextE r y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [D.nextE_eq_of_val_eq r hm (map_zero _) (by simp),
      D.nextE_eq_of_val_eq r hsum (map_zero _) (by simp),
      D.nextE_zero, map_zero, LinearMap.zero_apply]
  | @insert a s ha ih =>
    have hfa : D.dE r (f a) = 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ pq ∈ s, D.dE r (f pq) = 0 := fun pq hpq => hf pq (Finset.mem_insert_of_mem hpq)
    have hsums : D.dE r (∑ pq ∈ s, f pq) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun pq hpq => hfs pq hpq
    have hma : D.dE r (D.mulE r (f a) y.1) = 0 := by
      rw [D.dE_leibniz, hfa, y.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hms : D.dE r (D.mulE r (∑ pq ∈ s, f pq) y.1) = 0 := by
      rw [D.dE_leibniz, hsums, y.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hL : D.mulE r (∑ pq ∈ insert a s, f pq) y.1 =
        D.mulE r (f a) y.1 + D.mulE r (∑ pq ∈ s, f pq) y.1 := by
      rw [Finset.sum_insert ha, map_add, LinearMap.add_apply]
    have hR : ∑ pq ∈ insert a s, f pq = f a + ∑ pq ∈ s, f pq := Finset.sum_insert ha
    rw [D.nextE_eq_of_val_eq r hm (by rw [map_add, hma, hms, add_zero]) hL,
      D.nextE_eq_of_val_eq r hsum (by rw [map_add, hfa, hsums, add_zero]) hR,
      D.nextE_add r ⟨D.mulE r (f a) y.1, hma⟩ ⟨D.mulE r (∑ pq ∈ s, f pq) y.1, hms⟩,
      D.nextE_add r ⟨f a, hfa⟩ ⟨∑ pq ∈ s, f pq, hsums⟩,
      map_add, LinearMap.add_apply,
      hstep a (Finset.mem_insert_self a s) hma,
      ih hfs (fun pq hpq => hstep pq (Finset.mem_insert_of_mem hpq)) hsums hms]

private lemma nextE_mul_right_sum (r : ℕ) (x : { u : D.E r // D.dE r u = 0 })
    (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → D.E r)
    (hg : ∀ pq ∈ s, D.dE r (g pq) = 0)
    (hstep : ∀ pq (hpq : pq ∈ s) (hm : D.dE r (D.mulE r x.1 (g pq)) = 0),
      D.nextE r ⟨D.mulE r x.1 (g pq), hm⟩ =
        D.mulE (r + 1) (D.nextE r x) (D.nextE r ⟨g pq, hg pq hpq⟩))
    (hsum : D.dE r (∑ pq ∈ s, g pq) = 0)
    (hm : D.dE r (D.mulE r x.1 (∑ pq ∈ s, g pq)) = 0) :
    D.nextE r ⟨D.mulE r x.1 (∑ pq ∈ s, g pq), hm⟩ =
      D.mulE (r + 1) (D.nextE r x) (D.nextE r ⟨∑ pq ∈ s, g pq, hsum⟩) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [D.nextE_eq_of_val_eq r hm (map_zero _) (by simp),
      D.nextE_eq_of_val_eq r hsum (map_zero _) (by simp),
      D.nextE_zero, map_zero]
  | @insert a s ha ih =>
    have hga : D.dE r (g a) = 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ pq ∈ s, D.dE r (g pq) = 0 := fun pq hpq => hg pq (Finset.mem_insert_of_mem hpq)
    have hsums : D.dE r (∑ pq ∈ s, g pq) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun pq hpq => hgs pq hpq
    have hma : D.dE r (D.mulE r x.1 (g a)) = 0 := by
      rw [D.dE_leibniz, x.2, hga, map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hms : D.dE r (D.mulE r x.1 (∑ pq ∈ s, g pq)) = 0 := by
      rw [D.dE_leibniz, x.2, hsums, map_zero, LinearMap.zero_apply, map_zero, add_zero]
    have hL : D.mulE r x.1 (∑ pq ∈ insert a s, g pq) =
        D.mulE r x.1 (g a) + D.mulE r x.1 (∑ pq ∈ s, g pq) := by
      rw [Finset.sum_insert ha, map_add]
    have hR : ∑ pq ∈ insert a s, g pq = g a + ∑ pq ∈ s, g pq := Finset.sum_insert ha
    rw [D.nextE_eq_of_val_eq r hm (by rw [map_add, hma, hms, add_zero]) hL,
      D.nextE_eq_of_val_eq r hsum (by rw [map_add, hga, hsums, add_zero]) hR,
      D.nextE_add r ⟨D.mulE r x.1 (g a), hma⟩ ⟨D.mulE r x.1 (∑ pq ∈ s, g pq), hms⟩,
      D.nextE_add r ⟨g a, hga⟩ ⟨∑ pq ∈ s, g pq, hsums⟩,
      map_add,
      hstep a (Finset.mem_insert_self a s) hma,
      ih hgs (fun pq hpq => hstep pq (Finset.mem_insert_of_mem hpq)) hsums hms]

lemma nextE_mul (r : ℕ) (x y : { x : D.E r // D.dE r x = 0 }) :
    D.nextE r ⟨D.mulE r x.1 y.1, by
      rw [D.dE_leibniz, x.2, y.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]⟩ =
      D.mulE (r + 1) (D.nextE r x) (D.nextE r y) := by
  have hx_eq : x.1 = ∑ pq ∈ x.1.support, D.ofEpq r pq.1 pq.2 (x.1 pq) :=
    (D.sum_ofEpq_eq r x.1).symm
  have hy_eq : y.1 = ∑ pq ∈ y.1.support, D.ofEpq r pq.1 pq.2 (y.1 pq) :=
    (D.sum_ofEpq_eq r y.1).symm
  have hx_term : ∀ pq ∈ x.1.support, D.dE r (D.ofEpq r pq.1 pq.2 (x.1 pq)) = 0 := fun pq _ => by
    rw [D.dE_ofEpq]; exact D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2
  have hy_term : ∀ pq ∈ y.1.support, D.dE r (D.ofEpq r pq.1 pq.2 (y.1 pq)) = 0 := fun pq _ => by
    rw [D.dE_ofEpq]; exact D.dEpq_eq_zero_of_dE_eq_zero y.2 pq.1 pq.2
  have hxsum : D.dE r (∑ pq ∈ x.1.support, D.ofEpq r pq.1 pq.2 (x.1 pq)) = 0 := by
    rw [← hx_eq]; exact x.2
  have hysum : D.dE r (∑ pq ∈ y.1.support, D.ofEpq r pq.1 pq.2 (y.1 pq)) = 0 := by
    rw [← hy_eq]; exact y.2
  have hmL : D.dE r (D.mulE r (∑ pq ∈ x.1.support, D.ofEpq r pq.1 pq.2 (x.1 pq)) y.1) = 0 := by
    rw [← hx_eq, D.dE_leibniz, x.2, y.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  rw [D.nextE_eq_of_val_eq r _ hmL (show D.mulE r x.1 y.1 =
        D.mulE r (∑ pq ∈ x.1.support, D.ofEpq r pq.1 pq.2 (x.1 pq)) y.1 by rw [← hx_eq])]
  rw [D.nextE_mul_left_sum r x.1.support (fun pq => D.ofEpq r pq.1 pq.2 (x.1 pq)) hx_term y
    (fun pq₁ hpq₁ hm₁ => ?_) hxsum hmL]
  · congr 2; exact D.nextE_eq_of_val_eq r hxsum x.2 hx_eq.symm
  · have hmR : D.dE r (D.mulE r (D.ofEpq r pq₁.1 pq₁.2 (x.1 pq₁))
        (∑ pq ∈ y.1.support, D.ofEpq r pq.1 pq.2 (y.1 pq))) = 0 := by
      rw [← hy_eq]; exact hm₁
    rw [D.nextE_eq_of_val_eq r hm₁ hmR (show D.mulE r (D.ofEpq r pq₁.1 pq₁.2 (x.1 pq₁)) y.1 =
          D.mulE r (D.ofEpq r pq₁.1 pq₁.2 (x.1 pq₁))
            (∑ pq ∈ y.1.support, D.ofEpq r pq.1 pq.2 (y.1 pq)) by rw [← hy_eq])]
    rw [D.nextE_mul_right_sum r ⟨D.ofEpq r pq₁.1 pq₁.2 (x.1 pq₁), hx_term pq₁ hpq₁⟩
      y.1.support (fun pq => D.ofEpq r pq.1 pq.2 (y.1 pq)) hy_term
      (fun pq₂ hpq₂ hm₂ => ?_) hysum hmR]
    · congr 1; exact D.nextE_eq_of_val_eq r hysum y.2 hy_eq.symm
    · have hx0 : D.dEpq r pq₁.1 pq₁.2 (x.1 pq₁) = 0 :=
        D.dEpq_eq_zero_of_dE_eq_zero x.2 pq₁.1 pq₁.2
      have hy0 : D.dEpq r pq₂.1 pq₂.2 (y.1 pq₂) = 0 :=
        D.dEpq_eq_zero_of_dE_eq_zero y.2 pq₂.1 pq₂.2
      have h1 := D.nextE_mul_ofEpq r pq₁.1 pq₁.2 pq₂.1 pq₂.2 (x.1 pq₁) hx0 (y.1 pq₂) hy0 hm₂
      refine h1.trans ?_
      refine congrArg₂ (fun a b => D.mulE (r + 1) a b) ?_ ?_
      · obtain ⟨zx, hzx⟩ := D.exists_lift_Z_succ hx0
        have heq1 : (⟨D.ofEpq r pq₁.1 pq₁.2 (x.1 pq₁), hx_term pq₁ hpq₁⟩ :
            { u : D.E r // D.dE r u = 0 }) =
            ⟨D.ofEpq r pq₁.1 pq₁.2 (D.mkEpq r pq₁.1 pq₁.2 ⟨zx.1, D.Z_succ_le_Z r pq₁.1 pq₁.2 zx.2⟩),
              by rw [hzx]; exact hx_term pq₁ hpq₁⟩ := Subtype.ext (by dsimp only; rw [hzx])
        rw [heq1, D.nextE_of_mk]
        congr 1; exact D.nextEpq_eq hx0 zx hzx
      · obtain ⟨zy, hzy⟩ := D.exists_lift_Z_succ hy0
        have heq2 : (⟨D.ofEpq r pq₂.1 pq₂.2 (y.1 pq₂), hy_term pq₂ hpq₂⟩ :
            { u : D.E r // D.dE r u = 0 }) =
            ⟨D.ofEpq r pq₂.1 pq₂.2 (D.mkEpq r pq₂.1 pq₂.2 ⟨zy.1, D.Z_succ_le_Z r pq₂.1 pq₂.2 zy.2⟩),
              by rw [hzy]; exact hy_term pq₂ hpq₂⟩ := Subtype.ext (by dsimp only; rw [hzy])
        rw [heq2, D.nextE_of_mk]
        congr 1; exact D.nextEpq_eq hy0 zy hzy

lemma nextE_mem (r p q : ℕ) (x : { x : D.E r // D.dE r x = 0 }) (hx : x.1 ∈ D.E_piece r p q) :
    D.nextE r x ∈ D.E_piece (r + 1) p q := by
  rcases hx with ⟨v, hv⟩
  obtain ⟨z, hz⟩ := D.exists_lift_Z_succ (show D.dEpq r p q v = 0 by
    have h := D.dEpq_eq_zero_of_dE_eq_zero x.2 p q
    rwa [← hv, D.ofEpq_apply_same] at h)
  have hxeq : x.1 = D.ofEpq r p q (D.mkEpq r p q ⟨z.1, D.Z_succ_le_Z r p q z.2⟩) := by
    rw [hz, hv]
  have hsub : x = ⟨D.ofEpq r p q (D.mkEpq r p q ⟨z.1, D.Z_succ_le_Z r p q z.2⟩), by
      rw [← hxeq]; exact x.2⟩ := Subtype.ext hxeq
  rw [hsub, D.nextE_of_mk]
  exact ⟨_, rfl⟩

lemma nextE_surj (r : ℕ) : Function.Surjective (D.nextE r) := by
  intro y
  induction y using DirectSum.induction_on with
  | H_zero => exact ⟨⟨0, map_zero _⟩, D.nextE_zero r⟩
  | H_plus y₁ y₂ h₁ h₂ =>
    rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩
    exact ⟨⟨x₁.1 + x₂.1, by rw [map_add, x₁.2, x₂.2, add_zero]⟩, D.nextE_add r x₁ x₂⟩
  | H_basic pq v =>
    induction v using Submodule.Quotient.induction_on with
    | _ z =>
      have hdz : D.dE r (D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2
          ⟨z.1, D.Z_succ_le_Z r pq.1 pq.2 z.2⟩)) = 0 := by
        rw [D.dE_of_mk]
        split_ifs with h
        · refine (congrArg (D.ofEpq r _ _) ?_).trans (map_zero _)
          rw [D.mkEpq_eq_zero]
          refine Submodule.mem_sup_left ⟨D.d_mem_Z h (D.Z_succ_le_Z r pq.1 pq.2 z.2), ?_⟩
          exact D.F_antitone (by omega) z.2.2
        · rfl
      exact ⟨⟨D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2 ⟨z.1, D.Z_succ_le_Z r pq.1 pq.2 z.2⟩), hdz⟩,
        D.nextE_of_mk r pq.1 pq.2 z hdz⟩

lemma nextE_ker (r : ℕ) (x : { x : D.E r // D.dE r x = 0 }) :
    D.nextE r x = 0 ↔ ∃ y : D.E r, D.dE r y = x.1 := by
  constructor
  · intro h0
    have hcoord : ∀ pq : ℕ × ℕ, ∃ y : D.E r, D.dE r y = D.ofEpq r pq.1 pq.2 (x.1 pq) := by
      intro pq
      have hpq : D.nextEpq r pq.1 pq.2 (x.1 pq) (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2) = 0 := by
        have h1 : (D.nextE r x) pq = 0 := by rw [h0]; rfl
        rwa [D.nextE_apply] at h1
      obtain ⟨z, hz⟩ := D.exists_lift_Z_succ (D.dEpq_eq_zero_of_dE_eq_zero x.2 pq.1 pq.2)
      rw [D.nextEpq_eq _ z hz] at hpq
      have hzB : z.1 ∈ D.B (r + 1) pq.1 pq.2 := (D.mkEpq_eq_zero (r + 1) pq.1 pq.2 z).mp hpq
      rcases Submodule.mem_sup.mp hzB with ⟨u, hu, v, hv, hsum⟩
      rcases hv.2 with ⟨w, hwF, rfl⟩
      have hv_eq : D.mkEpq r pq.1 pq.2 ⟨D.d w, D.Z_succ_le_Z r pq.1 pq.2 hv.1⟩ = x.1 pq := by
        rw [← hz]; apply (D.mkEpq_eq r pq.1 pq.2 _ _).mpr
        show D.d w - z.1 ∈ D.B r pq.1 pq.2
        have hdiff : D.d w - z.1 = u := by
          rw [D.sub_eq_add_zmod2, ← hsum, add_comm u, ← add_assoc, D.add_self_eq_zero, zero_add]
        rw [hdiff]
        exact Submodule.mem_sup_left ⟨D.Z_succ_le_Z r pq.1 pq.2 hu.1, hu.2⟩
      by_cases hpr : pq.1 < r
      · have hwF' : w ∈ D.F (pq.1 + 1 - r) := by
          have h1 : pq.1 + 1 - (r + 1) = pq.1 + 1 - r := by omega
          rwa [h1] at hwF
        have hdwB : D.d w ∈ D.B r pq.1 pq.2 :=
          Submodule.mem_sup_right ⟨D.Z_succ_le_Z r pq.1 pq.2 hv.1, ⟨w, hwF', rfl⟩⟩
        have hx0 : x.1 pq = 0 := by
          rw [← hv_eq]; exact (D.mkEpq_eq_zero r pq.1 pq.2 _).mpr hdwB
        exact ⟨0, by rw [hx0, map_zero, map_zero]⟩
      · cases hdeg : pq.1 + pq.2 with
        | zero =>
          have hdw0 : D.d w = 0 := by
            have ht := hv.1.1.2
            rw [hdeg] at ht
            rw [← D.totProj_of_mem ht, D.comp_d_zero_of_zero]
          have hdwB : D.d w ∈ D.B r pq.1 pq.2 := by rw [hdw0]; exact Submodule.zero_mem _
          have hx0 : x.1 pq = 0 := by
            rw [← hv_eq]; exact (D.mkEpq_eq_zero r pq.1 pq.2 _).mpr hdwB
          exact ⟨0, by rw [hx0, map_zero, map_zero]⟩
        | succ m' =>
          by_cases hqr : pq.2 + r = 0
          · have hr0 : r = 0 := by omega
            have hq0 : pq.2 = 0 := by omega
            have hw'0 : D.totProj m' w = 0 := by
              have hmem : D.totProj m' w ∈ D.F pq.1 ⊓ D.totPiece m' :=
                ⟨D.totProj_mem_F (D.F_antitone (by omega) hwF), D.totProj_mem m' w⟩
              rw [D.F_inf_totPiece_eq_bot (by omega)] at hmem
              exact hmem
            have hdw0 : D.d w = 0 := by
              rw [← D.totProj_of_mem hv.1.1.2, hdeg, ← D.d_totProj m' w, hw'0, map_zero]
            have hdwB : D.d w ∈ D.B r pq.1 pq.2 := by rw [hdw0]; exact Submodule.zero_mem _
            have hx0 : x.1 pq = 0 := by
              rw [← hv_eq]; exact (D.mkEpq_eq_zero r pq.1 pq.2 _).mpr hdwB
            exact ⟨0, by rw [hx0, map_zero, map_zero]⟩
          · let w' := D.totProj m' w
            have hdw' : D.d w' = D.d w := by
              rw [D.d_totProj, ← hdeg, D.totProj_of_mem hv.1.1.2]
            have hw'Z : w' ∈ D.Z r (pq.1 - r) (pq.2 + r - 1) := by
              refine ⟨⟨D.totProj_mem_F (D.F_antitone (by omega) hwF), ?_⟩, ?_⟩
              · have heq : (pq.1 - r) + (pq.2 + r - 1) = m' := by omega
                rw [heq]; exact D.totProj_mem m' w
              · show D.d w' ∈ D.F (pq.1 - r + r)
                rw [hdw', show pq.1 - r + r = pq.1 by omega]
                exact hv.1.1.1
            refine ⟨D.ofEpq r (pq.1 - r) (pq.2 + r - 1)
              (D.mkEpq r (pq.1 - r) (pq.2 + r - 1) ⟨w', hw'Z⟩), ?_⟩
            rw [D.dE_of_mk, dif_pos (by omega), ← hv_eq]
            exact D.ofEpq_mkEpq_cast (by omega) (by omega) _ _ hdw'
    choose f hf using hcoord
    refine ⟨∑ pq ∈ x.1.support, f pq, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← D.sum_ofEpq_eq r x.1]
    exact Finset.sum_congr rfl fun pq _ => hf pq
  · rintro ⟨y, hy⟩
    ext pq
    rw [D.nextE_apply, DFinsupp.zero_apply]
    by_cases hout : pq.1 < r ∨ pq.2 + r = 0
    · have hx0 : x.1 pq = 0 := by rw [← hy]; exact D.dE_apply_eq_zero_of_out_of_range r y pq hout
      exact D.nextEpq_zero _ hx0
    · push_neg at hout
      have hq : r ≤ (pq.2 + r - 1) + 1 := by omega
      have hraw := D.dE_apply_coord r (pq.1 - r) (pq.2 + r - 1) y hq
      rw [hy] at hraw
      generalize hvy : y (pq.1 - r, pq.2 + r - 1) = v at hraw
      induction v using Submodule.Quotient.induction_on with
      | _ w =>
        have hp1 : pq.1 - r + r = pq.1 := by omega
        have hq1 : pq.2 + r - 1 + 1 - r = pq.2 := by omega
        have hdwZ : D.d w.1 ∈ D.Z (r + 1) pq.1 pq.2 := by
          have h1 := D.d_mem_Z hq w.2
          rw [hp1, hq1] at h1
          refine ⟨h1.1, ?_⟩
          show D.d (D.d w.1) ∈ D.F (pq.1 + (r + 1))
          rw [D.d_sq]; exact Submodule.zero_mem _
        have hmk : D.mkEpq r pq.1 pq.2 ⟨D.d w.1, D.Z_succ_le_Z r pq.1 pq.2 hdwZ⟩ = x.1 pq := by
          have hof : D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2 ⟨D.d w.1, D.Z_succ_le_Z r pq.1 pq.2 hdwZ⟩) =
              D.ofEpq r pq.1 pq.2 (x.1 pq) := by
            calc D.ofEpq r pq.1 pq.2 (D.mkEpq r pq.1 pq.2 ⟨D.d w.1, D.Z_succ_le_Z r pq.1 pq.2 hdwZ⟩)
                = D.ofEpq r (pq.1 - r + r) (pq.2 + r - 1 + 1 - r)
                    (D.mkEpq r (pq.1 - r + r) (pq.2 + r - 1 + 1 - r) ⟨D.d w.1, D.d_mem_Z hq w.2⟩) :=
                  D.ofEpq_mkEpq_cast hp1.symm hq1.symm _ _ rfl
              _ = D.ofEpq r (pq.1 - r + r) (pq.2 + r - 1 + 1 - r)
                    (x.1 (pq.1 - r + r, pq.2 + r - 1 + 1 - r)) :=
                  congrArg (D.ofEpq r (pq.1 - r + r) (pq.2 + r - 1 + 1 - r)) hraw.symm
              _ = D.ofEpq r pq.1 pq.2 (x.1 pq) := by
                  rcases pq with ⟨p, q⟩; dsimp only at hp1 hq1 ⊢; rw [hp1, hq1]
          have hpt := congrArg (fun f : D.E r => f pq) hof
          dsimp only at hpt
          rwa [D.ofEpq_apply_same, D.ofEpq_apply_same] at hpt
        rw [D.nextEpq_eq _ ⟨D.d w.1, hdwZ⟩ hmk]
        exact (D.mkEpq_eq_zero (r + 1) pq.1 pq.2 _).mpr
          (Submodule.mem_sup_right ⟨hdwZ, ⟨w.1, D.F_antitone (by omega) w.2.1.1, rfl⟩⟩)

/-- Commutativity propagates from `E 2` to all `E r` for `r ≥ 2`. -/
lemma mulE_comm_of_e2_comm (h2 : ∀ x y : D.E 2, D.mulE 2 x y = D.mulE 2 y x) :
    ∀ k : ℕ, ∀ x y : D.E (k + 2), D.mulE (k + 2) x y = D.mulE (k + 2) y x := by
  intro k
  induction k with
  | zero => exact h2
  | succ k ih =>
    intro x y
    obtain ⟨a, rfl⟩ := D.nextE_surj (k + 2) x
    obtain ⟨b, rfl⟩ := D.nextE_surj (k + 2) y
    rw [← D.nextE_mul, ← D.nextE_mul]
    congr 1; exact Subtype.ext (ih a.1 b.1)

/-- Abutment vanishing from positive-degree total acyclicity. -/
theorem abutment_vanish_of_tot_acyclic
    (hTot : ∀ m : ℕ, 1 ≤ m → ∀ x : D.T, x ∈ D.totPiece m → D.d x = 0 → ∃ y : D.T, D.d y = x)
    (p q : ℕ) (hpq : (p, q) ≠ (0, 0))
    (x : D.E (max p q + 2)) (hx : x ∈ D.E_piece (max p q + 2) p q) : x = 0 := by
  rcases hx with ⟨v, rfl⟩
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    refine (congrArg (D.ofEpq _ p q) ?_).trans (map_zero _)
    refine (D.mkEpq_eq_zero (max p q + 2) p q z).mpr ?_
    have hdz : D.d z.1 = 0 := D.d_eq_zero_of_lt (by omega) z.2
    have hm : 1 ≤ p + q := by
      by_contra h; apply hpq; ext <;> dsimp <;> omega
    obtain ⟨y, hy⟩ := hTot (p + q) hm z.1 z.2.1.2 hdz
    refine Submodule.mem_sup_right ⟨z.2, ⟨y, ?_, hy⟩⟩
    have h0 : p + 1 - (max p q + 2) = 0 := by omega
    rw [h0, D.F_zero]; trivial

end BigradedDGA

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS
