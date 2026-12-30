import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.EilenbergZilber

/-!
# Canonical Normal Form on `GeomReal S`

Constructs the canonical normal form `geomRealNF : GeomReal S → Σ k, NonDeg S k × StdSimplexInt k`
and proves that it is invariant under `GeomRealRel S` and injective on `GeomReal S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-- Interior of the standard `k`-simplex (all barycentric coordinates strictly positive). -/
def StdSimplexInt (k : ℕ) : Type :=
  { s : StdSimplex k // ∀ i : Fin (k + 1), 0 < s.1 i }

/-- Target type of the canonical normal form on `|S|`. -/
def NFType (S : SimpSet) : Type :=
  Σ k : ℕ, NonDeg S k × StdSimplexInt k

/-- Coordinate formula for `SimplexCategory.toTop.map α t`. -/
lemma toTop_map_apply {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map α t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => α.toOrderHom i = j), t.1 i := by
  classical
  change (SimplexCategory.toTopMap α t).1 j = _
  simp [SimplexCategory.toTopMap]
  congr 1
  ext i
  simp
  rfl

/-- Coordinate formula for `SimplexCategory.toTop.map ι t` when `ι` is injective. -/
lemma toTop_map_mono_apply {r n : ℕ} (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n)
    (hι : Function.Injective ι.toOrderHom) (u : StdSimplex r) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map ι u).1 j =
      if h : ∃ i : Fin (r + 1), ι.toOrderHom i = j then u.1 h.choose else 0 := by
  rw [toTop_map_apply]
  split_ifs with h
  · have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = {h.choose} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => hι (hi.trans h.choose_spec.symm), fun hi => hi ▸ h.choose_spec⟩
    rw [hfilt, Finset.sum_singleton]
  · have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => ι.toOrderHom i = j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      exact fun hi => h ⟨i, hi⟩
    rw [hfilt, Finset.sum_empty]

/-- Surjective morphisms preserve strict positivity of barycentric coordinates. -/
noncomputable def toTopInt {r k : ℕ} (ρ : SimplexCategory.mk r ⟶ SimplexCategory.mk k)
    (hρ : Function.Surjective ρ.toOrderHom) (u : StdSimplexInt r) : StdSimplexInt k :=
  ⟨SimplexCategory.toTop.map ρ u.1, fun j => by
    rw [toTop_map_apply]
    rcases hρ j with ⟨i, hi⟩
    have hmem : i ∈ Finset.univ.filter (fun a : Fin (r + 1) => ρ.toOrderHom a = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    calc (0 : NNReal) < u.1.1 i := u.2 i
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (r + 1) => ρ.toOrderHom a = j), u.1.1 a :=
          Finset.single_le_sum (fun _ _ => zero_le _) hmem⟩

/-- Support decomposition of any `t : StdSimplex n`. -/
lemma stdSimplex_supp_decomp {n : ℕ} (t : StdSimplex n) :
    ∃ (r : ℕ) (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n) (u : StdSimplexInt r),
      StrictMono ι.toOrderHom ∧ SimplexCategory.toTop.map ι u.1 = t := by
  let I : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) => t.1 j ≠ 0)
  have hIne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ j : Fin (n + 1), t.1 j = 0 := by
      intro j
      by_contra hne
      have hj : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [h] at hj
      exact Finset.not_mem_empty _ hj
    have hsum : ∑ j : Fin (n + 1), t.1 j = 1 := t.2
    simp [hzero] at hsum
  have hcard_pos : 0 < I.card := hIne.card_pos
  let r : ℕ := I.card - 1
  have hr : I.card = r + 1 := by omega
  let e : Fin (r + 1) ≃o I := I.orderIsoOfFin hr
  let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n :=
    SimplexCategory.Hom.mk ⟨fun i => (e i).1, fun _ _ h => e.monotone h⟩
  have hι_strict : StrictMono ι.toOrderHom := fun _ _ h => e.strictMono h
  have hsum_u : ∑ i : Fin (r + 1), t.1 (ι.toOrderHom i) = 1 := by
    have h1 : ∑ i : Fin (r + 1), t.1 (e i).1 = ∑ j ∈ I, t.1 j := by
      rw [← Finset.sum_attach I (fun j : Fin (n + 1) => t.1 j)]
      exact Fintype.sum_equiv e (fun i => t.1 (e i).1) (fun j : I => t.1 j.1) (fun _ => rfl)
    have h2 : ∑ j ∈ I, t.1 j = ∑ j : Fin (n + 1), t.1 j := by
      apply Finset.sum_subset (Finset.subset_univ I)
      intro j _ hj
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    exact h1.trans (h2.trans t.2)
  let u : StdSimplexInt r :=
    ⟨⟨fun i => t.1 (ι.toOrderHom i), hsum_u⟩, fun i => by
      have hne : t.1 (e i).1 ≠ 0 := (Finset.mem_filter.mp (e i).2).2
      exact pos_iff_ne_zero.mpr hne⟩
  refine ⟨r, ι, u, hι_strict, ?_⟩
  apply Subtype.ext; funext j
  rw [toTop_map_mono_apply ι hι_strict.injective u.1 j]
  split_ifs with h
  · exact congrArg t.1 h.choose_spec
  · by_contra hne
    have hj : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
    exact h ⟨e.symm ⟨j, hj⟩, by change (e (e.symm ⟨j, hj⟩)).1 = j; rw [e.apply_symm_apply]⟩

/-- Uniqueness of support decomposition. -/
lemma stdSimplex_supp_unique {n r₁ r₂ : ℕ}
    {ι₁ : SimplexCategory.mk r₁ ⟶ SimplexCategory.mk n}
    {ι₂ : SimplexCategory.mk r₂ ⟶ SimplexCategory.mk n}
    {u₁ : StdSimplexInt r₁} {u₂ : StdSimplexInt r₂}
    (hι₁ : StrictMono ι₁.toOrderHom) (hι₂ : StrictMono ι₂.toOrderHom)
    (heq : SimplexCategory.toTop.map ι₁ u₁.1 = SimplexCategory.toTop.map ι₂ u₂.1) :
    ∃ hr : r₁ = r₂,
      (hr ▸ ι₁ : SimplexCategory.mk r₂ ⟶ SimplexCategory.mk n) = ι₂ ∧
      (hr ▸ u₁ : StdSimplexInt r₂) = u₂ := by
  have himg : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hpos : 0 < (SimplexCategory.toTop.map ι₁ u₁.1).1 (ι₁.toOrderHom i) := by
        rw [toTop_map_mono_apply ι₁ hι₁.injective u₁.1]
        split_ifs with h
        · exact u₁.2 _
        · exact absurd ⟨i, rfl⟩ h
      rw [heq, toTop_map_mono_apply ι₂ hι₂.injective u₂.1] at hpos
      split_ifs at hpos with h
      · exact h
      · exact absurd hpos (lt_irrefl _)
    · rintro ⟨i, rfl⟩
      have hpos : 0 < (SimplexCategory.toTop.map ι₂ u₂.1).1 (ι₂.toOrderHom i) := by
        rw [toTop_map_mono_apply ι₂ hι₂.injective u₂.1]
        split_ifs with h
        · exact u₂.2 _
        · exact absurd ⟨i, rfl⟩ h
      rw [← heq, toTop_map_mono_apply ι₁ hι₁.injective u₁.1] at hpos
      split_ifs at hpos with h
      · exact h
      · exact absurd hpos (lt_irrefl _)
  have hcard : r₁ + 1 = r₂ + 1 := by
    have h1 : (Finset.univ.image ι₁.toOrderHom).card = r₁ + 1 := by
      rw [Finset.card_image_of_injective _ hι₁.injective]; simp
    have h2 : (Finset.univ.image ι₂.toOrderHom).card = r₂ + 1 := by
      rw [Finset.card_image_of_injective _ hι₂.injective]; simp
    rw [← h1, ← h2, himg]
  have hr : r₁ = r₂ := by omega
  subst hr
  have hιeq : ι₁ = ι₂ := by
    have hbij : ∀ i : Fin (r₁ + 1), ∃ j : Fin (r₁ + 1), ι₂.toOrderHom j = ι₁.toOrderHom i := by
      intro i
      have hi : ι₁.toOrderHom i ∈ Finset.univ.image ι₂.toOrderHom := by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    classical
    let g : Fin (r₁ + 1) → Fin (r₁ + 1) := fun i => (hbij i).choose
    have hg_spec : ∀ i, ι₂.toOrderHom (g i) = ι₁.toOrderHom i := fun i => (hbij i).choose_spec
    have hg_strict : StrictMono g := by
      intro a b hab
      by_contra hle
      have hba : g b ≤ g a := le_of_not_lt hle
      have h1 : ι₁.toOrderHom b ≤ ι₁.toOrderHom a := by
        rw [← hg_spec b, ← hg_spec a]
        exact ι₂.toOrderHom.monotone hba
      exact not_lt_of_ge h1 (hι₁ hab)
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    have hgi : g i = i := strictMono_fin_eq_id hg_strict i
    rw [← hg_spec i, hgi]
  subst hιeq
  refine ⟨rfl, rfl, Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
  have hval := congrArg (fun s : StdSimplex n => s.1 (ι₁.toOrderHom i)) heq
  dsimp only at hval
  rw [toTop_map_mono_apply ι₁ hι₁.injective u₁.1, toTop_map_mono_apply ι₁ hι₁.injective u₂.1] at hval
  split_ifs at hval with h
  · have hch : h.choose = i := hι₁.injective h.choose_spec
    simpa [hch] using hval
  · exact absurd ⟨i, rfl⟩ h

/-- Raw normal form on the disjoint union `∐ Δ^n`. -/
noncomputable def nfRaw (S : SimpSet) :
    (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) → NFType S := fun ⟨⟨_, x⟩, t⟩ =>
  let r₀ := (stdSimplex_supp_decomp t).choose
  let ι₀ := (stdSimplex_supp_decomp t).choose_spec.choose
  let u₀ := (stdSimplex_supp_decomp t).choose_spec.choose_spec.choose
  let k₀ := (ez_exists S r₀ (S.map ι₀ x)).choose
  let ρ₀ := (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose
  let y₀ := (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose_spec.choose
  let hρ₀ := (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose_spec.choose_spec.1
  ⟨k₀, y₀, toTopInt ρ₀ hρ₀ u₀⟩

/-- `nfRaw` is determined by any valid support + EZ decomposition. -/
lemma nfRaw_eq_of_decomp {S : SimpSet} {n r k : ℕ} (x : S.obj n) (t : StdSimplex n)
    (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n) (u : StdSimplexInt r)
    (hι : StrictMono ι.toOrderHom) (ht : SimplexCategory.toTop.map ι u.1 = t)
    (ρ : SimplexCategory.mk r ⟶ SimplexCategory.mk k) (y : NonDeg S k)
    (hρ : Function.Surjective ρ.toOrderHom) (hy : S.map ρ y.1 = S.map ι x) :
    nfRaw S ⟨⟨n, x⟩, t⟩ = ⟨k, y, toTopInt ρ hρ u⟩ := by
  dsimp only [nfRaw]
  set r₀ := (stdSimplex_supp_decomp t).choose
  set ι₀ := (stdSimplex_supp_decomp t).choose_spec.choose
  set u₀ := (stdSimplex_supp_decomp t).choose_spec.choose_spec.choose
  have hι₀ : StrictMono ι₀.toOrderHom :=
    (stdSimplex_supp_decomp t).choose_spec.choose_spec.choose_spec.1
  have ht₀ : SimplexCategory.toTop.map ι₀ u₀.1 = t :=
    (stdSimplex_supp_decomp t).choose_spec.choose_spec.choose_spec.2
  have hsupp_eq := stdSimplex_supp_unique hι₀ hι (ht₀.trans ht.symm)
  rcases hsupp_eq with ⟨hr, hιeq, hueq⟩
  set k₀ := (ez_exists S r₀ (S.map ι₀ x)).choose
  set ρ₀ := (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose
  set y₀ := (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose_spec.choose
  have hρ₀ : Function.Surjective ρ₀.toOrderHom :=
    (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose_spec.choose_spec.1
  have hy₀ : S.map ρ₀ y₀.1 = S.map ι₀ x :=
    (ez_exists S r₀ (S.map ι₀ x)).choose_spec.choose_spec.choose_spec.2
  cases hr
  dsimp only at hιeq hueq
  cases hιeq
  cases hueq
  rcases ez_unique hρ₀ hρ (hy₀.trans hy.symm) with ⟨hk, hyeq, hρeq⟩
  cases hk
  dsimp only at hyeq hρeq
  cases hyeq
  cases hρeq
  rfl

/-- `nfRaw` respects the gluing relation `GeomRealRel S`. -/
lemma nfRaw_invariant (S : SimpSet) {a b : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1}
    (hab : GeomRealRel S a b) : nfRaw S a = nfRaw S b := by
  cases hab with
  | glue α x t =>
    rcases stdSimplex_supp_decomp t with ⟨r, ι, u, hι, ht⟩
    rcases simplex_epi_mono (ι ≫ α) with ⟨r', π, ι', _, _, hπ, hι', hfac⟩
    rcases ez_exists S r' (S.map ι' x) with ⟨k, ρ', y, hρ', hy⟩
    have hlhs : nfRaw S ⟨⟨_, S.map α x⟩, t⟩ =
        ⟨k, y, toTopInt (π ≫ ρ') (hρ'.comp hπ) u⟩ := by
      apply nfRaw_eq_of_decomp (S.map α x) t ι u hι ht (π ≫ ρ') y (hρ'.comp hπ)
      rw [S.map_comp, hy, ← S.map_comp, hfac, S.map_comp]
    have hrhs : nfRaw S ⟨⟨_, x⟩, SimplexCategory.toTop.map α t⟩ =
        ⟨k, y, toTopInt ρ' hρ' (toTopInt π hπ u)⟩ := by
      apply nfRaw_eq_of_decomp x (SimplexCategory.toTop.map α t) ι' (toTopInt π hπ u) hι'
      · change SimplexCategory.toTop.map ι' (SimplexCategory.toTop.map π u.1) =
          SimplexCategory.toTop.map α t
        rw [← ht]
        change (SimplexCategory.toTop.map π ≫ SimplexCategory.toTop.map ι') u.1 =
          (SimplexCategory.toTop.map ι ≫ SimplexCategory.toTop.map α) u.1
        rw [← Functor.map_comp, ← Functor.map_comp, hfac]
      · exact hy
    rw [hlhs, hrhs]
    congr 1; congr 1
    apply Subtype.ext
    change SimplexCategory.toTop.map (π ≫ ρ') u.1 =
      SimplexCategory.toTop.map ρ' (SimplexCategory.toTop.map π u.1)
    rw [Functor.map_comp]; rfl

/-- Canonical normal form on `|S|`. -/
noncomputable def geomRealNF (S : SimpSet) : GeomReal S → NFType S :=
  Quot.lift (nfRaw S) (fun _ _ h => nfRaw_invariant S h)

/-- Every point of `|S|` is represented by its canonical normal form. -/
lemma geomReal_eq_mk_nf (S : SimpSet) (p : GeomReal S) :
    p = Quot.mk (GeomRealRel S) ⟨⟨(geomRealNF S p).1, (geomRealNF S p).2.1.1⟩, (geomRealNF S p).2.2.1⟩ := by
  induction p using Quot.ind with
  | _ q =>
  rcases q with ⟨⟨n, x⟩, t⟩
  rcases stdSimplex_supp_decomp t with ⟨r, ι, u, hι, ht⟩
  rcases ez_exists S r (S.map ι x) with ⟨k, ρ, y, hρ, hy⟩
  have hnf : geomRealNF S (Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩) = ⟨k, y, toTopInt ρ hρ u⟩ :=
    nfRaw_eq_of_decomp x t ι u hι ht ρ y hρ hy
  rw [hnf]
  calc Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩
      = Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, SimplexCategory.toTop.map ι u.1⟩ := by rw [ht]
    _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ι x⟩, u.1⟩ :=
        (Quot.sound (GeomRealRel.glue ι x u.1)).symm
    _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ρ y.1⟩, u.1⟩ := by rw [hy]
    _ = Quot.mk (GeomRealRel S) ⟨⟨k, y.1⟩, SimplexCategory.toTop.map ρ u.1⟩ :=
        Quot.sound (GeomRealRel.glue ρ y.1 u.1)

/-- The canonical normal form on `|S|` is injective. -/
lemma geomRealNF_injective (S : SimpSet) : Function.Injective (geomRealNF S) := by
  intro p q hpq
  rw [geomReal_eq_mk_nf S p, geomReal_eq_mk_nf S q, hpq]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact
