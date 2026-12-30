import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue

/-!
# Skeletal Homotopy State for `GeomRealCellHEP`

Defines `SkelHtpyState` (compatible simplex-wise homotopies up to dimension `n`),
its one-step extension `extendSkelHtpyState` via Eilenberg–Zilber decomposition of
degenerate simplices, and the constant state `constSkelHtpyState`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

/-- Whitehead's lemma: `unitInterval × Quot r` carries the quotient topology from `unitInterval × E`. -/
lemma continuous_of_id_prod_quot {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {r : E → E → Prop} (f : unitInterval × Quot r → Y)
    (hf : Continuous (fun p : unitInterval × E => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, x⟩ hsx
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : unitInterval => f (t, Quot.mk r e)) :=
    hf.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hsx
  let W : Set (Quot r) := {x' | ∀ t ∈ K, f (t, x') ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : K ×ˢ ({e'} : Set E) ⊆
        (fun p : unitInterval × E => f (p.1, Quot.mk r p.2)) ⁻¹' U := by
      rintro ⟨t, e''⟩ ⟨ht, he''⟩
      dsimp only at ht he''
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨V, O, _, hO_open, hK_V, he'_O, hVO_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hVO_sub (Set.mk_mem_prod (hK_V ht) he'')
  refine ⟨interior K ×ˢ W, ?_, isOpen_interior.prod hW_open, ?_⟩
  · rintro ⟨t, x'⟩ ⟨ht, hx'⟩
    exact hx' t (interior_subset ht)
  · exact ⟨hK_int, fun t ht => hK_sub ht⟩

/-- Every non-surjective morphism `[a] ⟶ [n + 1]` in `SimplexCategory` factors through some face `δ i`. -/
lemma factor_through_delta {a n : ℕ}
    (α : SimplexCategory.mk a ⟶ SimplexCategory.mk (n + 1))
    (hnsurj : ¬ Function.Surjective α.toOrderHom) :
    ∃ (i : Fin (n + 2)) (β : SimplexCategory.mk a ⟶ SimplexCategory.mk n),
      β ≫ SimplexCategory.δ i = α := by
  classical
  let g : Fin (a + 1) → Fin (n + 2) := α.toOrderHom
  have hex : ∃ i : Fin (n + 2), ∀ k : Fin (a + 1), g k ≠ i := by
    by_contra h
    push_neg at h
    exact hnsurj h
  obtain ⟨i, hi⟩ := hex
  have hlift : ∀ k : Fin (a + 1), ∃ b : Fin (n + 1), i.succAbove b = g k :=
    fun k => Fin.exists_succAbove_eq (hi k)
  let f : Fin (a + 1) → Fin (n + 1) := fun k => (hlift k).choose
  have hf_spec : ∀ k : Fin (a + 1), i.succAbove (f k) = g k :=
    fun k => (hlift k).choose_spec
  have hf_mono : Monotone f := by
    intro k₁ k₂ hk
    have hle : i.succAbove (f k₁) ≤ i.succAbove (f k₂) := by
      rw [hf_spec, hf_spec]
      exact α.toOrderHom.monotone hk
    exact (Fin.strictMono_succAbove i).le_iff_le.mp hle
  refine ⟨i, SimplexCategory.mkHom ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext
  ext k
  exact congrArg Fin.val (hf_spec k)

lemma faceMap_eq_toTop_delta {n : ℕ} (i : Fin (n + 2)) :
    faceMap i = SimplexCategory.toTop.map (SimplexCategory.δ i) := rfl

/-- If `x : S.obj (n + 1)` is degenerate, its Eilenberg–Zilber dimension is `≤ n`. -/
lemma ez_deg_dim_le (S : SimpSet) {n : ℕ} (x : S.obj (n + 1)) (hx : ¬ CellTop.NonDeg S (n + 1) x) :
    (CellTop.ez_exists S x).choose ≤ n := by
  have haux : ∀ (m : ℕ) (σ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (w : S.obj m),
      Function.Surjective σ.toOrderHom → CellTop.NonDeg S m w → S.map σ w = x → m ≤ n := by
    intro m σ w hsurj hnd hw
    have hle : m ≤ n + 1 := by
      have hc := Fintype.card_le_of_surjective σ.toOrderHom hsurj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
      omega
    by_contra hgt
    have hmeq : m = n + 1 := by omega
    subst hmeq
    have hσid : σ = 𝟙 _ := CellTop.eq_id_of_surjective σ hsurj
    rw [hσid, S.map_id] at hw
    exact hx (hw ▸ hnd)
  exact haux _ _ _
    (CellTop.ez_exists S x).choose_spec.choose_spec.choose_spec.1
    (CellTop.ez_exists S x).choose_spec.choose_spec.choose_spec.2.1
    (CellTop.ez_exists S x).choose_spec.choose_spec.choose_spec.2.2

/-- A compatible family of homotopies on all simplices of `S` of dimension `≤ n`,
starting at `h` at time `0`. -/
structure SkelHtpyState (S : SimpSet) {B : Type} [TopologicalSpace B]
    (h : C(GeomReal S, B)) (n : ℕ) where
  H : ∀ (d : ℕ), d ≤ n → S.obj d → C(unitInterval × StdSimplex d, B)
  H0 : ∀ (d : ℕ) (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d),
    H d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)
  compat : ∀ (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (α : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (x : S.obj b)
    (r : unitInterval) (t : StdSimplex a),
    H a ha (S.map α x) (r, t) = H b hb x (r, SimplexCategory.toTop.map α t)

/-- Constant homotopy state at `b₀` on all simplices of dimension `≤ k` when `h` is constant `b₀`
on simplices of dimension `≤ k`. -/
def constSkelHtpyState {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {b₀ : B} (k : ℕ)
    (hh : ∀ (d : ℕ), d ≤ k → ∀ (x : S.obj d) (t : StdSimplex d),
      h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = b₀) : SkelHtpyState S h k where
  H _ _ _ := ContinuousMap.const _ b₀
  H0 d hd x t := (hh d hd x t).symm
  compat _ _ _ _ _ _ _ _ := rfl

/-- Generic inductive step: extend `st : SkelHtpyState S h n` to `n + 1` given homotopies on
all non-degenerate `(n + 1)`-simplices agreeing with `h` at `0` and with `st.H n` on all faces. -/
noncomputable def extendSkelHtpyState {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), CellTop.NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) :
    SkelHtpyState S h (n + 1) := by
  classical
  let Htop : S.obj (n + 1) → C(unitInterval × StdSimplex (n + 1), B) := fun x =>
    if hx : CellTop.NonDeg S (n + 1) x then Hnd x hx
    else
      (st.H (CellTop.ez_exists S x).choose (ez_deg_dim_le S x hx)
        (CellTop.ez_exists S x).choose_spec.choose_spec.choose).comp
        (ContinuousMap.prodMk ContinuousMap.fst
          ((SimplexCategory.toTop.map (CellTop.ez_exists S x).choose_spec.choose).comp ContinuousMap.snd))
  have Htop_deg_aux : ∀ {k : ℕ} (hk : k ≤ n)
      (τ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k) (z : S.obj k)
      (m : ℕ) (hm : m ≤ n) (σ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (w : S.obj m),
      Function.Surjective σ.toOrderHom → CellTop.NonDeg S m w → S.map σ w = S.map τ z →
      ∀ (r : unitInterval) (t : StdSimplex (n + 1)),
        st.H m hm w (r, SimplexCategory.toTop.map σ t) =
          st.H k hk z (r, SimplexCategory.toTop.map τ t) := by
    intro k hk τ z m hm σ w hsurj hnd hw r t
    obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := CellTop.epi_mono_factor τ
    have hr'_le : r' ≤ k := by
      have hc := Fintype.card_le_of_injective ι.toOrderHom hι_inj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
      omega
    obtain ⟨d, σ', w', hσ'_surj, hnd', hw'⟩ := CellTop.ez_exists S (S.map ι z)
    have hw_eq : S.map σ w = S.map (e ≫ σ') w' := by
      rw [hw, S.map_comp, hw', ← S.map_comp, heι]
    rcases CellTop.ez_unique S σ (e ≫ σ') w w' hsurj (hσ'_surj.comp he_surj) hnd hnd' hw_eq with
      ⟨hmd, hσ_eq, hw_eq'⟩
    subst hmd
    dsimp only at hσ_eq hw_eq'
    subst hσ_eq
    subst hw_eq'
    have hcomp1 : SimplexCategory.toTop.map (e ≫ σ') t =
        SimplexCategory.toTop.map σ' (SimplexCategory.toTop.map e t) := by
      rw [SimplexCategory.toTop.map_comp]; rfl
    have hcomp2 : SimplexCategory.toTop.map τ t =
        SimplexCategory.toTop.map ι (SimplexCategory.toTop.map e t) := by
      rw [← heι, SimplexCategory.toTop.map_comp]; rfl
    rw [hcomp1, ← st.compat r' m (le_trans hr'_le hk) hm σ' w r
      (SimplexCategory.toTop.map e t), hw',
      st.compat r' k (le_trans hr'_le hk) hk ι z r (SimplexCategory.toTop.map e t), ← hcomp2]
  have Htop_deg : ∀ {k : ℕ} (hk : k ≤ n)
      (τ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k)
      (z : S.obj k) (r : unitInterval) (t : StdSimplex (n + 1)),
      Htop (S.map τ z) (r, t) = st.H k hk z (r, SimplexCategory.toTop.map τ t) := by
    intro k hk τ z r t
    have hnotnd : ¬ CellTop.NonDeg S (n + 1) (S.map τ z) :=
      fun hnd => hnd ⟨k, τ, z, Nat.lt_succ_of_le hk, rfl⟩
    dsimp only [Htop]
    rw [dif_neg hnotnd]
    exact Htop_deg_aux hk τ z _ (ez_deg_dim_le S (S.map τ z) hnotnd) _ _
      (CellTop.ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.1
      (CellTop.ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.2.1
      (CellTop.ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.2.2 r t
  let Hnew : ∀ (d : ℕ), d ≤ n + 1 → S.obj d → C(unitInterval × StdSimplex d, B) :=
    fun d hd x =>
      if hle : d ≤ n then st.H d hle x
      else
        have hdeq : d = n + 1 := by omega
        hdeq ▸ Htop (hdeq ▸ x)
  have Hnew_top : ∀ (x : S.obj (n + 1)), Hnew (n + 1) le_rfl x = Htop x := by
    intro x; dsimp only [Hnew]; rw [dif_neg (by omega)]
  refine { H := Hnew, H0 := ?_, compat := ?_ }
  · intro d hd x t
    by_cases hle : d ≤ n
    · dsimp only [Hnew]; rw [dif_pos hle]; exact st.H0 d hle x t
    · have hdeq : d = n + 1 := by omega
      subst hdeq
      rw [Hnew_top]
      by_cases hx : CellTop.NonDeg S (n + 1) x
      · dsimp only [Htop]; rw [dif_pos hx]; exact Hnd_zero x hx t
      · dsimp only [Htop]; rw [dif_neg hx]
        have hw := (CellTop.ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
        change st.H _ _ _ (0, SimplexCategory.toTop.map _ t) = _
        rw [st.H0]
        have hglue := Quot.sound (GeomRealRel.glue (CellTop.ez_exists S x).choose_spec.choose
          (CellTop.ez_exists S x).choose_spec.choose_spec.choose t)
        rw [hw] at hglue
        exact congrArg h hglue.symm
  · intro a b ha hb α x r t
    by_cases ha' : a ≤ n
    · by_cases hb' : b ≤ n
      · dsimp only [Hnew]; rw [dif_pos ha', dif_pos hb']; exact st.compat a b ha' hb' α x r t
      · have hbeq : b = n + 1 := by omega
        subst hbeq
        rw [Hnew_top]
        dsimp only [Hnew]; rw [dif_pos ha']
        by_cases hx : CellTop.NonDeg S (n + 1) x
        · have hnsurj : ¬ Function.Surjective α.toOrderHom := by
            intro hsurj
            have hc := Fintype.card_le_of_surjective α.toOrderHom hsurj
            simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
            omega
          obtain ⟨i, β, hβ⟩ := factor_through_delta α hnsurj
          rw [← hβ, S.map_comp, st.compat a n ha' le_rfl β (S.map (SimplexCategory.δ i) x) r t]
          dsimp only [Htop]; rw [dif_pos hx]
          have hcomp : SimplexCategory.toTop.map (β ≫ SimplexCategory.δ i) t =
              faceMap i (SimplexCategory.toTop.map β t) := by
            rw [SimplexCategory.toTop.map_comp, ← faceMap_eq_toTop_delta]; rfl
          rw [hcomp, Hnd_face x hx i r (SimplexCategory.toTop.map β t)]
        · dsimp only [Htop]; rw [dif_neg hx]
          have hm : (CellTop.ez_exists S x).choose ≤ n := ez_deg_dim_le S x hx
          have hw : S.map (CellTop.ez_exists S x).choose_spec.choose
              (CellTop.ez_exists S x).choose_spec.choose_spec.choose = x :=
            (CellTop.ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
          have hmap : S.map α x = S.map (α ≫ (CellTop.ez_exists S x).choose_spec.choose)
              (CellTop.ez_exists S x).choose_spec.choose_spec.choose := by
            rw [S.map_comp, hw]
          change st.H a ha' (S.map α x) (r, t) =
            st.H (CellTop.ez_exists S x).choose hm (CellTop.ez_exists S x).choose_spec.choose_spec.choose
              (r, SimplexCategory.toTop.map (CellTop.ez_exists S x).choose_spec.choose
                (SimplexCategory.toTop.map α t))
          rw [hmap, st.compat a (CellTop.ez_exists S x).choose ha' hm
            (α ≫ (CellTop.ez_exists S x).choose_spec.choose) _ r t, SimplexCategory.toTop.map_comp]
          rfl
    · have haeq : a = n + 1 := by omega
      subst haeq
      rw [Hnew_top]
      by_cases hb' : b ≤ n
      · dsimp only [Hnew]; rw [dif_pos hb']
        exact Htop_deg hb' α x r t
      · have hbeq : b = n + 1 := by omega
        subst hbeq
        rw [Hnew_top]
        by_cases hx : CellTop.NonDeg S (n + 1) x
        · by_cases hsurj : Function.Surjective α.toOrderHom
          · have hαid : α = 𝟙 _ := CellTop.eq_id_of_surjective α hsurj
            subst hαid
            rw [S.map_id, SimplexCategory.toTop.map_id]; rfl
          · obtain ⟨i, β, hβ⟩ := factor_through_delta α hsurj
            rw [← hβ, S.map_comp, Htop_deg le_rfl β (S.map (SimplexCategory.δ i) x) r t]
            dsimp only [Htop]; rw [dif_pos hx]
            have hcomp : SimplexCategory.toTop.map (β ≫ SimplexCategory.δ i) t =
                faceMap i (SimplexCategory.toTop.map β t) := by
              rw [SimplexCategory.toTop.map_comp, ← faceMap_eq_toTop_delta]; rfl
            rw [hcomp, Hnd_face x hx i r (SimplexCategory.toTop.map β t)]
        · have hm : (CellTop.ez_exists S x).choose ≤ n := ez_deg_dim_le S x hx
          have hw : S.map (CellTop.ez_exists S x).choose_spec.choose
              (CellTop.ez_exists S x).choose_spec.choose_spec.choose = x :=
            (CellTop.ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
          have hmap : S.map α x = S.map (α ≫ (CellTop.ez_exists S x).choose_spec.choose)
              (CellTop.ez_exists S x).choose_spec.choose_spec.choose := by
            rw [S.map_comp, hw]
          have hrhs : Htop x (r, SimplexCategory.toTop.map α t) =
              st.H (CellTop.ez_exists S x).choose hm (CellTop.ez_exists S x).choose_spec.choose_spec.choose
                (r, SimplexCategory.toTop.map (CellTop.ez_exists S x).choose_spec.choose
                  (SimplexCategory.toTop.map α t)) := by
            dsimp only [Htop]; rw [dif_neg hx]; rfl
          rw [hrhs, hmap, Htop_deg hm (α ≫ (CellTop.ez_exists S x).choose_spec.choose) _ r t,
            SimplexCategory.toTop.map_comp]
          rfl

lemma extendSkelHtpyState_of_le {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), CellTop.NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u))
    {d : ℕ} (hd : d ≤ n) (x : S.obj d) :
    (extendSkelHtpyState st Hnd Hnd_zero Hnd_face).H d (Nat.le_succ_of_le hd) x = st.H d hd x := by
  dsimp only [extendSkelHtpyState]
  rw [dif_pos hd]

lemma extendSkelHtpyState_top_nondeg {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), CellTop.NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u))
    (x : S.obj (n + 1)) (hx : CellTop.NonDeg S (n + 1) x) :
    (extendSkelHtpyState st Hnd Hnd_zero Hnd_face).H (n + 1) le_rfl x = Hnd x hx := by
  dsimp only [extendSkelHtpyState]
  rw [dif_neg (by omega), dif_pos hx]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.HEP.SkelState
