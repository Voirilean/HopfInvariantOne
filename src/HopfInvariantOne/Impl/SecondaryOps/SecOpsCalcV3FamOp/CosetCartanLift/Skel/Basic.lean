import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue

/-!
# Skeletal Compression (< q) and Nullhomotopy Extension (> q) into `emSpace q`

Proves `SkelCompressAndExtendEM`:
1. Any continuous map `h : GeomReal S → emSpace q` (`q ≥ 1`) is homotopic to a map `h'`
   that is constant `emBasepoint q` on `geomRealSkel S (q - 1)`.
2. Any continuous map `h : GeomReal S → emSpace q` (`q ≥ 1`) that is constant `emBasepoint q`
   on `geomRealSkel S q` is nullhomotopic to `ContinuousMap.const (GeomReal S) (emBasepoint q)`.

Both parts are built from a single inductive skeletal homotopy framework (`SkelHtpyState`)
using Eilenberg–Zilber decomposition for degenerate simplices, horn retractions (`glueHorn`)
for homotopy extension, and prism boundary filling (`gluePrismBoundary` + `extendFromSphere`
+ `emSpacePiVanish`) for killing simplices in dimensions `m ≠ q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

/-! ### 1. Topological and simplicial preliminaries -/

/-- Whitehead's lemma: `unitInterval × Quot r` carries the quotient topology from `unitInterval × E`. -/
private lemma continuous_of_id_prod_quot {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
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
private lemma factor_through_delta {a n : ℕ}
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

/-- `StdSimplex 0` has a unique point `stdSimplexZeroPt`. -/
private lemma stdSimplexZero_eq (t : StdSimplex 0) : t = stdSimplexZeroPt := by
  apply Subtype.ext
  funext i
  fin_cases i
  have ht : ∑ j : Fin 1, t.1 j = 1 := t.2
  simpa [stdSimplexZeroPt] using ht

/-- Characteristic cell map `Δ^d → GeomReal S` of a simplex `x : S.obj d`. -/
private noncomputable def cellMap (S : SimpSet) (d : ℕ) (x : S.obj d) :
    C(StdSimplex d, GeomReal S) :=
  (geomRealUnit S).toFun d x

private lemma faceMap_eq_toTop_delta {n : ℕ} (i : Fin (n + 2)) :
    faceMap i = SimplexCategory.toTop.map (SimplexCategory.δ i) := rfl

/-- If `x : S.obj (n + 1)` is degenerate, its Eilenberg–Zilber dimension is `≤ n`. -/
private lemma ez_deg_dim_le (S : SimpSet) {n : ℕ} (x : S.obj (n + 1)) (hx : ¬ NonDeg S (n + 1) x) :
    (ez_exists S x).choose ≤ n := by
  have haux : ∀ (m : ℕ) (σ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (w : S.obj m),
      Function.Surjective σ.toOrderHom → NonDeg S m w → S.map σ w = x → m ≤ n := by
    intro m σ w hsurj hnd hw
    have hle : m ≤ n + 1 := by
      have hc := Fintype.card_le_of_surjective σ.toOrderHom hsurj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
      omega
    by_contra hgt
    have hmeq : m = n + 1 := by omega
    subst hmeq
    have hσid : σ = 𝟙 _ := eq_id_of_surjective σ hsurj
    rw [hσid, S.map_id] at hw
    exact hx (hw ▸ hnd)
  exact haux _ _ _
    (ez_exists S x).choose_spec.choose_spec.choose_spec.1
    (ez_exists S x).choose_spec.choose_spec.choose_spec.2.1
    (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2

/-! ### 2. Inductive skeletal homotopy state -/

/-- A compatible family of homotopies on all simplices of `S` of dimension `≤ n`,
starting at `h` at time `0`. -/
private structure SkelHtpyState (S : SimpSet) {B : Type} [TopologicalSpace B]
    (h : C(GeomReal S, B)) (n : ℕ) where
  H : ∀ (d : ℕ), d ≤ n → S.obj d → C(unitInterval × StdSimplex d, B)
  H0 : ∀ (d : ℕ) (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d),
    H d hd x (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)
  compat : ∀ (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (α : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (x : S.obj b)
    (r : unitInterval) (t : StdSimplex a),
    H a ha (S.map α x) (r, t) = H b hb x (r, SimplexCategory.toTop.map α t)

/-- Generic inductive step: extend `st : SkelHtpyState S h n` to `n + 1` given homotopies on
all non-degenerate `(n + 1)`-simplices agreeing with `h` at `0` and with `st.H n` on all faces. -/
private noncomputable def extendSkelHtpyState {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) :
    SkelHtpyState S h (n + 1) := by
  classical
  let Htop : S.obj (n + 1) → C(unitInterval × StdSimplex (n + 1), B) := fun x =>
    if hx : NonDeg S (n + 1) x then Hnd x hx
    else
      (st.H (ez_exists S x).choose (ez_deg_dim_le S x hx)
        (ez_exists S x).choose_spec.choose_spec.choose).comp
        (ContinuousMap.prodMk ContinuousMap.fst
          ((SimplexCategory.toTop.map (ez_exists S x).choose_spec.choose).comp ContinuousMap.snd))
  have Htop_deg_aux : ∀ {k : ℕ} (hk : k ≤ n)
      (τ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk k) (z : S.obj k)
      (m : ℕ) (hm : m ≤ n) (σ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m) (w : S.obj m),
      Function.Surjective σ.toOrderHom → NonDeg S m w → S.map σ w = S.map τ z →
      ∀ (r : unitInterval) (t : StdSimplex (n + 1)),
        st.H m hm w (r, SimplexCategory.toTop.map σ t) =
          st.H k hk z (r, SimplexCategory.toTop.map τ t) := by
    intro k hk τ z m hm σ w hsurj hnd hw r t
    obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor τ
    have hr'_le : r' ≤ k := by
      have hc := Fintype.card_le_of_injective ι.toOrderHom hι_inj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
      omega
    obtain ⟨d, σ', w', hσ'_surj, hnd', hw'⟩ := ez_exists S (S.map ι z)
    have hw_eq : S.map σ w = S.map (e ≫ σ') w' := by
      rw [hw, S.map_comp, hw', ← S.map_comp, heι]
    rcases ez_unique S σ (e ≫ σ') w w' hsurj (hσ'_surj.comp he_surj) hnd hnd' hw_eq with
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
    have hnotnd : ¬ NonDeg S (n + 1) (S.map τ z) :=
      fun hnd => hnd ⟨k, τ, z, Nat.lt_succ_of_le hk, rfl⟩
    dsimp only [Htop]
    rw [dif_neg hnotnd]
    exact Htop_deg_aux hk τ z _ (ez_deg_dim_le S (S.map τ z) hnotnd) _ _
      (ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.1
      (ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.2.1
      (ez_exists S (S.map τ z)).choose_spec.choose_spec.choose_spec.2.2 r t
  let Hnew : ∀ (d : ℕ), d ≤ n + 1 → S.obj d → C(unitInterval × StdSimplex d, B) :=
    fun d hd x =>
      if hle : d ≤ n then st.H d hle x
      else
        have hdeq : d = n + 1 := by omega
        hdeq ▸ Htop (hdeq ▸ x)
  have Hnew_top : ∀ (x : S.obj (n + 1)), Hnew (n + 1) le_rfl x = Htop x := by
    intro x
    dsimp only [Hnew]
    rw [dif_neg (by omega)]
  refine
    { H := Hnew
      H0 := ?_
      compat := ?_ }
  · intro d hd x t
    by_cases hle : d ≤ n
    · dsimp only [Hnew]; rw [dif_pos hle]; exact st.H0 d hle x t
    · have hdeq : d = n + 1 := by omega
      subst hdeq
      rw [Hnew_top]
      by_cases hx : NonDeg S (n + 1) x
      · dsimp only [Htop]; rw [dif_pos hx]; exact Hnd_zero x hx t
      · dsimp only [Htop]; rw [dif_neg hx]
        have hw := (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
        change st.H _ _ _ (0, SimplexCategory.toTop.map _ t) = _
        rw [st.H0]
        have hglue := Quot.sound (GeomRealRel.glue (ez_exists S x).choose_spec.choose
          (ez_exists S x).choose_spec.choose_spec.choose t)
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
        by_cases hx : NonDeg S (n + 1) x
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
          have hm : (ez_exists S x).choose ≤ n := ez_deg_dim_le S x hx
          have hw : S.map (ez_exists S x).choose_spec.choose
              (ez_exists S x).choose_spec.choose_spec.choose = x :=
            (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
          have hmap : S.map α x = S.map (α ≫ (ez_exists S x).choose_spec.choose)
              (ez_exists S x).choose_spec.choose_spec.choose := by
            rw [S.map_comp, hw]
          change st.H a ha' (S.map α x) (r, t) =
            st.H (ez_exists S x).choose hm (ez_exists S x).choose_spec.choose_spec.choose
              (r, SimplexCategory.toTop.map (ez_exists S x).choose_spec.choose
                (SimplexCategory.toTop.map α t))
          rw [hmap, st.compat a (ez_exists S x).choose ha' hm
            (α ≫ (ez_exists S x).choose_spec.choose) _ r t, SimplexCategory.toTop.map_comp]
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
        by_cases hx : NonDeg S (n + 1) x
        · by_cases hsurj : Function.Surjective α.toOrderHom
          · have hαid : α = 𝟙 _ := eq_id_of_surjective α hsurj
            subst hαid
            rw [S.map_id, SimplexCategory.toTop.map_id]; rfl
          · obtain ⟨i, β, hβ⟩ := factor_through_delta α hsurj
            rw [← hβ, S.map_comp, Htop_deg le_rfl β (S.map (SimplexCategory.δ i) x) r t]
            dsimp only [Htop]; rw [dif_pos hx]
            have hcomp : SimplexCategory.toTop.map (β ≫ SimplexCategory.δ i) t =
                faceMap i (SimplexCategory.toTop.map β t) := by
              rw [SimplexCategory.toTop.map_comp, ← faceMap_eq_toTop_delta]; rfl
            rw [hcomp, Hnd_face x hx i r (SimplexCategory.toTop.map β t)]
        · have hm : (ez_exists S x).choose ≤ n := ez_deg_dim_le S x hx
          have hw : S.map (ez_exists S x).choose_spec.choose
              (ez_exists S x).choose_spec.choose_spec.choose = x :=
            (ez_exists S x).choose_spec.choose_spec.choose_spec.2.2
          have hmap : S.map α x = S.map (α ≫ (ez_exists S x).choose_spec.choose)
              (ez_exists S x).choose_spec.choose_spec.choose := by
            rw [S.map_comp, hw]
          have hrhs : Htop x (r, SimplexCategory.toTop.map α t) =
              st.H (ez_exists S x).choose hm (ez_exists S x).choose_spec.choose_spec.choose
                (r, SimplexCategory.toTop.map (ez_exists S x).choose_spec.choose
                  (SimplexCategory.toTop.map α t)) := by
            dsimp only [Htop]; rw [dif_neg hx]; rfl
          rw [hrhs, hmap, Htop_deg hm (α ≫ (ez_exists S x).choose_spec.choose) _ r t,
            SimplexCategory.toTop.map_comp]
          rfl

private lemma extendSkelHtpyState_of_le {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u))
    {d : ℕ} (hd : d ≤ n) (x : S.obj d) :
    (extendSkelHtpyState st Hnd Hnd_zero Hnd_face).H d (Nat.le_succ_of_le hd) x = st.H d hd x := by
  dsimp only [extendSkelHtpyState]
  rw [dif_pos hd]

private lemma extendSkelHtpyState_at_one {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {b₀ : B} {n : ℕ} (st : SkelHtpyState S h n)
    (Hnd : ∀ (x : S.obj (n + 1)), NonDeg S (n + 1) x → C(unitInterval × StdSimplex (n + 1), B))
    (Hnd_zero : ∀ x hx t, Hnd x hx (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩))
    (Hnd_face : ∀ x hx (i : Fin (n + 2)) r u,
      Hnd x hx (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u))
    (hst1 : ∀ d (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d), st.H d hd x (1, t) = b₀)
    (Hnd1 : ∀ x hx (t : StdSimplex (n + 1)), Hnd x hx (1, t) = b₀)
    (d : ℕ) (hd : d ≤ n + 1) (x : S.obj d) (t : StdSimplex d) :
    (extendSkelHtpyState st Hnd Hnd_zero Hnd_face).H d hd x (1, t) = b₀ := by
  by_cases hle : d ≤ n
  · rw [extendSkelHtpyState_of_le st Hnd Hnd_zero Hnd_face hle x]
    exact hst1 d hle x t
  · have hdeq : d = n + 1 := by omega
    subst hdeq
    dsimp only [extendSkelHtpyState]
    rw [dif_neg (by omega)]
    by_cases hx : NonDeg S (n + 1) x
    · rw [dif_pos hx]; exact Hnd1 x hx t
    · rw [dif_neg hx]; exact hst1 _ _ _ _

/-! ### 3. Concrete extension steps: constant, horn extension, and prism fill -/

/-- Face overlap compatibility for `H_face i = st.H n le_rfl (S.map (δ i) x)`. -/
private lemma skelHtpy_face_compat {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i j : Fin (n + 2)) (s : unitInterval) (t : StdSimplex (n + 1))
    (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (s, faceUnmap i ⟨t, hi⟩) =
      st.H n le_rfl (S.map (SimplexCategory.δ j) x) (s, faceUnmap j ⟨t, hj⟩) := by
  refine face_overlap_of_compat
    (fun k u => st.H n le_rfl (S.map (SimplexCategory.δ k) x) (s, u))
    (fun {r'} hnr a b hab u => ?_) i j t hi hj
  subst hnr
  dsimp only
  have h1 := st.compat r' (r' + 1) (Nat.le_succ r') le_rfl
    (SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab)))
    (S.map (SimplexCategory.δ a) x) s u
  have h2 := st.compat r' (r' + 1) (Nat.le_succ r') le_rfl
    (SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab)))
    (S.map (SimplexCategory.δ b) x) s u
  have hδ : SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab)) ≫
      SimplexCategory.δ a =
      SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab)) ≫
      SimplexCategory.δ b := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    apply Fin.ext
    change (a.succAbove ((b.pred _).succAbove k)).1 =
      (b.succAbove ((a.castPred _).succAbove k)).1
    have hab' : a.1 < b.1 := hab
    simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_pred, Fin.coe_castPred]
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
  have hmid :
      st.H r' (Nat.le_succ r') (S.map (SimplexCategory.δ (b.pred (by intro h0; rw [h0] at hab; exact Nat.not_lt_zero _ hab))) (S.map (SimplexCategory.δ a) x)) (s, u) =
      st.H r' (Nat.le_succ r') (S.map (SimplexCategory.δ (a.castPred (by intro h0; rw [h0] at hab; exact not_lt.mpr (Fin.le_last b) hab))) (S.map (SimplexCategory.δ b) x)) (s, u) := by
    rw [← S.map_comp, ← S.map_comp, hδ]
  exact h1.symm.trans (hmid.trans h2)

/-- Face value at `r = 0`. -/
private lemma skelHtpy_face_zero {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) (x : S.obj (n + 1))
    (i : Fin (n + 2)) (u : StdSimplex n) :
    st.H n le_rfl (S.map (SimplexCategory.δ i) x) (0, u) =
      (h.comp (cellMap S (n + 1) x)) (faceMap i u) := by
  rw [st.H0]
  exact congrArg h (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x u))

/-- Horn-extension step: extend any `SkelHtpyState S h n` to `n + 1` via `glueHorn`. -/
private noncomputable def hornExtendStep {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {n : ℕ} (st : SkelHtpyState S h n) :
    SkelHtpyState S h (n + 1) :=
  extendSkelHtpyState st
    (fun x _ =>
      let K := glueHorn (h.comp (cellMap S (n + 1) x))
        (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
        (skelHtpy_face_zero st x) (skelHtpy_face_compat st x)
      K.1.comp (ContinuousMap.prodMk
        ((simplexBallHomeo n : C(StdSimplex (n + 1), ClosedBall (n + 1))).comp ContinuousMap.snd)
        ContinuousMap.fst))
    (fun x _ t =>
      (glueHorn (h.comp (cellMap S (n + 1) x))
        (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
        (skelHtpy_face_zero st x) (skelHtpy_face_compat st x)).2.1 t)
    (fun x _ i r u =>
      (glueHorn (h.comp (cellMap S (n + 1) x))
        (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
        (skelHtpy_face_zero st x) (skelHtpy_face_compat st x)).2.2 i r u)

/-- Iterate `hornExtendStep` `m` times starting from dimension `k`. -/
private noncomputable def hornExtendIter {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {k : ℕ} (st : SkelHtpyState S h k) :
    ∀ m : ℕ, SkelHtpyState S h (k + m)
  | 0 => st
  | m + 1 => hornExtendStep (hornExtendIter st m)

/-- Prism-fill step into `emSpace q`: when `n + 1 ≠ q` and `st` ends at `emBasepoint q` at `r = 1`,
extend `st` to `n + 1` so that it also ends at `emBasepoint q` at `r = 1`. -/
private noncomputable def prismFillStep {S : SimpSet} {q : ℕ} (hq : 1 ≤ q)
    {h : C(GeomReal S, emSpace q)} {n : ℕ} (hne : n + 1 ≠ q)
    (st : SkelHtpyState S h n)
    (hst1 : ∀ d (hd : d ≤ n) (x : S.obj d) (t : StdSimplex d),
      st.H d hd x (1, t) = emBasepoint q) :
    { st' : SkelHtpyState S h (n + 1) //
      (∀ d (hd : d ≤ n) (x : S.obj d), st'.H d (Nat.le_succ_of_le hd) x = st.H d hd x) ∧
      (∀ d (hd : d ≤ n + 1) (x : S.obj d) (t : StdSimplex d),
        st'.H d hd x (1, t) = emBasepoint q) } := by
  classical
  have hcell : ∀ x : S.obj (n + 1),
      ∃ Hnew : C(unitInterval × StdSimplex (n + 1), emSpace q),
        (∀ t, Hnew (0, t) = h (Quot.mk (GeomRealRel S) ⟨⟨n + 1, x⟩, t⟩)) ∧
        (∀ t, Hnew (1, t) = emBasepoint q) ∧
        (∀ (i : Fin (n + 2)) r u,
          Hnew (r, faceMap i u) = st.H n le_rfl (S.map (SimplexCategory.δ i) x) (r, u)) := by
    intro x
    let G := gluePrismBoundary (emBasepoint q) (h.comp (cellMap S (n + 1) x))
      (fun i => st.H n le_rfl (S.map (SimplexCategory.δ i) x))
      (skelHtpy_face_zero st x)
      (fun i u => hst1 n le_rfl (S.map (SimplexCategory.δ i) x) u)
      (skelHtpy_face_compat st x)
    have hhom : ContinuousMap.Homotopic G.1 (ContinuousMap.const (Sphere (n + 1)) (emBasepoint q)) :=
      emSpacePiVanish q hq (n + 1) hne G.1 (ContinuousMap.const _ (emBasepoint q))
    obtain ⟨Fext, hFext⟩ := extendFromSphere (emBasepoint q) G.1 hhom
    let Hnew : C(unitInterval × StdSimplex (n + 1), emSpace q) :=
      Fext.comp ((simplexPrismHomeo n : C(StdSimplex (n + 1) × unitInterval, ClosedBall (n + 2))).comp
        ContinuousMap.prodSwap)
    refine ⟨Hnew, ?_, ?_, ?_⟩
    · intro t
      have hbdry : ‖(simplexPrismHomeo n (t, 0)).1‖ = 1 :=
        (simplexPrismHomeo_boundary_iff (t, 0)).mpr (Or.inr (Or.inl rfl))
      let u : Sphere (n + 1) := ⟨(simplexPrismHomeo n (t, 0)).1, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hbdry⟩
      have hu : sphereToClosedBall (n + 1) u = simplexPrismHomeo n (t, 0) := Subtype.ext rfl
      change Fext (simplexPrismHomeo n (t, 0)) = _
      rw [← hu, hFext u]
      exact G.2.1 t
    · intro t
      have hbdry : ‖(simplexPrismHomeo n (t, 1)).1‖ = 1 :=
        (simplexPrismHomeo_boundary_iff (t, 1)).mpr (Or.inr (Or.inr rfl))
      let u : Sphere (n + 1) := ⟨(simplexPrismHomeo n (t, 1)).1, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hbdry⟩
      have hu : sphereToClosedBall (n + 1) u = simplexPrismHomeo n (t, 1) := Subtype.ext rfl
      change Fext (simplexPrismHomeo n (t, 1)) = _
      rw [← hu, hFext u]
      exact G.2.2.1 t
    · intro i r u
      have hbdry : ‖(simplexPrismHomeo n (faceMap i u, r)).1‖ = 1 :=
        (simplexPrismHomeo_boundary_iff (faceMap i u, r)).mpr (Or.inl ⟨i, faceMap_coord_self i u⟩)
      let v : Sphere (n + 1) := ⟨(simplexPrismHomeo n (faceMap i u, r)).1, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hbdry⟩
      have hv : sphereToClosedBall (n + 1) v = simplexPrismHomeo n (faceMap i u, r) := Subtype.ext rfl
      change Fext (simplexPrismHomeo n (faceMap i u, r)) = _
      rw [← hv, hFext v]
      exact G.2.2.2 i r u
  let st' := extendSkelHtpyState st
    (fun x _ => (hcell x).choose)
    (fun x _ t => (hcell x).choose_spec.1 t)
    (fun x _ i r u => (hcell x).choose_spec.2.2 i r u)
  refine ⟨st', ?_, ?_⟩
  · intro d hd x
    exact extendSkelHtpyState_of_le st _ _ _ hd x
  · intro d hd x t
    exact extendSkelHtpyState_at_one st _ _ _ hst1 (fun x _ t => (hcell x).choose_spec.2.1 t) d hd x t

/-- Iterate `prismFillStep` `m` times starting from dimension `q`. -/
private noncomputable def prismFillIter {S : SimpSet} {q : ℕ} (hq : 1 ≤ q)
    {h : C(GeomReal S, emSpace q)} (st : SkelHtpyState S h q)
    (hst1 : ∀ d (hd : d ≤ q) (x : S.obj d) (t : StdSimplex d),
      st.H d hd x (1, t) = emBasepoint q) :
    ∀ m : ℕ, { st' : SkelHtpyState S h (q + m) //
      ∀ d (hd : d ≤ q + m) (x : S.obj d) (t : StdSimplex d),
        st'.H d hd x (1, t) = emBasepoint q }
  | 0 => ⟨st, hst1⟩
  | m + 1 =>
      let prev := prismFillIter hq st hst1 m
      let res := prismFillStep hq (by omega : q + m + 1 ≠ q) prev.1 prev.2
      ⟨res.1, res.2.2⟩

/-- Constant homotopy state at `b₀` on all simplices of dimension `≤ k` when `h` is constant `b₀`
on `geomRealSkel S k`. -/
private def constSkelHtpyState {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} {b₀ : B} (k : ℕ)
    (hh : ∀ y ∈ geomRealSkel S k, h y = b₀) : SkelHtpyState S h k where
  H _ _ _ := ContinuousMap.const _ b₀
  H0 d hd x t := (hh _ ⟨d, hd, x, t, rfl⟩).symm
  compat _ _ _ _ _ _ _ _ := rfl

/-! ### 4. Assembling a coherent sequence of skeletal homotopy states into a global homotopy -/

private lemma coherent_state_eq {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x)
    {m n d : ℕ} (hdm : d ≤ m) (hdn : d ≤ n) (hmn : m ≤ n) (x : S.obj d) :
    (seq n).H d hdn x = (seq m).H d hdm x := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    exact (hcoh k d (le_trans hdm hmk) x).trans (ih (le_trans hdm hmk))

/-- Assemble a coherent sequence of skeletal homotopy states into a global continuous homotopy
`H : C(unitInterval × GeomReal S, B)` starting at `h`. -/
private noncomputable def assembleHomotopy {S : SimpSet} {B : Type} [TopologicalSpace B]
    {h : C(GeomReal S, B)} (seq : ∀ n, SkelHtpyState S h n)
    (hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x) :
    { H : C(unitInterval × GeomReal S, B) //
      (∀ y : GeomReal S, H (0, y) = h y) ∧
      (∀ (d : ℕ) (x : S.obj d) (r : unitInterval) (t : StdSimplex d),
        H (r, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = (seq d).H d le_rfl x (r, t)) } := by
  let Hraw : unitInterval × (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) → B :=
    fun q => (seq q.2.1.1).H q.2.1.1 le_rfl q.2.1.2 (q.1, q.2.2)
  have hrel : ∀ (r : unitInterval)
      (a b : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1),
      GeomRealRel S a b → Hraw (r, a) = Hraw (r, b) := by
    intro r a b hab
    cases hab with
    | @glue m n α x t =>
      dsimp only [Hraw]
      let N := max m n
      have hmN : m ≤ N := le_max_left m n
      have hnN : n ≤ N := le_max_right m n
      rw [← coherent_state_eq seq hcoh le_rfl hmN hmN (S.map α x),
          ← coherent_state_eq seq hcoh le_rfl hnN hnN x]
      exact (seq N).compat m n hmN hnN α x r t
  let Hfun : unitInterval × GeomReal S → B :=
    fun p => Quot.lift (fun a => Hraw (p.1, a)) (hrel p.1) p.2
  have hHraw_cont : Continuous Hraw := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r, ⟨⟨d, x⟩, t⟩⟩
    let idx : Σ n : ℕ, S.obj n := ⟨d, x⟩
    let U : Set (unitInterval × (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1)) :=
      Set.univ ×ˢ (Sigma.mk idx '' Set.univ)
    have hU_open : IsOpen U := isOpen_univ.prod (isOpenMap_sigmaMk _ isOpen_univ)
    have hmem : (r, ⟨idx, t⟩) ∈ U := ⟨Set.mem_univ _, t, Set.mem_univ _, rfl⟩
    have hOn : ContinuousOn Hraw U := by
      rw [continuousOn_iff_continuous_restrict, continuous_def]
      intro V hV
      have hopen_map : IsOpenMap (fun q : unitInterval × StdSimplex d =>
          (q.1, (⟨idx, q.2⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1))) :=
        IsOpenMap.prodMap IsOpenMap.id isOpenMap_sigmaMk
      have hpre_eq : (Set.restrict U Hraw) ⁻¹' V =
          Subtype.val ⁻¹' ((fun q : unitInterval × StdSimplex d =>
            (q.1, (⟨idx, q.2⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1))) ''
            (((seq d).H d le_rfl x) ⁻¹' V)) := by
        ext ⟨⟨r', ⟨p', t'⟩⟩, hmem'⟩
        rcases hmem'.2 with ⟨u, _, hu⟩
        cases hu
        simp only [Set.mem_preimage, Set.restrict_apply, Set.mem_image, Prod.mk.injEq,
          Sigma.mk.inj_iff, heq_eq_eq]
        constructor
        · intro hV'
          exact ⟨(r', u), hV', rfl, trivial, rfl⟩
        · rintro ⟨⟨r'', u''⟩, hV'', hr, _, hu'⟩
          cases hr; cases hu'; exact hV''
      rw [hpre_eq]
      exact (hopen_map _ (hV.preimage ((seq d).H d le_rfl x).continuous)).preimage
        continuous_subtype_val
    exact hOn.continuousAt (hU_open.mem_nhds hmem)
  have hH_cont : Continuous Hfun :=
    continuous_of_id_prod_quot Hfun hHraw_cont
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_⟩
  · intro y
    induction y using Quot.ind with
    | _ p =>
      rcases p with ⟨⟨d, x⟩, t⟩
      exact (seq d).H0 d le_rfl x t
  · intro d x r t
    rfl

/-! ### 5. Part 1: Skeletal compression below `q` -/

/-- Step `0`: homotope any `h : GeomReal S → emSpace q` (`q ≥ 1`) to a map constant `emBasepoint q`
on the `0`-skeleton `geomRealSkel S 0`. -/
private lemma compress_skel_zero (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (h : C(GeomReal S, emSpace q)) :
    ∃ h' : C(GeomReal S, emSpace q),
      ContinuousMap.Homotopic h h' ∧
      ∀ y ∈ geomRealSkel S 0, h' y = emBasepoint q := by
  haveI : PathConnectedSpace (emSpace q) := emSpacePathConn q hq
  let st0 : SkelHtpyState S h 0 :=
    { H := fun d hd x => by
        obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
        exact (PathConnectedSpace.somePath
          (h (Quot.mk (GeomRealRel S) ⟨⟨0, x⟩, stdSimplexZeroPt⟩))
          (emBasepoint q)).toContinuousMap.comp ContinuousMap.fst
      H0 := fun d hd x t => by
        obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
        rw [stdSimplexZero_eq t]
        exact Path.source _
      compat := fun a b ha hb α x r t => by
        obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha
        obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb
        have hα : α = 𝟙 _ := eq_id_of_surjective α (fun j => ⟨0, by
          apply Fin.ext
          have h1 := (α.toOrderHom 0).2
          have h2 := j.2
          simp only [SimplexCategory.len_mk] at h1 h2
          omega⟩)
        subst hα
        rw [S.map_id, SimplexCategory.toTop.map_id]; rfl }
  let seq : ∀ n, SkelHtpyState S h n := Nat.rec st0 (fun _ st => hornExtendStep st)
  have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x :=
    fun n d hd x => extendSkelHtpyState_of_le (seq n) _ _ _ hd x
  obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq hcoh
  let h' : C(GeomReal S, emSpace q) :=
    H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) (1 : unitInterval))
      (ContinuousMap.id (GeomReal S)))
  refine ⟨h', ⟨⟨H, hH0, fun _ => rfl⟩⟩, ?_⟩
  rintro y ⟨d, hd, x, t, rfl⟩
  obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
  change H (1, Quot.mk (GeomRealRel S) ⟨⟨0, x⟩, t⟩) = emBasepoint q
  rw [hHcell 0 x 1 t]
  exact Path.target _

/-- Inductive step `k → k + 1` (`k + 1 < q`): given `h` constant `emBasepoint q` on
`geomRealSkel S k`, homotope `h` to `h'` constant `emBasepoint q` on `geomRealSkel S (k + 1)`. -/
private lemma compress_skel_succ (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    {k : ℕ} (hk : k + 1 < q)
    (h : C(GeomReal S, emSpace q))
    (hh : ∀ y ∈ geomRealSkel S k, h y = emBasepoint q) :
    ∃ h' : C(GeomReal S, emSpace q),
      ContinuousMap.Homotopic h h' ∧
      ∀ y ∈ geomRealSkel S (k + 1), h' y = emBasepoint q := by
  let st_k : SkelHtpyState S h k := constSkelHtpyState k hh
  have hst_k1 : ∀ d (hd : d ≤ k) (x : S.obj d) (t : StdSimplex d),
      st_k.H d hd x (1, t) = emBasepoint q := fun _ _ _ _ => rfl
  let fill := prismFillStep hq (by omega : k + 1 ≠ q) st_k hst_k1
  let seqAbove : ∀ m, SkelHtpyState S h (k + 1 + m) := hornExtendIter fill.1
  let seq' : ∀ n, SkelHtpyState S h n := fun n =>
    if hle : n ≤ k then
      constSkelHtpyState n (fun y ⟨d, hd, x, t, hy⟩ => hh y ⟨d, le_trans hd hle, x, t, hy⟩)
    else
      (by omega : k + 1 + (n - (k + 1)) = n) ▸ seqAbove (n - (k + 1))
  have hseq'_le : ∀ n (hle : n ≤ k),
      seq' n = constSkelHtpyState n (fun y ⟨d, hd, x, t, hy⟩ => hh y ⟨d, le_trans hd hle, x, t, hy⟩) :=
    fun n hle => dif_pos hle
  have hseq'_ge : ∀ m, seq' (k + 1 + m) = seqAbove m := by
    intro m
    dsimp only [seq']
    rw [dif_neg (by omega)]
    have hsub : k + 1 + m - (k + 1) = m := by omega
    generalize_proofs hpf
    revert hpf
    rw [hsub]
    intro hpf
    rfl
  have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq' (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq' n).H d hd x := by
    intro n d hd x
    by_cases hlt : n < k
    · rw [hseq'_le (n + 1) hlt, hseq'_le n (le_of_lt hlt)]; rfl
    · by_cases heq : n = k
      · subst heq
        have h1 : seq' (n + 1) = fill.1 := hseq'_ge 0
        rw [h1, hseq'_le n le_rfl]
        exact fill.2.1 d hd x
      · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
        change (seq' (k + 1 + (m + 1))).H d _ x = (seq' (k + 1 + m)).H d hd x
        rw [hseq'_ge (m + 1), hseq'_ge m]
        dsimp only [seqAbove, hornExtendIter, hornExtendStep]
        exact extendSkelHtpyState_of_le (hornExtendIter fill.1 m) _ _ _ hd x
  obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq' hcoh
  let h' : C(GeomReal S, emSpace q) :=
    H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) (1 : unitInterval))
      (ContinuousMap.id (GeomReal S)))
  refine ⟨h', ⟨⟨H, hH0, fun _ => rfl⟩⟩, ?_⟩
  rintro y ⟨d, hd, x, t, rfl⟩
  change H (1, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint q
  rw [hHcell d x 1 t]
  rw [← coherent_state_eq seq' hcoh le_rfl hd hd x]
  have h1 : seq' (k + 1) = fill.1 := hseq'_ge 0
  rw [h1]
  exact fill.2.2 d hd x t

/-- Part 1 of `SkelCompressAndExtendEM`: compress the `(q - 1)`-skeleton to `emBasepoint q`. -/
private lemma compress_below_q (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (h : C(GeomReal S, emSpace q)) :
    ∃ h' : C(GeomReal S, emSpace q),
      ContinuousMap.Homotopic h h' ∧
      ∀ y ∈ geomRealSkel S (q - 1), h' y = emBasepoint q := by
  have hstep : ∀ (k : ℕ), k < q →
      ∃ h' : C(GeomReal S, emSpace q),
        ContinuousMap.Homotopic h h' ∧
        ∀ y ∈ geomRealSkel S k, h' y = emBasepoint q := by
    intro k
    induction k with
    | zero => intro _; exact compress_skel_zero S q hq h
    | succ k ih =>
      intro hk
      obtain ⟨h₁, hhom₁, hh₁⟩ := ih (by omega)
      obtain ⟨h₂, hhom₂, hh₂⟩ := compress_skel_succ S q hq hk h₁ hh₁
      exact ⟨h₂, hhom₁.trans hhom₂, hh₂⟩
  exact hstep (q - 1) (by omega)

/-! ### 6. Part 2: Nullhomotopy extension above `q` -/

/-- Part 2 of `SkelCompressAndExtendEM`: any map `GeomReal S → emSpace q` (`q ≥ 1`) that is
constant `emBasepoint q` on `geomRealSkel S q` is nullhomotopic to `emBasepoint q`. -/
private lemma extend_above_q (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (h : C(GeomReal S, emSpace q))
    (hh : ∀ y ∈ geomRealSkel S q, h y = emBasepoint q) :
    ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q)) := by
  let st_q : SkelHtpyState S h q := constSkelHtpyState q hh
  let seqAbove := prismFillIter hq st_q (fun _ _ _ _ => rfl)
  let seq : ∀ n, SkelHtpyState S h n := fun n =>
    if hle : n ≤ q then
      constSkelHtpyState n (fun y ⟨d, hd, x, t, hy⟩ => hh y ⟨d, le_trans hd hle, x, t, hy⟩)
    else
      (by omega : q + (n - q) = n) ▸ (seqAbove (n - q)).1
  have hseq_le : ∀ n (hle : n ≤ q),
      seq n = constSkelHtpyState n (fun y ⟨d, hd, x, t, hy⟩ => hh y ⟨d, le_trans hd hle, x, t, hy⟩) :=
    fun n hle => dif_pos hle
  have hseq_ge : ∀ m, seq (q + m) = (seqAbove m).1 := by
    intro m
    cases m with
    | zero =>
      exact dif_pos le_rfl
    | succ m =>
      dsimp only [seq]
      rw [dif_neg (by omega)]
      have hsub : q + (m + 1) - q = m + 1 := by omega
      generalize_proofs hpf
      revert hpf
      rw [hsub]
      intro hpf
      rfl
  have hcoh : ∀ n d (hd : d ≤ n) (x : S.obj d),
      (seq (n + 1)).H d (Nat.le_succ_of_le hd) x = (seq n).H d hd x := by
    intro n d hd x
    by_cases hlt : n < q
    · rw [hseq_le (n + 1) hlt, hseq_le n (le_of_lt hlt)]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = q + m := ⟨n - q, by omega⟩
      change (seq (q + (m + 1))).H d _ x = (seq (q + m)).H d hd x
      rw [hseq_ge (m + 1), hseq_ge m]
      exact (prismFillStep hq (by omega : q + m + 1 ≠ q) (seqAbove m).1 (seqAbove m).2).2.1 d hd x
  obtain ⟨H, hH0, hHcell⟩ := assembleHomotopy seq hcoh
  refine ⟨⟨H, hH0, ?_⟩⟩
  intro y
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨d, x⟩, t⟩
    change H (1, Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint q
    rw [hHcell d x 1 t]
    by_cases hle : d ≤ q
    · rw [hseq_le d hle]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d = q + m := ⟨d - q, by omega⟩
      rw [hseq_ge m]
      exact (seqAbove m).2 (q + m) le_rfl x t

/-! ### 7. Main theorem -/

/-- `SkelCompressAndExtendEM`: skeletal compression below `q` and nullhomotopy extension above `q`
for maps `GeomReal S → emSpace q` (`q ≥ 1`). -/
theorem skelCompressAndExtendEM : SkelCompressAndExtendEM := by
  intro S q hq
  exact ⟨compress_below_q S q hq, extend_above_q S q hq⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
