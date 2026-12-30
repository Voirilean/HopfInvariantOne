import HopfInvariantOne.Specs.SecOpsCosetExistLiftNullSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.BdryMap
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl

/-!
# Extending Nullhomotopy Above the `q`-Skeleton (`M10M_SQFAM_COSET_EXIST_LIFT_NULL_EXT`)

Proves `EMExtendNullAboveQStatement`: any continuous map `h : |S| → emSpace q` (`q ≥ 1`) that is
constant `emBasepoint q` on `geomRealSkel S q` is homotopic to `ContinuousMap.const _ (emBasepoint q)`.

We construct a continuous map `F : |S × Δ¹| → emSpace q` agreeing with `h` on `S × {0}` and
`emBasepoint q` on `S × {1}` by skeletal induction on `m ≥ q + 1`, using `emSpacePiVanish`
(for `m > q`) and `SerreCWCellConnVanish.extendFromBdry`, then precompose with `geomRealCyl S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftNullSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.BdryMap

private lemma comp_const0Hom {r d : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) :
    α ≫ const0Hom d = const0Hom r := by
  apply SimplexCategory.Hom.ext; ext i; rfl

private lemma comp_const1Hom {r d : ℕ} (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d) :
    α ≫ const1Hom d = const1Hom r := by
  apply SimplexCategory.Hom.ext; ext i; rfl

private lemma const1Hom_ne_const0Hom (d : ℕ) : const1Hom d ≠ const0Hom d := by
  intro h
  have hv := congrArg (fun f : SimplexCategory.mk d ⟶ SimplexCategory.mk 1 =>
    (f.toOrderHom 0).1) h
  simp [const1Hom, const0Hom] at hv

private lemma comp_eq_const0_of_epi {r d : ℕ}
    (e : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (he : Function.Surjective e.toOrderHom)
    (γ : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (hγ : e ≫ γ = const0Hom r) : γ = const0Hom d := by
  apply SimplexCategory.Hom.ext; ext j
  obtain ⟨i, hi⟩ := he j
  have hv := congrArg (fun f : SimplexCategory.mk r ⟶ SimplexCategory.mk 1 =>
    (f.toOrderHom i).1) hγ
  change (γ.toOrderHom (e.toOrderHom i)).1 = 0 at hv
  rw [hi] at hv; exact hv

private lemma comp_eq_const1_of_epi {r d : ℕ}
    (e : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (he : Function.Surjective e.toOrderHom)
    (γ : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (hγ : e ≫ γ = const1Hom r) : γ = const1Hom d := by
  apply SimplexCategory.Hom.ext; ext j
  obtain ⟨i, hi⟩ := he j
  have hv := congrArg (fun f : SimplexCategory.mk r ⟶ SimplexCategory.mk 1 =>
    (f.toOrderHom i).1) hγ
  change (γ.toOrderHom (e.toOrderHom i)).1 = 1 at hv
  rw [hi] at hv; exact hv

private lemma ez_dim_le_of_not_nonDeg {T : SimpSet} {m r : ℕ} {z : T.obj (m + 1)}
    (hnd : ¬ NonDeg T (m + 1) z)
    {σ : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk r} {w : T.obj r}
    (hsurj : Function.Surjective σ.toOrderHom) (hwnd : NonDeg T r w) (hmap : T.map σ w = z) :
    r ≤ m := by
  by_contra hnot
  have hcard := Fintype.card_le_of_surjective σ.toOrderHom hsurj
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
  have heq : r = m + 1 := by omega
  subst heq
  have hσid : σ = 𝟙 _ := eq_id_of_surjective σ hsurj
  have hzw : w = z := by rw [← hmap, hσid, T.map_id]
  exact hnd (hzw ▸ hwnd)

/-- Skeletal extension data on `(S × Δ¹)` up to dimension `m`. -/
private structure CylExtData (S : SimpSet) (q : ℕ) (h : C(GeomReal S, emSpace q)) (m : ℕ) where
  fam : SkelFamily (simpProd S stdSimpSet1) (emSpace q) m
  on_const0 : ∀ {d : ℕ} (hd : d ≤ m) (x : S.obj d) (t : StdSimplex d),
    fam.map d hd (x, const0Hom d) t = h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩)
  on_const1 : ∀ {d : ℕ} (hd : d ≤ m) (x : S.obj d) (t : StdSimplex d),
    fam.map d hd (x, const1Hom d) t = emBasepoint q

private lemma h_eq_basepoint_of_non_const0 {S : SimpSet} {q : ℕ} {h : C(GeomReal S, emSpace q)}
    (hskel : ∀ y ∈ geomRealSkel S q, h y = emBasepoint q)
    {r d : ℕ} (hd : d ≤ q + 1) (α : SimplexCategory.mk r ⟶ SimplexCategory.mk d)
    (x : S.obj d) (β : SimplexCategory.mk d ⟶ SimplexCategory.mk 1)
    (hβ : β ≠ const0Hom d) (hαβ : α ≫ β = const0Hom r) (t : StdSimplex r) :
    h (Quot.mk (GeomRealRel S) ⟨⟨r, S.map α x⟩, t⟩) = emBasepoint q := by
  have hv₀ : ∃ v₀ : Fin (d + 1), β.toOrderHom v₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hβ; apply SimplexCategory.Hom.ext; ext j
    exact congrArg Fin.val (hall j)
  obtain ⟨v₀, hv₀⟩ := hv₀
  obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor α
  have hmiss : ∀ k : Fin (r' + 1), ι.toOrderHom k ≠ v₀ := by
    intro k hk
    obtain ⟨i, hi⟩ := he_surj k
    have hval := congrArg (fun f : SimplexCategory.mk r ⟶ SimplexCategory.mk 1 =>
      f.toOrderHom i) hαβ
    change β.toOrderHom (α.toOrderHom i) = 0 at hval
    have hαi : α.toOrderHom i = v₀ := by
      rw [← heι]; change ι.toOrderHom (e.toOrderHom i) = v₀; rw [hi, hk]
    rw [hαi] at hval
    exact hv₀ hval
  have hr'_le : r' ≤ q := by
    have hsub : Finset.univ.image ι.toOrderHom ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ v₀)
        exact hmiss k hk
    have hc := Finset.card_lt_card hsub
    rw [Finset.card_image_of_injective _ hι_inj] at hc
    simp only [Finset.card_univ, Fintype.card_fin, SimplexCategory.len_mk] at hc
    omega
  have hglue : Quot.mk (GeomRealRel S) ⟨⟨r, S.map α x⟩, t⟩ =
      Quot.mk (GeomRealRel S) ⟨⟨r', S.map ι x⟩, SimplexCategory.toTop.map e t⟩ := by
    rw [← heι, S.map_comp]
    exact Quot.sound (GeomRealRel.glue e (S.map ι x) t)
  rw [hglue]
  exact hskel _ ⟨r', hr'_le, S.map ι x, SimplexCategory.toTop.map e t, rfl⟩

/-- Base case: extension data on all simplices of `S × Δ¹` of dimension `≤ q + 1`. -/
private noncomputable def baseExtData (S : SimpSet) (q : ℕ) (h : C(GeomReal S, emSpace q))
    (hskel : ∀ y ∈ geomRealSkel S q, h y = emBasepoint q) :
    CylExtData S q h (q + 1) := by
  classical
  let mapFn : ∀ (d : ℕ), d ≤ q + 1 → (simpProd S stdSimpSet1).obj d → C(StdSimplex d, emSpace q) :=
    fun d _ z =>
      if z.2 = const0Hom d then h.comp ((geomRealUnit S).toFun d z.1)
      else ContinuousMap.const (StdSimplex d) (emBasepoint q)
  refine ⟨⟨mapFn, ?_⟩, ?_, ?_⟩
  · intro r d _ hd α z t
    rcases z with ⟨x, β⟩
    dsimp only [mapFn, simpProd, stdSimpSet1]
    by_cases hβ : β = const0Hom d
    · subst hβ
      rw [if_pos (comp_const0Hom α), if_pos rfl]
      change h (Quot.mk (GeomRealRel S) ⟨⟨r, S.map α x⟩, t⟩) =
        h (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, SimplexCategory.toTop.map α t⟩)
      exact congrArg h (Quot.sound (GeomRealRel.glue α x t))
    · rw [if_neg hβ]
      by_cases hαβ : α ≫ β = const0Hom r
      · rw [if_pos hαβ]
        exact h_eq_basepoint_of_non_const0 hskel hd α x β hβ hαβ t
      · rw [if_neg hαβ]; rfl
  · intro d _ x t
    dsimp only [mapFn]; rw [if_pos rfl]; rfl
  · intro d _ x t
    dsimp only [mapFn]; rw [if_neg (const1Hom_ne_const0Hom d)]; rfl

/-- Inductive step: extend `CylExtData S q h m` (`m ≥ q + 1`) to dimension `m + 1`. -/
private noncomputable def stepExtData {S : SimpSet} {q : ℕ} {h : C(GeomReal S, emSpace q)}
    (hq : 1 ≤ q) {m : ℕ} (hm : q + 1 ≤ m) (E : CylExtData S q h m) :
    { E' : CylExtData S q h (m + 1) //
      ∀ (d : ℕ) (hd : d ≤ m) (z : (simpProd S stdSimpSet1).obj d),
        E'.fam.map d (Nat.le_succ_of_le hd) z = E.fam.map d hd z } := by
  classical
  let T := simpProd S stdSimpSet1
  let topMap : T.obj (m + 1) → C(StdSimplex (m + 1), emSpace q) := fun z =>
    if z.2 = const0Hom (m + 1) then
      h.comp ((geomRealUnit S).toFun (m + 1) z.1)
    else if z.2 = const1Hom (m + 1) then
      ContinuousMap.const (StdSimplex (m + 1)) (emBasepoint q)
    else if hnd : NonDeg T (m + 1) z then
      let g := bdryMap E.fam z
      let hH := emSpacePiVanish q hq m (by omega)
        (g.comp ((bdryHomeoSphere m).symm : C(Sphere m, SimplexBdry (m + 1))))
        (ContinuousMap.const (Sphere m) (emBasepoint q))
      (extendFromBdry m (emBasepoint q) g hH).1
    else
      let hex := ez_exists T z
      let r := Classical.choose hex
      let hex1 := Classical.choose_spec hex
      let σ := Classical.choose hex1
      let hex2 := Classical.choose_spec hex1
      let w := Classical.choose hex2
      let hspec := Classical.choose_spec hex2
      have hr : r ≤ m := ez_dim_le_of_not_nonDeg hnd hspec.1 hspec.2.1 hspec.2.2
      (E.fam.map r hr w).comp ⟨SimplexCategory.toTop.map σ, (SimplexCategory.toTop.map σ).continuous⟩
  have htop_const0 : ∀ (x : S.obj (m + 1)) (t : StdSimplex (m + 1)),
      topMap (x, const0Hom (m + 1)) t = h (Quot.mk (GeomRealRel S) ⟨⟨m + 1, x⟩, t⟩) := by
    intro x t; dsimp only [topMap]; rw [if_pos rfl]; rfl
  have htop_const1 : ∀ (x : S.obj (m + 1)) (t : StdSimplex (m + 1)),
      topMap (x, const1Hom (m + 1)) t = emBasepoint q := by
    intro x t; dsimp only [topMap]
    rw [if_neg (const1Hom_ne_const0Hom (m + 1)), if_pos rfl]; rfl
  have htop_of_deg : ∀ {d₀ : ℕ} (hd₀ : d₀ ≤ m)
      (α : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk d₀)
      (z₀ : T.obj d₀) (t : StdSimplex (m + 1)),
      topMap (T.map α z₀) t = E.fam.map d₀ hd₀ z₀ (SimplexCategory.toTop.map α t) := by
    intro d₀ hd₀ α z₀ t
    have hdeg : ¬ NonDeg T (m + 1) (T.map α z₀) :=
      fun hnd => hnd ⟨d₀, α, z₀, Nat.lt_succ_of_le hd₀, rfl⟩
    dsimp only [topMap]
    by_cases hc0 : (T.map α z₀).2 = const0Hom (m + 1)
    · rw [if_pos hc0]
      obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor α
      have hr' : r' ≤ m := by
        have hc := Fintype.card_le_of_injective ι.toOrderHom hι_inj
        simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
      have hιc0 : ι ≫ z₀.2 = const0Hom r' :=
        comp_eq_const0_of_epi e he_surj (ι ≫ z₀.2) (by rw [← Category.assoc, heι]; exact hc0)
      have hcomp : SimplexCategory.toTop.map α t =
          SimplexCategory.toTop.map ι (SimplexCategory.toTop.map e t) := by
        rw [← heι, SimplexCategory.toTop.map_comp]; rfl
      rw [hcomp, ← E.fam.compat hr' hd₀ ι z₀ (SimplexCategory.toTop.map e t)]
      have hTι : T.map ι z₀ = (S.map ι z₀.1, const0Hom r') := Prod.ext rfl hιc0
      rw [hTι, E.on_const0 hr']
      change h (Quot.mk (GeomRealRel S) ⟨⟨m + 1, S.map α z₀.1⟩, t⟩) = _
      rw [← heι, S.map_comp]
      exact congrArg h (Quot.sound (GeomRealRel.glue e (S.map ι z₀.1) t))
    · rw [if_neg hc0]
      by_cases hc1 : (T.map α z₀).2 = const1Hom (m + 1)
      · rw [if_pos hc1]
        obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor α
        have hr' : r' ≤ m := by
          have hc := Fintype.card_le_of_injective ι.toOrderHom hι_inj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
        have hιc1 : ι ≫ z₀.2 = const1Hom r' :=
          comp_eq_const1_of_epi e he_surj (ι ≫ z₀.2) (by rw [← Category.assoc, heι]; exact hc1)
        have hcomp : SimplexCategory.toTop.map α t =
            SimplexCategory.toTop.map ι (SimplexCategory.toTop.map e t) := by
          rw [← heι, SimplexCategory.toTop.map_comp]; rfl
        rw [hcomp, ← E.fam.compat hr' hd₀ ι z₀ (SimplexCategory.toTop.map e t)]
        have hTι : T.map ι z₀ = (S.map ι z₀.1, const1Hom r') := Prod.ext rfl hιc1
        rw [hTι, E.on_const1 hr']; rfl
      · rw [if_neg hc1, dif_neg hdeg]
        set r := Classical.choose (ez_exists T (T.map α z₀))
        set σ := Classical.choose (Classical.choose_spec (ez_exists T (T.map α z₀)))
        set w := Classical.choose (Classical.choose_spec (Classical.choose_spec (ez_exists T (T.map α z₀))))
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ez_exists T (T.map α z₀))))
        obtain ⟨r₀, σ₀, w₀, hσ₀_surj, _, hw₀_eq⟩ := ez_exists T z₀
        have hr₀ : r₀ ≤ m := by
          have hc := Fintype.card_le_of_surjective σ₀.toOrderHom hσ₀_surj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
        obtain ⟨r', e', ι', he'_surj, hι'_inj, he'ι'⟩ := epi_mono_factor (α ≫ σ₀)
        have hr' : r' ≤ m := by
          have hc := Fintype.card_le_of_injective ι'.toOrderHom hι'_inj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
        obtain ⟨r'', σ'', w'', hσ''_surj, hw''_nd, hw''_eq⟩ := ez_exists T (T.map ι' w₀)
        have hr'' : r'' ≤ m := by
          have hc := Fintype.card_le_of_surjective σ''.toOrderHom hσ''_surj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc; omega
        have heq_ez : T.map σ w = T.map (e' ≫ σ'') w'' := by
          rw [hspec.2.2, T.map_comp, hw''_eq, ← T.map_comp, he'ι', T.map_comp, hw₀_eq]
        obtain ⟨hr_eq, hσ_eq, hw_eq⟩ :=
          ez_unique T σ (e' ≫ σ'') w w'' hspec.1 (hσ''_surj.comp he'_surj) hspec.2.1 hw''_nd heq_ez
        have hval : E.fam.map r (ez_dim_le_of_not_nonDeg hdeg hspec.1 hspec.2.1 hspec.2.2) w
              (SimplexCategory.toTop.map σ t) =
            E.fam.map r'' hr'' w'' (SimplexCategory.toTop.map (e' ≫ σ'') t) := by
          cases hr_eq
          dsimp only at hσ_eq hw_eq
          rw [hσ_eq, hw_eq]
        change E.fam.map r _ w (SimplexCategory.toTop.map σ t) = _
        rw [hval]
        have hc1' : SimplexCategory.toTop.map (e' ≫ σ'') t =
            SimplexCategory.toTop.map σ'' (SimplexCategory.toTop.map e' t) := by
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [hc1', ← E.fam.compat hr' hr'' σ'' w'' (SimplexCategory.toTop.map e' t), hw''_eq,
          E.fam.compat hr' hr₀ ι' w₀ (SimplexCategory.toTop.map e' t)]
        have hc2 : SimplexCategory.toTop.map ι' (SimplexCategory.toTop.map e' t) =
            SimplexCategory.toTop.map σ₀ (SimplexCategory.toTop.map α t) := by
          have h1 : SimplexCategory.toTop.map (e' ≫ ι') t =
              SimplexCategory.toTop.map ι' (SimplexCategory.toTop.map e' t) := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          have h2 : SimplexCategory.toTop.map (α ≫ σ₀) t =
              SimplexCategory.toTop.map σ₀ (SimplexCategory.toTop.map α t) := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          rw [← h1, he'ι', h2]
        rw [hc2, ← E.fam.compat hd₀ hr₀ σ₀ w₀ (SimplexCategory.toTop.map α t), hw₀_eq]
  have htop_comp_le : ∀ {r : ℕ} (hr : r ≤ m)
      (α : SimplexCategory.mk r ⟶ SimplexCategory.mk (m + 1))
      (z : T.obj (m + 1)) (t : StdSimplex r),
      E.fam.map r hr (T.map α z) t = topMap z (SimplexCategory.toTop.map α t) := by
    intro r hr α z t
    dsimp only [topMap]
    by_cases hc0 : z.2 = const0Hom (m + 1)
    · rw [if_pos hc0]
      have hTz : T.map α z = (S.map α z.1, const0Hom r) :=
        Prod.ext rfl (by change α ≫ z.2 = const0Hom r; rw [hc0, comp_const0Hom])
      rw [hTz, E.on_const0 hr]
      change h (Quot.mk (GeomRealRel S) ⟨⟨r, S.map α z.1⟩, t⟩) =
        h (Quot.mk (GeomRealRel S) ⟨⟨m + 1, z.1⟩, SimplexCategory.toTop.map α t⟩)
      exact congrArg h (Quot.sound (GeomRealRel.glue α z.1 t))
    · rw [if_neg hc0]
      by_cases hc1 : z.2 = const1Hom (m + 1)
      · rw [if_pos hc1]
        have hTz : T.map α z = (S.map α z.1, const1Hom r) :=
          Prod.ext rfl (by change α ≫ z.2 = const1Hom r; rw [hc1, comp_const1Hom])
        rw [hTz, E.on_const1 hr]; rfl
      · rw [if_neg hc1]
        by_cases hnd : NonDeg T (m + 1) z
        · rw [dif_pos hnd]
          obtain ⟨i, α', hα'⟩ := factor_through_some_delta hr α
          have hcomp : SimplexCategory.toTop.map α t =
              SimplexCategory.toTop.map (SimplexCategory.δ i) (SimplexCategory.toTop.map α' t) := by
            rw [← hα', SimplexCategory.toTop.map_comp]; rfl
          rw [hcomp]
          have hext := (extendFromBdry m (emBasepoint q) (bdryMap E.fam z)
            (emSpacePiVanish q hq m (by omega) _ _)).2
            ⟨SimplexCategory.toTop.map (SimplexCategory.δ i) (SimplexCategory.toTop.map α' t),
              ⟨i, toTopMap_delta_self i _⟩⟩
          rw [hext, bdryMap_delta E.fam z i (SimplexCategory.toTop.map α' t),
            ← E.fam.compat hr le_rfl α' (T.map (SimplexCategory.δ i) z) t, ← T.map_comp, hα']
        · rw [dif_neg hnd]
          set r_w := Classical.choose (ez_exists T z)
          set σ := Classical.choose (Classical.choose_spec (ez_exists T z))
          set w := Classical.choose (Classical.choose_spec (Classical.choose_spec (ez_exists T z)))
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ez_exists T z)))
          have hr_w : r_w ≤ m := ez_dim_le_of_not_nonDeg hnd hspec.1 hspec.2.1 hspec.2.2
          change E.fam.map r hr (T.map α z) t =
            E.fam.map r_w hr_w w (SimplexCategory.toTop.map σ (SimplexCategory.toTop.map α t))
          have hcomp : SimplexCategory.toTop.map (α ≫ σ) t =
              SimplexCategory.toTop.map σ (SimplexCategory.toTop.map α t) := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          rw [← hcomp, ← E.fam.compat hr hr_w (α ≫ σ) w t, T.map_comp, hspec.2.2]
  let mapFn : ∀ (d : ℕ), d ≤ m + 1 → T.obj d → C(StdSimplex d, emSpace q) := fun d _ z =>
    if hdm : d ≤ m then E.fam.map d hdm z
    else
      have heq : d = m + 1 := by omega
      heq ▸ topMap (heq ▸ z)
  have hmap_le : ∀ (d : ℕ) (hd : d ≤ m) (z : T.obj d),
      mapFn d (Nat.le_succ_of_le hd) z = E.fam.map d hd z := fun d hd z => dif_pos hd
  have hmap_top : ∀ (z : T.obj (m + 1)), mapFn (m + 1) le_rfl z = topMap z := by
    intro z; dsimp only [mapFn]; rw [dif_neg (by omega)]
  refine ⟨⟨⟨mapFn, ?_⟩, ?_, ?_⟩, hmap_le⟩
  · intro r d hr hd α z t
    by_cases hrm : r ≤ m <;> by_cases hdm : d ≤ m
    · rw [hmap_le r hrm, hmap_le d hdm]; exact E.fam.compat hrm hdm α z t
    · have hdeq : d = m + 1 := by omega
      subst hdeq
      rw [hmap_le r hrm, hmap_top]; exact htop_comp_le hrm α z t
    · have hreq : r = m + 1 := by omega
      subst hreq
      rw [hmap_top, hmap_le d hdm]; exact htop_of_deg hdm α z t
    · have hreq : r = m + 1 := by omega
      have hdeq : d = m + 1 := by omega
      subst hreq; subst hdeq
      rw [hmap_top, hmap_top]
      by_cases hinj : Function.Injective α.toOrderHom
      · have hid : α = 𝟙 _ := eq_id_of_injective α hinj
        subst hid
        rw [T.map_id, SimplexCategory.toTop.map_id]; rfl
      · obtain ⟨r', e, ι, he_surj, hι_inj, heι⟩ := epi_mono_factor α
        have hr' : r' ≤ m := by
          by_contra hnot
          have hcard := Fintype.card_le_of_injective ι.toOrderHom hι_inj
          simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
          have heq : r' = m + 1 := by omega
          subst heq
          have hιid : ι = 𝟙 _ := eq_id_of_injective ι hι_inj
          have he_inj : Function.Injective e.toOrderHom :=
            Finite.injective_iff_surjective.mpr he_surj
          exact hinj (by rw [← heι, hιid, Category.comp_id]; exact he_inj)
        have hcomp : SimplexCategory.toTop.map (e ≫ ι) t =
            SimplexCategory.toTop.map ι (SimplexCategory.toTop.map e t) := by
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [← heι, T.map_comp, htop_of_deg hr' e (T.map ι z) t,
          htop_comp_le hr' ι z (SimplexCategory.toTop.map e t), hcomp]
  · intro d hd x t
    dsimp only
    by_cases hdm : d ≤ m
    · rw [hmap_le d hdm]; exact E.on_const0 hdm x t
    · have hdeq : d = m + 1 := by omega
      subst hdeq; rw [hmap_top]; exact htop_const0 x t
  · intro d hd x t
    dsimp only
    by_cases hdm : d ≤ m
    · rw [hmap_le d hdm]; exact E.on_const1 hdm x t
    · have hdeq : d = m + 1 := by omega
      subst hdeq; rw [hmap_top]; exact htop_const1 x t

/-- Main theorem (`M10M_SQFAM_COSET_EXIST_LIFT_NULL_EXT`): every map `|S| → emSpace q` (`q ≥ 1`)
that is constant `emBasepoint q` on `geomRealSkel S q` is nullhomotopic. -/
theorem extendNullAboveQ : EMExtendNullAboveQStatement := by
  intro S q hq h hskel
  let T := simpProd S stdSimpSet1
  let tower : ∀ k : ℕ, CylExtData S q h (q + 1 + k) :=
    Nat.rec (baseExtData S q h hskel) (fun k E => (stepExtData hq (by omega) E).1)
  have hstep_eq : ∀ (k d : ℕ) (hd : d ≤ q + 1 + k) (z : T.obj d),
      (tower (k + 1)).fam.map d (Nat.le_succ_of_le hd) z = (tower k).fam.map d hd z :=
    fun k d hd z => (stepExtData hq (by omega) (tower k)).2 d hd z
  have hagree : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (d : ℕ) (hd₁ : d ≤ q + 1 + k₁) (hd₂ : d ≤ q + 1 + k₂)
      (z : T.obj d), (tower k₂).fam.map d hd₂ z = (tower k₁).fam.map d hd₁ z := by
    intro k₁ k₂ hk
    induction hk with
    | refl => intro d _ _ z; rfl
    | @step k' hk' ih =>
      intro d hd₁ hd₂ z
      have hd' : d ≤ q + 1 + k' := le_trans hd₁ (Nat.add_le_add_left hk' (q + 1))
      exact (hstep_eq k' d hd' z).trans (ih d hd₁ hd' z)
  let rawF : (Σ p : (Σ d : ℕ, T.obj d), StdSimplex p.1) → emSpace q := fun p =>
    (tower p.1.1).fam.map p.1.1 (by omega) p.1.2 p.2
  have hrawF_resp : ∀ a b, GeomRealRel T a b → rawF a = rawF b := by
    intro a b hab
    cases hab with
    | @glue r d α z t =>
      let M := max r d
      have hrM : r ≤ q + 1 + M := by omega
      have hdM : d ≤ q + 1 + M := by omega
      have h1 : (tower r).fam.map r (by omega) (T.map α z) t =
          (tower M).fam.map r hrM (T.map α z) t :=
        (congrArg (fun f : C(StdSimplex r, emSpace q) => f t)
          (hagree (le_max_left r d) r (by omega) hrM (T.map α z))).symm
      have h2 : (tower d).fam.map d (by omega) z (SimplexCategory.toTop.map α t) =
          (tower M).fam.map d hdM z (SimplexCategory.toTop.map α t) :=
        (congrArg (fun f : C(StdSimplex d, emSpace q) => f (SimplexCategory.toTop.map α t))
          (hagree (le_max_right r d) d (by omega) hdM z)).symm
      change (tower r).fam.map r (by omega) (T.map α z) t =
        (tower d).fam.map d (by omega) z (SimplexCategory.toTop.map α t)
      rw [h1, h2]
      exact (tower M).fam.compat hrM hdM α z t
  let F : C(GeomReal T, emSpace q) :=
    ⟨Quot.lift rawF hrawF_resp,
      continuous_quot_lift _ (continuous_sigma fun p =>
        ((tower p.1).fam.map p.1 (by omega) p.2).continuous)⟩
  refine ⟨⟨F.comp (geomRealCyl S), ?_, ?_⟩⟩
  · intro y
    change F (geomRealCyl S (0, y)) = h y
    rw [geomRealCyl_zero]
    refine Quot.inductionOn y fun p => ?_
    rcases p with ⟨⟨d, x⟩, t⟩
    dsimp only [F, rawF, geomRealMap, cylIncl0, ContinuousMap.coe_mk]
    exact (tower d).on_const0 (by omega) x t
  · intro y
    change F (geomRealCyl S (1, y)) = emBasepoint q
    rw [geomRealCyl_one]
    refine Quot.inductionOn y fun p => ?_
    rcases p with ⟨⟨d, x⟩, t⟩
    dsimp only [F, rawF, geomRealMap, cylIncl1, ContinuousMap.coe_mk]
    exact (tower d).on_const1 (by omega) x t

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.Basic
