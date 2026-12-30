import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.FatRealBasic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.BoundaryGlue
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt

/-!
# Homotopy Extension Properties for `FatReal`, `∂Δ^k ↪ Δ^k`, and Coproducts

Proves:
1. `fatReal_hep_of_sub`: any levelwise injective `SimpMap A B` induces a cofibration `FatReal A → FatReal B`.
2. `geomReal_hep_bdry`: `geomRealMap (bdryIncl k) : |∂Δ^k| → |Δ^k|` has the HEP.
3. `hasHEP_sigma` and `isHtpyEquiv_sigma`: preservation of HEP and homotopy equivalences under
   discrete disjoint unions (`Sigma`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.HomotopyExt

lemma delta_inj {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (SimplexCategory.δ i).toOrderHom :=
  fun _ _ h => Fin.succAbove_right_injective (p := i) h

lemma le_of_inj_hom {a b : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (hα : Function.Injective α.toOrderHom) : a ≤ b := by
  have hc := Fintype.card_le_of_injective α.toOrderHom hα
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at hc; omega

lemma inj_self_eq_id {m : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk m)
    (hα : Function.Injective α.toOrderHom) : α = 𝟙 (SimplexCategory.mk m) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact strictMono_fin_eq_id (α.toOrderHom.monotone.strictMono_of_injective hα) i

lemma factor_through_delta_of_not_surj {r n : ℕ}
    (α : SimplexCategory.mk r ⟶ SimplexCategory.mk (n + 1))
    (hns : ¬ Function.Surjective α.toOrderHom) :
    ∃ (i : Fin (n + 2)) (α' : SimplexCategory.mk r ⟶ SimplexCategory.mk n),
      α' ≫ SimplexCategory.δ i = α := by
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨i, hi⟩ := hns
  let f : Fin (r + 1) → Fin (n + 1) := fun a => Classical.choose (Fin.exists_succAbove_eq (hi a))
  have hf_spec : ∀ a, i.succAbove (f a) = α.toOrderHom a := fun a =>
    Classical.choose_spec (Fin.exists_succAbove_eq (hi a))
  have hf_mono : Monotone f := fun a b hab =>
    (Fin.succAbove_le_succAbove_iff (p := i)).mp (by rw [hf_spec a, hf_spec b]; exact α.toOrderHom.monotone hab)
  refine ⟨i, SimplexCategory.Hom.mk ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; exact hf_spec a

private def fatRealCharMap (B : SimpSet) (d : ℕ) (x : B.obj d) : C(StdSimplex d, FatReal B) where
  toFun t := Quot.mk (FatRealRel B) ⟨⟨d, x⟩, t⟩
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun p : (Σ m : ℕ, B.obj m) => StdSimplex p.1))

private structure FatSkelHtpy {A B : SimpSet} (ι : SimpMap A B)
    {Z : Type} [TopologicalSpace Z] (f : C(FatReal B, Z)) (H : C(unitInterval × FatReal A, Z)) (n : ℕ) where
  F : ∀ (d : ℕ), d ≤ n → B.obj d → C(unitInterval × StdSimplex d, Z)
  F_zero : ∀ d (hd : d ≤ n) x t, F d hd x (0, t) = f (Quot.mk (FatRealRel B) ⟨⟨d, x⟩, t⟩)
  F_sub : ∀ d (hd : d ≤ n) (a : A.obj d) r t,
    F d hd (ι.toFun d a) (r, t) = H (r, Quot.mk (FatRealRel A) ⟨⟨d, a⟩, t⟩)
  F_compat : ∀ {m d : ℕ} (hm : m ≤ n) (hd : d ≤ n)
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk d), Function.Injective α.toOrderHom →
    ∀ (x : B.obj d) r t, F d hd x (r, SimplexCategory.toTop.map α t) = F m hm (B.map α x) (r, t)

private noncomputable def fatSkelStep {A B : SimpSet} (ι : SimpMap A B)
    (hι : ∀ n, Function.Injective (ι.toFun n))
    {Z : Type} [TopologicalSpace Z] {f : C(FatReal B, Z)} {H : C(unitInterval × FatReal A, Z)}
    (hH0 : ∀ a, H (0, a) = f (fatRealMap ι a))
    {n : ℕ} (st : FatSkelHtpy ι f H n) :
    { st' : FatSkelHtpy ι f H (n + 1) //
      ∀ d (hd : d ≤ n) x, st'.F d (Nat.le_succ_of_le hd) x = st.F d hd x } := by
  classical
  let horn : (x : B.obj (n + 1)) →
      { K : C(unitInterval × StdSimplex (n + 1), Z) //
        (∀ t, K (0, t) = f (Quot.mk (FatRealRel B) ⟨⟨n + 1, x⟩, t⟩)) ∧
        (∀ (i : Fin (n + 2)) r u,
          K (r, faceMap i u) = st.F n le_rfl (B.map (SimplexCategory.δ i) x) (r, u)) } := fun x =>
    let s0 : SingSimplex Z (n + 1) := f.comp (fatRealCharMap B (n + 1) x)
    let H_face : Fin (n + 2) → C(unitInterval × StdSimplex n, Z) :=
      fun i => st.F n le_rfl (B.map (SimplexCategory.δ i) x)
    have h0 : ∀ i u, H_face i (0, u) = s0 (faceMap i u) := fun i u => by
      dsimp only [H_face, s0, fatRealCharMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [st.F_zero n le_rfl (B.map (SimplexCategory.δ i) x) u]
      exact congrArg f (Quot.sound (FatRealRel.glue (SimplexCategory.δ i) (delta_inj i) x u))
    have hcompat : ∀ (i j : Fin (n + 2)) (s : unitInterval) (t : StdSimplex (n + 1))
        (hi : (t.1 i : ℝ) = 0) (hj : (t.1 j : ℝ) = 0),
        H_face i (s, faceUnmap i ⟨t, hi⟩) = H_face j (s, faceUnmap j ⟨t, hj⟩) := by
      intro i j s t hi hj
      exact face_overlap_of_compat (fun k u => H_face k (s, u)) (by
        intro r hr a b hab u; subst hr
        set b' : Fin (r + 2) := b.pred (by intro h; rw [h] at hab; exact Nat.not_lt_zero _ hab)
        set a' : Fin (r + 2) := a.castPred (by intro h; rw [h] at hab; exact not_lt.mpr (Fin.le_last b) hab)
        have hcomp_δ : SimplexCategory.δ b' ≫ SimplexCategory.δ a =
            SimplexCategory.δ a' ≫ SimplexCategory.δ b := by
          ext c; change (a.succAbove (b'.succAbove c)).1 = (b.succAbove (a'.succAbove c)).1
          have hab' : a.1 < b.1 := hab
          have hb'v : b'.1 = b.1 - 1 := Fin.coe_pred _ _
          have ha'v : a'.1 = a.1 := Fin.coe_castPred _ _
          simp only [Fin.succAbove, Fin.lt_iff_val_lt_val]
          split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
        dsimp only [H_face]
        change st.F (r + 1) le_rfl (B.map (SimplexCategory.δ a) x) (s, SimplexCategory.toTop.map (SimplexCategory.δ b') u) =
          st.F (r + 1) le_rfl (B.map (SimplexCategory.δ b) x) (s, SimplexCategory.toTop.map (SimplexCategory.δ a') u)
        rw [st.F_compat (Nat.le_succ r) le_rfl (SimplexCategory.δ b') (delta_inj b') _ s u,
            st.F_compat (Nat.le_succ r) le_rfl (SimplexCategory.δ a') (delta_inj a') _ s u,
            ← B.map_comp, ← B.map_comp, hcomp_δ]) i j t hi hj
    let gH := glueHorn s0 H_face h0 hcompat
    let K := gH.1.comp (ContinuousMap.prodMk
      ((ContinuousMap.mk (simplexBallHomeo n) (simplexBallHomeo n).continuous).comp ContinuousMap.snd)
      ContinuousMap.fst)
    ⟨K, gH.2.1, fun i r u => gH.2.2 i r u⟩
  let F_top : B.obj (n + 1) → C(unitInterval × StdSimplex (n + 1), Z) := fun x =>
    if hx : ∃ a : A.obj (n + 1), ι.toFun (n + 1) a = x then
      H.comp (ContinuousMap.prodMk ContinuousMap.fst
        ((fatRealCharMap A (n + 1) (Classical.choose hx)).comp ContinuousMap.snd))
    else (horn x).1
  let F' : ∀ d, d ≤ n + 1 → B.obj d → C(unitInterval × StdSimplex d, Z) := fun d hd x =>
    if hdn : d ≤ n then st.F d hdn x
    else by
      have heq : d = n + 1 := by omega
      exact heq ▸ F_top (heq ▸ x)
  have hF'_le : ∀ d (hd : d ≤ n) x, F' d (Nat.le_succ_of_le hd) x = st.F d hd x := fun d hd x => by
    simp only [F', dif_pos hd]
  have hF'_top : ∀ x, F' (n + 1) le_rfl x = F_top x := fun x => by
    simp only [F', dif_neg (Nat.not_succ_le_self n)]
  have hF_top_sub : ∀ (a : A.obj (n + 1)) r t,
      F_top (ι.toFun (n + 1) a) (r, t) = H (r, Quot.mk (FatRealRel A) ⟨⟨n + 1, a⟩, t⟩) := by
    intro a r t
    have hx : ∃ a' : A.obj (n + 1), ι.toFun (n + 1) a' = ι.toFun (n + 1) a := ⟨a, rfl⟩
    simp only [F_top, dif_pos hx]
    change H (r, Quot.mk (FatRealRel A) ⟨⟨n + 1, Classical.choose hx⟩, t⟩) = _
    rw [hι (n + 1) (Classical.choose_spec hx)]
  have hF_top_zero : ∀ x t, F_top x (0, t) = f (Quot.mk (FatRealRel B) ⟨⟨n + 1, x⟩, t⟩) := by
    intro x t
    by_cases hx : ∃ a : A.obj (n + 1), ι.toFun (n + 1) a = x
    · obtain ⟨a, rfl⟩ := hx; rw [hF_top_sub a 0 t, hH0]; rfl
    · simp only [F_top, dif_neg hx]; exact (horn x).2.1 t
  refine ⟨⟨F', ?_, ?_, ?_⟩, hF'_le⟩
  · intro d hd x t
    by_cases hdn : d ≤ n
    · rw [hF'_le d hdn x]; exact st.F_zero d hdn x t
    · have heq : d = n + 1 := by omega
      subst heq; rw [hF'_top]; exact hF_top_zero x t
  · intro d hd a r t
    by_cases hdn : d ≤ n
    · rw [hF'_le d hdn]; exact st.F_sub d hdn a r t
    · have heq : d = n + 1 := by omega
      subst heq; rw [hF'_top]; exact hF_top_sub a r t
  · intro m d hm hd α hα x r t
    have hmd : m ≤ d := le_of_inj_hom α hα
    by_cases hdn : d ≤ n
    · have hmn : m ≤ n := le_trans hmd hdn
      rw [hF'_le d hdn, hF'_le m hmn]; exact st.F_compat hmn hdn α hα x r t
    · have hdeq : d = n + 1 := by omega
      subst hdeq
      by_cases hmn : m ≤ n
      · rw [hF'_top, hF'_le m hmn]
        by_cases hx : ∃ a : A.obj (n + 1), ι.toFun (n + 1) a = x
        · obtain ⟨a, rfl⟩ := hx
          rw [hF_top_sub a r (SimplexCategory.toTop.map α t), ← ι.naturality α a, st.F_sub m hmn]
          exact congrArg (fun z => H (r, z)) (Quot.sound (FatRealRel.glue α hα a t)).symm
        · simp only [F_top, dif_neg hx]
          have hns : ¬ Function.Surjective α.toOrderHom := fun hsurj => by
            have hc := Fintype.card_le_of_surjective α.toOrderHom hsurj
            simp only [SimplexCategory.len_mk, Fintype.card_fin] at hc; omega
          obtain ⟨i, α', hfac⟩ := factor_through_delta_of_not_surj α hns
          have hα' : Function.Injective α'.toOrderHom := fun u v huv => hα (by
            rw [← hfac]
            exact congrArg (SimplexCategory.δ i).toOrderHom huv)
          rw [← hfac, CategoryTheory.Functor.map_comp]
          change (horn x).1 (r, faceMap i (SimplexCategory.toTop.map α' t)) = _
          rw [(horn x).2.2 i r (SimplexCategory.toTop.map α' t),
              st.F_compat hmn le_rfl α' hα' (B.map (SimplexCategory.δ i) x) r t, ← B.map_comp]
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        have hαid : α = 𝟙 (SimplexCategory.mk (n + 1)) := inj_self_eq_id α hα
        subst hαid; rw [CategoryTheory.Functor.map_id, B.map_id]; rfl

/-- Any levelwise injective `SimpMap A B` induces a cofibration `FatReal A → FatReal B`. -/
theorem fatReal_hep_of_sub {A B : SimpSet} (ι : SimpMap A B)
    (hι : ∀ n, Function.Injective (ι.toFun n)) : HasHEP (fatRealMap ι) := by
  classical
  intro Z _ f H h0
  let F0 : B.obj 0 → C(unitInterval × StdSimplex 0, Z) := fun x =>
    if hx : ∃ a : A.obj 0, ι.toFun 0 a = x then
      H.comp (ContinuousMap.prodMk ContinuousMap.fst
        ((fatRealCharMap A 0 (Classical.choose hx)).comp ContinuousMap.snd))
    else f.comp ((fatRealCharMap B 0 x).comp ContinuousMap.snd)
  let st0 : FatSkelHtpy ι f H 0 := {
    F := fun d hd x =>
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
      hd0 ▸ F0 (hd0 ▸ x)
    F_zero := fun d hd x t => by
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd; subst hd0
      change F0 x (0, t) = _
      by_cases hx : ∃ a : A.obj 0, ι.toFun 0 a = x
      · obtain ⟨a, rfl⟩ := hx
        have hx' : ∃ a' : A.obj 0, ι.toFun 0 a' = ι.toFun 0 a := ⟨a, rfl⟩
        simp only [F0, dif_pos hx']
        change H (0, Quot.mk (FatRealRel A) ⟨⟨0, Classical.choose hx'⟩, t⟩) = _
        rw [hι 0 (Classical.choose_spec hx'), h0]; rfl
      · simp only [F0, dif_neg hx]; rfl
    F_sub := fun d hd a r t => by
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd; subst hd0
      have hx : ∃ a' : A.obj 0, ι.toFun 0 a' = ι.toFun 0 a := ⟨a, rfl⟩
      change F0 (ι.toFun 0 a) (r, t) = _
      simp only [F0, dif_pos hx]
      change H (r, Quot.mk (FatRealRel A) ⟨⟨0, Classical.choose hx⟩, t⟩) = _
      rw [hι 0 (Classical.choose_spec hx)]
    F_compat := fun {m d} hm hd α hα x r t => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
      subst hm0; subst hd0
      have hαid : α = 𝟙 (SimplexCategory.mk 0) := inj_self_eq_id α hα
      subst hαid; rw [CategoryTheory.Functor.map_id, B.map_id]; rfl }
  let tower : ∀ n : ℕ, FatSkelHtpy ι f H n := Nat.rec st0 (fun _ st => (fatSkelStep ι hι h0 st).1)
  have hagree : ∀ {m n : ℕ} (hmn : m ≤ n), ∀ d (hd : d ≤ m) x,
      (tower n).F d (le_trans hd hmn) x = (tower m).F d hd x := by
    intro m n hmn
    induction hmn with
    | refl => intro d hd x; rfl
    | @step k hmk ih =>
      intro d hd x
      exact ((fatSkelStep ι hι h0 (tower k)).2 d (le_trans hd hmk) x).trans (ih d hd x)
  let F_all : ∀ d (x : B.obj d), C(unitInterval × StdSimplex d, Z) :=
    fun d x => (tower d).F d le_rfl x
  have hF_eq : ∀ n d (hd : d ≤ n) x, (tower n).F d hd x = F_all d x :=
    fun n d hd x => hagree hd d le_rfl x
  let H'_fun : unitInterval × FatReal B → Z := fun p =>
    Quot.lift (fun q : (Σ s : (Σ d : ℕ, B.obj d), StdSimplex s.1) => F_all q.1.1 q.1.2 (p.1, q.2))
      (by
        intro a b hab; cases hab with
        | @glue m d α hα x t =>
          dsimp only
          let N := max m d
          rw [← hF_eq N d (le_max_right m d) x, ← hF_eq N m (le_max_left m d) (B.map α x)]
          exact ((tower N).F_compat (le_max_left m d) (le_max_right m d) α hα x p.1 t).symm) p.2
  have hH'_cont : Continuous H'_fun := by
    apply continuous_of_id_prod_quot
    let e := (Homeomorph.prodComm unitInterval
      (Σ s : (Σ d : ℕ, B.obj d), StdSimplex s.1)).trans Homeomorph.sigmaProdDistrib
    let g : (Σ s : (Σ d : ℕ, B.obj d), StdSimplex s.1 × unitInterval) → Z :=
      fun q => F_all q.1.1 q.1.2 (q.2.2, q.2.1)
    have hg : Continuous g := continuous_sigma_iff.mpr fun s =>
      (F_all s.1 s.2).continuous.comp (continuous_snd.prod_mk continuous_fst)
    have heq : (fun p : unitInterval × (Σ s : (Σ d : ℕ, B.obj d), StdSimplex s.1) =>
        H'_fun (p.1, Quot.mk (FatRealRel B) p.2)) = g ∘ e := by ext ⟨r, ⟨s, t⟩⟩; rfl
    rw [heq]; exact hg.comp e.continuous
  refine ⟨⟨H'_fun, hH'_cont⟩, fun z => ?_, fun r a => ?_⟩
  · obtain ⟨⟨⟨d, x⟩, t⟩, rfl⟩ := Quot.exists_rep z
    exact (tower d).F_zero d le_rfl x t
  · obtain ⟨⟨⟨d, a'⟩, t⟩, rfl⟩ := Quot.exists_rep a
    simp only [fatRealMap, ContinuousMap.coe_mk]
    exact (tower d).F_sub d le_rfl a' r t

/-- `geomRealMap (bdryIncl k) : |∂Δ^k| → |Δ^k|` has the HEP. -/
theorem geomReal_hep_bdry (k : ℕ) : HasHEP (geomRealMap (bdryIncl k)) := by
  intro Z _ f H h0
  cases k with
  | zero =>
    refine ⟨f.comp ContinuousMap.snd, fun _ => rfl, fun r a => ?_⟩
    obtain ⟨⟨⟨d, ⟨α, hns⟩⟩, t⟩, rfl⟩ := Quot.exists_rep a
    exfalso; apply hns; intro y
    exact ⟨0, Fin.eq_zero (α.toOrderHom 0) ▸ (Fin.eq_zero y).symm⟩
  | succ m =>
    have hns_le : ∀ {d : ℕ}, d ≤ m → ∀ α : (stdSimpSet (m + 1)).obj d,
        ¬ Function.Surjective α.toOrderHom := by
      intro d hd α hsurj
      have hc := Fintype.card_le_of_surjective α.toOrderHom hsurj
      simp only [SimplexCategory.len_mk, Fintype.card_fin] at hc; omega
    let H_le : ∀ d, d ≤ m → (stdSimpSet (m + 1)).obj d → C(unitInterval × StdSimplex d, Z) :=
      fun d hd α => H.comp (ContinuousMap.prodMk ContinuousMap.fst
        ((geomRealCharMap (bdrySimpSet (m + 1)) d ⟨α, hns_le hd α⟩).comp ContinuousMap.snd))
    obtain ⟨H', hH'_0, hH'_le⟩ := geomReal_homotopy_extend m f H_le
      (fun d hd α t => h0 (Quot.mk (GeomRealRel (bdrySimpSet (m + 1))) ⟨⟨d, ⟨α, hns_le hd α⟩⟩, t⟩))
      (fun {a b} ha hb β α r t => congrArg (fun z => H (r, z))
        (Quot.sound (GeomRealRel.glue (S := bdrySimpSet (m + 1)) β ⟨α, hns_le hb α⟩ t)).symm)
    refine ⟨H', hH'_0, fun r a => ?_⟩
    obtain ⟨⟨⟨d, ⟨α, hns⟩⟩, t⟩, rfl⟩ := Quot.exists_rep a
    obtain ⟨i, α', hfac⟩ := factor_through_delta_of_not_surj α hns
    have hδ_ns : ¬ Function.Surjective (SimplexCategory.δ i).toOrderHom := hns_le le_rfl (SimplexCategory.δ i)
    have hrel_b : Quot.mk (GeomRealRel (bdrySimpSet (m + 1))) ⟨⟨d, ⟨α, hns⟩⟩, t⟩ =
        Quot.mk (GeomRealRel (bdrySimpSet (m + 1)))
          ⟨⟨m, ⟨SimplexCategory.δ i, hδ_ns⟩⟩, SimplexCategory.toTop.map α' t⟩ := by
      have h := Quot.sound (GeomRealRel.glue (S := bdrySimpSet (m + 1)) α' ⟨SimplexCategory.δ i, hδ_ns⟩ t)
      have heq : (bdrySimpSet (m + 1)).map α' ⟨SimplexCategory.δ i, hδ_ns⟩ = ⟨α, hns⟩ := Subtype.ext hfac
      rw [heq] at h; exact h
    rw [hrel_b]
    change H' (r, Quot.mk (GeomRealRel (stdSimpSet (m + 1)))
      ⟨⟨m, SimplexCategory.δ i⟩, SimplexCategory.toTop.map α' t⟩) = _
    exact hH'_le m le_rfl (SimplexCategory.δ i) r (SimplexCategory.toTop.map α' t)

/-- Coproduct map on discrete disjoint unions `Sigma`. -/
def sigmaMap {I : Type} {X Y : I → Type} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, C(X i, Y i)) : C(Σ i, X i, Σ i, Y i) where
  toFun p := ⟨p.1, f p.1 p.2⟩
  continuous_toFun := continuous_sigma_iff.mpr fun i =>
    (continuous_sigmaMk (i := i)).comp (f i).continuous

lemma hasHEP_sigma {I : Type} {X Y : I → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, C(X i, Y i)) (hf : ∀ i, HasHEP (f i)) : HasHEP (sigmaMap f) := by
  classical
  intro Z _ g H h0
  have hex : ∀ i, ∃ H' : C(unitInterval × Y i, Z),
      (∀ y, H' (0, y) = g ⟨i, y⟩) ∧ (∀ r x, H' (r, f i x) = H (r, ⟨i, x⟩)) := fun i =>
    hf i Z (g.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)
      (H.comp (ContinuousMap.prodMk ContinuousMap.fst
        ((⟨Sigma.mk i, continuous_sigmaMk⟩ : C(X i, Σ j, X j)).comp ContinuousMap.snd)))
      (fun x => h0 ⟨i, x⟩)
  let Hi : ∀ i, C(unitInterval × Y i, Z) := fun i => Classical.choose (hex i)
  let e := (Homeomorph.prodComm unitInterval (Σ i, Y i)).trans Homeomorph.sigmaProdDistrib
  let H'_fun : unitInterval × (Σ i, Y i) → Z := fun p => Hi p.2.1 (p.1, p.2.2)
  have hH'_cont : Continuous H'_fun := by
    let ψ : (Σ i, Y i × unitInterval) → Z := fun q => Hi q.1 (q.2.2, q.2.1)
    have hψ : Continuous ψ := continuous_sigma_iff.mpr fun i =>
      (Hi i).continuous.comp (continuous_snd.prod_mk continuous_fst)
    exact hψ.comp e.continuous
  refine ⟨⟨H'_fun, hH'_cont⟩, fun ⟨i, y⟩ => (Classical.choose_spec (hex i)).1 y,
    fun r ⟨i, x⟩ => (Classical.choose_spec (hex i)).2 r x⟩

lemma isHtpyEquiv_sigma {I : Type} {X Y : I → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, C(X i, Y i)) (hf : ∀ i, IsHtpyEquiv (f i)) : IsHtpyEquiv (sigmaMap f) := by
  classical
  let g : ∀ i, C(Y i, X i) := fun i => Classical.choose (hf i)
  have hg : ∀ i, Nonempty (((g i).comp (f i)).Homotopy (ContinuousMap.id (X i))) ∧
      Nonempty (((f i).comp (g i)).Homotopy (ContinuousMap.id (Y i))) :=
    fun i => Classical.choose_spec (hf i)
  let HL : ∀ i, ((g i).comp (f i)).Homotopy (ContinuousMap.id (X i)) := fun i => Classical.choice (hg i).1
  let HR : ∀ i, ((f i).comp (g i)).Homotopy (ContinuousMap.id (Y i)) := fun i => Classical.choice (hg i).2
  refine ⟨sigmaMap g, ⟨{
    toContinuousMap := ⟨fun p => ⟨p.2.1, HL p.2.1 (p.1, p.2.2)⟩, by
      let e := (Homeomorph.prodComm unitInterval (Σ i, X i)).trans Homeomorph.sigmaProdDistrib
      let ψ : (Σ i, X i × unitInterval) → (Σ i, X i) := fun q => ⟨q.1, HL q.1 (q.2.2, q.2.1)⟩
      have hψ : Continuous ψ := continuous_sigma_iff.mpr fun i =>
        (continuous_sigmaMk (i := i)).comp ((HL i).continuous.comp (continuous_snd.prod_mk continuous_fst))
      exact hψ.comp e.continuous⟩
    map_zero_left := fun ⟨i, x⟩ => Sigma.ext rfl (heq_of_eq ((HL i).map_zero_left x))
    map_one_left := fun ⟨i, x⟩ => Sigma.ext rfl (heq_of_eq ((HL i).map_one_left x)) }⟩, ⟨{
    toContinuousMap := ⟨fun p => ⟨p.2.1, HR p.2.1 (p.1, p.2.2)⟩, by
      let e := (Homeomorph.prodComm unitInterval (Σ i, Y i)).trans Homeomorph.sigmaProdDistrib
      let ψ : (Σ i, Y i × unitInterval) → (Σ i, Y i) := fun q => ⟨q.1, HR q.1 (q.2.2, q.2.1)⟩
      have hψ : Continuous ψ := continuous_sigma_iff.mpr fun i =>
        (continuous_sigmaMk (i := i)).comp ((HR i).continuous.comp (continuous_snd.prod_mk continuous_fst))
      exact hψ.comp e.continuous⟩
    map_zero_left := fun ⟨i, y⟩ => Sigma.ext rfl (heq_of_eq ((HR i).map_zero_left y))
    map_one_left := fun ⟨i, y⟩ => Sigma.ext rfl (heq_of_eq ((HR i).map_one_left y)) }⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection
