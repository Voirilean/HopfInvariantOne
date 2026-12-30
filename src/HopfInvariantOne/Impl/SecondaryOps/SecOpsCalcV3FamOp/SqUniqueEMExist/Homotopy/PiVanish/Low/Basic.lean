import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main

/-!
# Vanishing of `[S^m, |emSimpSet n|]` for `1 ≤ m < n`

Reduces `EMSpacePiVanishLowStatement` to three flat child obligations:
1. `geomRealCompactSkel`: compact subsets of `|S|` lie in a finite skeleton `sk S K`;
2. `geomRealCellTop`: open-cell topology and radial puncture retraction on `sk S k`;
3. `sphereSimplexAvoid`: point-avoidance homotopy for boundary-proper maps `U ⊆ S^m → Δ̊^k` (`m < k`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main

private abbrev StdSimplexInt (k : ℕ) : Type :=
  { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }

private def IsDegenerate (S : SimpSet) {k : ℕ} (x : S.obj k) : Prop :=
  ∃ (d : ℕ) (σ : SimplexCategory.mk k ⟶ SimplexCategory.mk d) (y : S.obj d),
    d < k ∧ S.map σ y = x

private noncomputable def geomRealCellMap (S : SimpSet) (k : ℕ) (x : S.obj k) :
    C(StdSimplex k, GeomReal S) :=
  (geomRealUnit S).toFun k x

private def openCell (S : SimpSet) (k : ℕ) (x : S.obj k) : Set (GeomReal S) :=
  Set.range (fun t : StdSimplexInt k => Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩)

private def sk (S : SimpSet) (k : ℕ) : Set (GeomReal S) :=
  { y | ∃ (d : ℕ) (_ : d ≤ k) (x : S.obj d) (t : StdSimplex d),
    Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩ = y }

private def zeroEM (n d : ℕ) : EMCocycle n d :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

private def ptStd0 : StdSimplex 0 :=
  ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩

private def emBase (n : ℕ) : emSpace n :=
  Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨0, zeroEM n 0⟩, ptStd0⟩

private def toZeroHom (d : ℕ) : SimplexCategory.mk d ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private lemma toTopMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

private theorem em_eq_zero_of_lt {n d : ℕ} (hd : d < n) (c : EMCocycle n d) :
    c = zeroEM n d := by
  apply Subtype.ext
  funext α
  apply c.2.1 α
  intro hinj
  have hle : Fintype.card (Fin (n + 1)) ≤ Fintype.card (Fin (d + 1)) :=
    Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin] at hle
  omega

private theorem sk_sub_singleton_emBase {n : ℕ} (hn : 1 ≤ n) {y : emSpace n}
    (hy : y ∈ sk (emSimpSet n) (n - 1)) : y = emBase n := by
  rcases hy with ⟨d, hd, c, t, rfl⟩
  have hdn : d < n := by omega
  have hc : c = (emSimpSet n).map (toZeroHom d) (zeroEM n 0) := by
    rw [em_eq_zero_of_lt hdn c, em_eq_zero_of_lt hdn ((emSimpSet n).map (toZeroHom d) (zeroEM n 0))]
  have ht : SimplexCategory.toTop.map (toZeroHom d) t = ptStd0 := by
    apply Subtype.ext
    funext (i : Fin 1)
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hsum : ∑ j : Fin 1, (SimplexCategory.toTop.map (toZeroHom d) t).1 j = 1 :=
      (SimplexCategory.toTop.map (toZeroHom d) t).2
    simpa [ptStd0] using hsum
  calc
    Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨d, c⟩, t⟩
        = Quot.mk (GeomRealRel (emSimpSet n))
            ⟨⟨d, (emSimpSet n).map (toZeroHom d) (zeroEM n 0)⟩, t⟩ := by rw [hc]
    _ = Quot.mk (GeomRealRel (emSimpSet n))
          ⟨⟨0, zeroEM n 0⟩, SimplexCategory.toTop.map (toZeroHom d) t⟩ :=
        Quot.sound (GeomRealRel.glue (S := emSimpSet n) (toZeroHom d) (zeroEM n 0) t)
    _ = emBase n := by rw [ht]; rfl

private theorem finite_emCocycle (n k : ℕ) : Finite (EMCocycle n k) := by
  have hhom : Finite (SimplexCategory.mk n ⟶ SimplexCategory.mk k) := by
    refine Finite.of_injective (fun α : SimplexCategory.mk n ⟶ SimplexCategory.mk k =>
      (α.toOrderHom : Fin (n + 1) → Fin (k + 1))) ?_
    intro α β h
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  exact Subtype.finite

private theorem exists_face_of_zero {k : ℕ} (t : StdSimplex (k + 1)) (i : Fin (k + 2))
    (hi : t.1 i = 0) :
    ∃ t' : StdSimplex k, SimplexCategory.toTop.map (SimplexCategory.δ i) t' = t := by
  have hsum : ∑ j : Fin (k + 1), t.1 (i.succAbove j) = 1 := by
    have h := Fin.sum_univ_succAbove (fun a : Fin (k + 2) => t.1 a) i
    have ht2 : ∑ a : Fin (k + 2), t.1 a = 1 := t.2
    rw [ht2, hi, zero_add] at h
    exact h.symm
  let t' : StdSimplex k := ⟨fun j => t.1 (i.succAbove j), hsum⟩
  refine ⟨t', ?_⟩
  apply Subtype.ext
  funext (a : Fin (k + 2))
  rw [toTopMap_apply]
  by_cases ha : a = i
  · rw [ha]
    have hemp : Finset.univ.filter (fun j : Fin (k + 1) =>
        (SimplexCategory.δ i).toOrderHom j = i) = ∅ := by
      ext j
      simp [SimplexCategory.δ, Fin.succAbove_ne]
    rw [hemp, Finset.sum_empty, hi]
  · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq ha
    have hsing : Finset.univ.filter (fun j : Fin (k + 1) =>
        (SimplexCategory.δ i).toOrderHom j = i.succAbove j₀) = {j₀} := by
      ext j
      simp [SimplexCategory.δ, Fin.succAbove_right_injective.eq_iff]
    rw [hsing, Finset.sum_singleton]

private theorem mem_sk_decomp (S : SimpSet) {k : ℕ} (hk : 1 ≤ k) {y : GeomReal S}
    (hy : y ∈ sk S k) :
    y ∈ sk S (k - 1) ∨ ∃ x : S.obj k, ¬ IsDegenerate S x ∧ y ∈ openCell S k x := by
  rcases hy with ⟨d, hd, x, t, rfl⟩
  by_cases hlt : d < k
  · exact Or.inl ⟨d, by omega, x, t, rfl⟩
  · have hdk : d = k := by omega
    subst hdk
    by_cases hdeg : IsDegenerate S x
    · rcases hdeg with ⟨d', σ, y', hd', rfl⟩
      refine Or.inl ⟨d', by omega, y', SimplexCategory.toTop.map σ t, ?_⟩
      exact (Quot.sound (GeomRealRel.glue σ y' t)).symm
    · by_cases hint : ∀ i : Fin (d + 1), 0 < t.1 i
      · exact Or.inr ⟨x, hdeg, ⟨t, hint⟩, rfl⟩
      · push_neg at hint
        rcases hint with ⟨i, hi⟩
        have hi0 : t.1 i = 0 := le_antisymm hi (zero_le _)
        obtain ⟨k', rfl⟩ : ∃ k', d = k' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨t', ht'⟩ := exists_face_of_zero t i hi0
        refine Or.inl ⟨k', by omega, S.map (SimplexCategory.δ i) x, t', ?_⟩
        rw [← ht']
        exact Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x t')

private theorem push_off_cell (S : SimpSet) {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (T : Finset (S.obj k)) (x : S.obj k) (hx_nd : ¬ IsDegenerate S x)
    (f : C(Sphere m, GeomReal S))
    (hf : ∀ z : Sphere m,
      f z ∈ sk S (k - 1) ∨ f z ∈ openCell S k x ∨ ∃ y ∈ T, f z ∈ openCell S k y) :
    ∃ f' : C(Sphere m, GeomReal S),
      ContinuousMap.Homotopic f f' ∧
      ∀ z : Sphere m, f' z ∈ sk S (k - 1) ∨ ∃ y ∈ T, f' z ∈ openCell S k y := by
  classical
  have hk : 1 ≤ k := by omega
  have hsk_sub : ∀ z : Sphere m, f z ∈ sk S k := by
    intro z
    rcases hf z with h | h | ⟨y, _, hy⟩
    · rcases h with ⟨d, hd, x', t, ht⟩
      exact ⟨d, by omega, x', t, ht⟩
    · rcases h with ⟨t, ht⟩
      exact ⟨k, le_rfl, x, t.1, ht⟩
    · rcases hy with ⟨t, ht⟩
      exact ⟨k, le_rfl, y, t.1, ht⟩
  obtain ⟨hopen, ⟨e, he⟩, hclosed, hretract⟩ := geomRealCellTop S k hk x hx_nd
  let U : Set (Sphere m) := f ⁻¹' openCell S k x
  have hU_open : IsOpen U := by
    let f_sk : C(Sphere m, sk S k) := ⟨fun z => ⟨f z, hsk_sub z⟩, f.continuous.subtype_mk _⟩
    exact hopen.preimage f_sk.continuous
  let g : C(U, StdSimplexInt k) :=
    { toFun := fun u => e.symm ⟨f u.1, u.2⟩
      continuous_toFun := e.symm.continuous.comp
        ((f.continuous.comp continuous_subtype_val).subtype_mk _) }
  have hg_eq : ∀ u : U, Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, (g u).1⟩ = f u.1 := by
    intro u
    have h1 := he (g u)
    have h2 : (e (g u)).1 = f u.1 := by simp [g]
    exact h1.symm.trans h2
  have hg_prop : ∀ C : Set (StdSimplexInt k), IsCompact C →
      IsClosed { z : Sphere m | ∃ hz : z ∈ U, g ⟨z, hz⟩ ∈ C } := by
    intro C hC
    have hcl := hclosed C hC
    have hset : { z : Sphere m | ∃ hz : z ∈ U, g ⟨z, hz⟩ ∈ C } =
        f ⁻¹' ((fun t : StdSimplexInt k => Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t.1⟩) '' C) := by
      ext z
      constructor
      · rintro ⟨hz, hgz⟩
        exact ⟨g ⟨z, hz⟩, hgz, hg_eq ⟨z, hz⟩⟩
      · rintro ⟨t, htC, htz⟩
        have hzU : z ∈ U := ⟨t, htz⟩
        refine ⟨hzU, ?_⟩
        have hgt : g ⟨z, hzU⟩ = t := by
          apply e.injective
          apply Subtype.ext
          rw [he, he, hg_eq ⟨z, hzU⟩]
          exact htz.symm
        rwa [hgt]
    rw [hset]
    exact hcl.preimage f.continuous
  obtain ⟨p, K, hK_closed, hKU, G, hG0, hGK, hGp⟩ :=
    sphereSimplexAvoid m k hm hmk U hU_open g hg_prop
  let H1Fun : unitInterval × Sphere m → GeomReal S := fun q =>
    if hq : q.2 ∈ U then geomRealCellMap S k x (G (q.1, ⟨q.2, hq⟩)).1 else f q.2
  have hV1_open : IsOpen ((Set.univ : Set unitInterval) ×ˢ U) := isOpen_univ.prod hU_open
  have hV1_cont : ContinuousOn H1Fun ((Set.univ : Set unitInterval) ×ˢ U) := by
    rw [continuousOn_iff_continuous_restrict]
    have hres : ((Set.univ : Set unitInterval) ×ˢ U).restrict H1Fun =
        fun q => geomRealCellMap S k x (G (q.1.1, ⟨q.1.2, q.2.2⟩)).1 := by
      funext q
      simp [Set.restrict, H1Fun, q.2.2]
    rw [hres]
    exact (geomRealCellMap S k x).continuous.comp
      (continuous_subtype_val.comp
        (G.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prod_mk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
  have hH1_cont : Continuous H1Fun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, z⟩
    by_cases hz : z ∈ U
    · exact hV1_cont.continuousAt (hV1_open.mem_nhds ⟨trivial, hz⟩)
    · have hzK : z ∉ K := fun h => hz (hKU h)
      have hnhds : ((Set.univ : Set unitInterval) ×ˢ Kᶜ) ∈ nhds (s, z) :=
        (isOpen_univ.prod hK_closed.isOpen_compl).mem_nhds ⟨trivial, hzK⟩
      refine ContinuousAt.congr (f.continuous.comp continuous_snd).continuousAt ?_
      filter_upwards [hnhds] with q hq
      rcases q with ⟨s', z'⟩
      have hz'K : z' ∉ K := hq.2
      by_cases hz'U : z' ∈ U
      · simp only [H1Fun, hz'U, dite_true, Function.comp_apply]
        rw [hGK s' ⟨z', hz'U⟩ hz'K]
        exact (hg_eq ⟨z', hz'U⟩).symm
      · simp [H1Fun, hz'U]
  let f1 : C(Sphere m, GeomReal S) :=
    ⟨fun z => H1Fun (1, z), hH1_cont.comp (continuous_const.prod_mk continuous_id)⟩
  let H1 : ContinuousMap.Homotopy f f1 :=
    { toFun := H1Fun
      continuous_toFun := hH1_cont
      map_zero_left := fun z => by
        by_cases hz : z ∈ U
        · simp only [H1Fun, hz, dite_true, hG0]
          exact hg_eq ⟨z, hz⟩
        · simp [H1Fun, hz]
      map_one_left := fun _ => rfl }
  have hf1_sk : ∀ z : Sphere m, f1 z ∈ sk S k := by
    intro z
    by_cases hz : z ∈ U
    · simp only [f1, H1Fun, hz, dite_true, ContinuousMap.coe_mk]
      exact ⟨k, le_rfl, x, (G (1, ⟨z, hz⟩)).1, rfl⟩
    · simp only [f1, H1Fun, hz, dite_false, ContinuousMap.coe_mk]
      exact hsk_sub z
  have hf1_ne : ∀ z : Sphere m, f1 z ≠ Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, p.1⟩ := by
    intro z
    by_cases hz : z ∈ U
    · simp only [f1, H1Fun, hz, dite_true, ContinuousMap.coe_mk]
      intro heq_p
      have hsame : G (1, ⟨z, hz⟩) = p := by
        apply e.injective
        apply Subtype.ext
        rw [he, he]
        exact heq_p
      exact hGp ⟨z, hz⟩ hsame
    · simp only [f1, H1Fun, hz, dite_false, ContinuousMap.coe_mk]
      intro heq_p
      exact hz ⟨p, heq_p.symm⟩
  obtain ⟨R, hR0, hRout, hRin⟩ := hretract p
  let f1_punc : C(Sphere m, { y : GeomReal S // y ∈ sk S k ∧ y ≠ Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, p.1⟩ }) :=
    ⟨fun z => ⟨f1 z, hf1_sk z, hf1_ne z⟩, f1.continuous.subtype_mk _⟩
  let H2Fun : unitInterval × Sphere m → GeomReal S := fun q => R (q.1, f1_punc q.2)
  have hH2_cont : Continuous H2Fun :=
    R.continuous.comp (continuous_fst.prod_mk (f1_punc.continuous.comp continuous_snd))
  let f' : C(Sphere m, GeomReal S) :=
    ⟨fun z => R (1, f1_punc z), hH2_cont.comp (continuous_const.prod_mk continuous_id)⟩
  let H2 : ContinuousMap.Homotopy f1 f' :=
    { toFun := H2Fun
      continuous_toFun := hH2_cont
      map_zero_left := fun z => hR0 (f1_punc z)
      map_one_left := fun _ => rfl }
  refine ⟨f', ContinuousMap.Homotopic.trans ⟨H1⟩ ⟨H2⟩, ?_⟩
  intro z
  by_cases hz : z ∈ U
  · have hf1_in : (f1_punc z).1 ∈ openCell S k x := by
      simp only [f1_punc, f1, H1Fun, hz, dite_true, ContinuousMap.coe_mk]
      exact ⟨G (1, ⟨z, hz⟩), rfl⟩
    exact Or.inl (hRin (f1_punc z) hf1_in)
  · have hf1_eq : f1 z = f z := by simp [f1, H1Fun, hz]
    have hf1_out : (f1_punc z).1 ∉ openCell S k x := by
      simpa [f1_punc, hf1_eq] using hz
    have hf'_eq : f' z = f z := by
      calc
        f' z = R (1, f1_punc z) := rfl
        _ = (f1_punc z).1 := hRout 1 (f1_punc z) hf1_out
        _ = f z := hf1_eq
    rw [hf'_eq]
    rcases hf z with h | h | ⟨y, hyT, hy⟩
    · exact Or.inl h
    · exact False.elim (hz h)
    · exact Or.inr ⟨y, hyT, hy⟩

private theorem push_down_one_skel {n m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (f : C(Sphere m, emSpace n)) (hf : Set.range f ⊆ sk (emSimpSet n) k) :
    ∃ f' : C(Sphere m, emSpace n),
      ContinuousMap.Homotopic f f' ∧ Set.range f' ⊆ sk (emSimpSet n) (k - 1) := by
  classical
  have hk : 1 ≤ k := by omega
  haveI : Finite ((emSimpSet n).obj k) := finite_emCocycle n k
  let T0 : Finset ((emSimpSet n).obj k) :=
    (Set.finite_univ.toFinset).filter (fun x => ¬ IsDegenerate (emSimpSet n) x)
  have hinit : ∀ z : Sphere m,
      f z ∈ sk (emSimpSet n) (k - 1) ∨ ∃ y ∈ T0, f z ∈ openCell (emSimpSet n) k y := by
    intro z
    rcases mem_sk_decomp (emSimpSet n) hk (hf ⟨z, rfl⟩) with h | ⟨x, hx_nd, hx_mem⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr trivial, hx_nd⟩, hx_mem⟩
  suffices hgen : ∀ (T : Finset ((emSimpSet n).obj k)),
      (∀ x ∈ T, ¬ IsDegenerate (emSimpSet n) x) →
      ∀ (g : C(Sphere m, emSpace n)),
        (∀ z : Sphere m,
          g z ∈ sk (emSimpSet n) (k - 1) ∨ ∃ y ∈ T, g z ∈ openCell (emSimpSet n) k y) →
        ∃ g' : C(Sphere m, emSpace n),
          ContinuousMap.Homotopic g g' ∧ Set.range g' ⊆ sk (emSimpSet n) (k - 1) by
    exact hgen T0 (fun x hx => (Finset.mem_filter.mp hx).2) f hinit
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ g hg
    refine ⟨g, ContinuousMap.Homotopic.refl g, ?_⟩
    rintro _ ⟨z, rfl⟩
    rcases hg z with h | ⟨y, hy, _⟩
    · exact h
    · exact False.elim (Finset.not_mem_empty y hy)
  | @insert x T hxT ih =>
    intro hnd g hg
    have hx_nd : ¬ IsDegenerate (emSimpSet n) x := hnd x (Finset.mem_insert_self x T)
    have hT_nd : ∀ y ∈ T, ¬ IsDegenerate (emSimpSet n) y :=
      fun y hy => hnd y (Finset.mem_insert_of_mem hy)
    have hg' : ∀ z : Sphere m,
        g z ∈ sk (emSimpSet n) (k - 1) ∨ g z ∈ openCell (emSimpSet n) k x ∨
          ∃ y ∈ T, g z ∈ openCell (emSimpSet n) k y := by
      intro z
      rcases hg z with h | ⟨y, hy, hymem⟩
      · exact Or.inl h
      · rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact Or.inr (Or.inl hymem)
        · exact Or.inr (Or.inr ⟨y, hyT, hymem⟩)
    obtain ⟨g1, hhom1, hg1⟩ := push_off_cell (emSimpSet n) hm hmk T x hx_nd g hg'
    obtain ⟨g2, hhom2, hg2⟩ := ih hT_nd g1 hg1
    exact ⟨g2, hhom1.trans hhom2, hg2⟩

private theorem homotopic_const_emBase {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m < n)
    (f : C(Sphere m, emSpace n)) :
    ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) (emBase n)) := by
  have hcomp : IsCompact (Set.range f) := isCompact_range f.continuous
  obtain ⟨K, hK⟩ := geomRealCompactSkel (emSimpSet n) (Set.range f) hcomp
  have hdesc : ∀ d : ℕ, ∀ (g : C(Sphere m, emSpace n)),
      Set.range g ⊆ sk (emSimpSet n) (n - 1 + d) →
      ∃ g' : C(Sphere m, emSpace n),
        ContinuousMap.Homotopic g g' ∧ Set.range g' ⊆ sk (emSimpSet n) (n - 1) := by
    intro d
    induction d with
    | zero =>
      intro g hg
      exact ⟨g, ContinuousMap.Homotopic.refl g, by simpa using hg⟩
    | succ d ih =>
      intro g hg
      have hmk : m < n - 1 + (d + 1) := by omega
      have hsub_eq : n - 1 + (d + 1) - 1 = n - 1 + d := by omega
      obtain ⟨g1, h1, hg1⟩ := push_down_one_skel hm hmk g hg
      rw [hsub_eq] at hg1
      obtain ⟨g2, h2, hg2⟩ := ih g1 hg1
      exact ⟨g2, h1.trans h2, hg2⟩
  have hf_sk : Set.range f ⊆ sk (emSimpSet n) (n - 1 + K) := by
    intro y hy
    rcases hK hy with ⟨d, hd, x, t, rfl⟩
    exact ⟨d, by omega, x, t, rfl⟩
  obtain ⟨f', hhom, hf'⟩ := hdesc K f hf_sk
  have hf'_eq : f' = ContinuousMap.const (Sphere m) (emBase n) := by
    apply ContinuousMap.ext
    intro z
    exact sk_sub_singleton_emBase hn (hf' ⟨z, rfl⟩)
  rwa [hf'_eq] at hhom

theorem emSpacePiVanishLow : EMSpacePiVanishLowStatement := by
  intro n hn m hm hmn f g
  exact (homotopic_const_emBase hn hm hmn f).trans (homotopic_const_emBase hn hm hmn g).symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Basic
