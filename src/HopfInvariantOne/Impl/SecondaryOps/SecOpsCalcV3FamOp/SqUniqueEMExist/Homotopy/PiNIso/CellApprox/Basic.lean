import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.SkelPush

/-!
# Cellular Approximation for `S^n → |emSimpSet n|`

Proves `emSpacePiNCellApprox : EMSpacePiNCellApproxStatement`:
1. Classifies `EMCocycle n n` (`zeroEMCocycle n n` and `oneEMSimplex n`) and shows
   `oneEMSimplex n` is non-degenerate.
2. Shows `emFundSphereMap n hn : Sphere n → sk (emSimpSet n) n` is a homeomorphism
   using `geomRealCellTop` and `NormalForm`.
3. Pushes any `f : C(Sphere n, emSpace n)` into `sk (emSimpSet n) n` via `push_into_n_skel`
   and factors the resulting map through `emFundSphereMap n hn`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox

private lemma emCocycle_eq_zero_of_lt {n d : ℕ} (hd : d < n) (c : EMCocycle n d) :
    c = zeroEMCocycle n d := by
  apply Subtype.ext; funext α; apply c.2.1 α; intro hinj
  have hle := Fintype.card_le_of_injective α.toOrderHom hinj
  simp only [Fintype.card_fin] at hle
  change n + 1 ≤ d + 1 at hle; omega

private lemma simplexHom_eq_id_of_injective {n : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk n)
    (hinj : Function.Injective α.toOrderHom) :
    α = 𝟙 (SimplexCategory.mk n) := by
  have hstrict : StrictMono α.toOrderHom := α.toOrderHom.monotone.strictMono_of_injective hinj
  have hge : ∀ k : ℕ, ∀ (j : Fin (n + 1)), j.1 = k → k ≤ (α.toOrderHom j).1 := by
    intro k; induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ k ih =>
      intro j hj
      let j' : Fin (n + 1) := ⟨k, by omega⟩
      have hst : (α.toOrderHom j').1 < (α.toOrderHom j).1 := hstrict (show j' < j by show k < j.1; omega)
      have hk := ih j' rfl
      omega
  have hle : ∀ k : ℕ, ∀ (j : Fin (n + 1)), n - j.1 = k → (α.toOrderHom j).1 ≤ j.1 := by
    intro k; induction k with
    | zero =>
      intro j hj
      have hj_eq : j.1 = n := by omega
      have hlt : (α.toOrderHom j).1 < n + 1 := (α.toOrderHom j).isLt
      omega
    | succ k ih =>
      intro j hj
      let j' : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      have hst : (α.toOrderHom j).1 < (α.toOrderHom j').1 := hstrict (show j < j' by show j.1 < j.1 + 1; omega)
      have hk : (α.toOrderHom j').1 ≤ j.1 + 1 := ih j' (by dsimp [j']; omega)
      omega
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact Fin.ext (le_antisymm (hle (n - i.1) i rfl) (hge i.1 i rfl))

private lemma emCocycle_n_cases (n : ℕ) (c : EMCocycle n n) :
    c = zeroEMCocycle n n ∨ c = oneEMSimplex n := by
  classical
  have hval : c.1 (𝟙 (SimplexCategory.mk n)) = 0 ∨ c.1 (𝟙 (SimplexCategory.mk n)) = 1 := by
    generalize c.1 (𝟙 (SimplexCategory.mk n)) = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hval with h0 | h1
  · left; apply Subtype.ext; funext α
    by_cases hinj : Function.Injective α.toOrderHom
    · rw [simplexHom_eq_id_of_injective α hinj, h0]; rfl
    · exact c.2.1 α hinj
  · right; apply Subtype.ext; funext α
    change c.1 α = if α = 𝟙 (SimplexCategory.mk n) then (1 : ZMod 2) else 0
    by_cases hα : α = 𝟙 (SimplexCategory.mk n)
    · rw [hα, if_pos rfl, h1]
    · rw [if_neg hα]; exact c.2.1 α (fun hinj => hα (simplexHom_eq_id_of_injective α hinj))

private lemma oneEMSimplex_not_degenerate (n : ℕ) :
    ¬ CellApprox.IsDegenerate (emSimpSet n) (oneEMSimplex n) := by
  rintro ⟨d, σ, y, hdn, heq⟩
  rw [emCocycle_eq_zero_of_lt hdn y] at heq
  have h0 : (emSimpSet n).map σ (zeroEMCocycle n d) = zeroEMCocycle n n :=
    Subtype.ext (funext fun _ => rfl)
  rw [h0] at heq
  have h1 := congrArg (fun c : EMCocycle n n => c.1 (𝟙 (SimplexCategory.mk n))) heq
  dsimp only at h1
  rw [oneEMSimplex_id] at h1
  exact zero_ne_one (h1 : (0 : ZMod 2) = 1)

private lemma normMap_mk_nondeg (S : SimpSet) {d : ℕ} (x : S.obj d)
    (hx : ¬ SimplexFactor.IsDegenerate S x) (t : StdSimplex d)
    (ht : ∀ i : Fin (d + 1), 0 < t.1 i) :
    normMap S (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = ⟨d, x, hx, t, ht⟩ :=
  isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨d, x⟩, t⟩))
    ⟨d, 𝟙 _, t, 𝟙 _, Function.injective_id, ht, by rw [CategoryTheory.Functor.map_id]; rfl,
      Function.surjective_id, rfl, by rw [CategoryTheory.Functor.map_id]; rfl⟩

private lemma emFundSphereMap_apply_simplex (n : ℕ) (hn : 1 ≤ n) (t : StdSimplex n) :
    emFundSphereMap n hn (stdSimplexToSphere n t) = emSimplexMap (oneEMSimplex n) t :=
  congrArg (fun g : C(StdSimplex n, emSpace n) => g t)
    (emFundSphereMap_comp_stdSimplexToSphere n hn)

private lemma emFundSphereMap_south (n : ℕ) (hn : 1 ≤ n) :
    emFundSphereMap n hn (sphereSouth n) = emBasepoint n := by
  have hbd : stdSimplexVertex0 n ∈ stdSimplexBoundary n :=
    ⟨Fin.last n, by simp [stdSimplexVertex0, Fin.ext_iff, show n ≠ 0 by omega]⟩
  rw [← stdSimplexToSphere_boundary n _ hbd, emFundSphereMap_apply_simplex]
  exact geomRealUnit_oneEMSimplex_boundary n hn _ hbd

private lemma emFundSphereMap_mem_sk (n : ℕ) (hn : 1 ≤ n) (y : Sphere n) :
    emFundSphereMap n hn y ∈ sk (emSimpSet n) n := by
  obtain ⟨t, rfl⟩ := stdSimplexToSphere_surjective n hn y
  rw [emFundSphereMap_apply_simplex]
  exact ⟨n, le_rfl, oneEMSimplex n, t, rfl⟩

private lemma emFundSphereMap_surj_sk (n : ℕ) (hn : 1 ≤ n) {y : emSpace n}
    (hy : y ∈ sk (emSimpSet n) n) :
    ∃ z : Sphere n, emFundSphereMap n hn z = y := by
  rcases hy with ⟨d, hd, c, t, rfl⟩
  by_cases hdn : d < n
  · rw [emCocycle_eq_zero_of_lt hdn c]
    exact ⟨sphereSouth n, (emFundSphereMap_south n hn).trans (geomRealUnit_zeroEMCocycle n d t).symm⟩
  · have hdeq : d = n := by omega
    subst hdeq
    rcases emCocycle_n_cases d c with rfl | rfl
    · exact ⟨sphereSouth d, (emFundSphereMap_south d hn).trans (geomRealUnit_zeroEMCocycle d d t).symm⟩
    · exact ⟨stdSimplexToSphere d t, emFundSphereMap_apply_simplex d hn t⟩

private lemma emFundSphereMap_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (emFundSphereMap n hn) := by
  intro y₁ y₂ heq
  obtain ⟨t₁, rfl⟩ := stdSimplexToSphere_surjective n hn y₁
  obtain ⟨t₂, rfl⟩ := stdSimplexToSphere_surjective n hn y₂
  rw [emFundSphereMap_apply_simplex, emFundSphereMap_apply_simplex] at heq
  have hnd_nf : ¬ SimplexFactor.IsDegenerate (emSimpSet n) (oneEMSimplex n) := by
    rintro ⟨d, σ, y, hdn, hy⟩; exact oneEMSimplex_not_degenerate n ⟨d, σ, y, hdn, hy⟩
  have hdim0 : (normMap (emSimpSet n) (emBasepoint n)).dim ≤ 0 :=
    normMap_dim_le_of_mk (emSimpSet n) 0 (zeroEMCocycle n 0) (stdSimplexVertex0 0)
  by_cases hb1 : t₁ ∈ stdSimplexBoundary n
  · by_cases hb2 : t₂ ∈ stdSimplexBoundary n
    · rw [stdSimplexToSphere_boundary n t₁ hb1, stdSimplexToSphere_boundary n t₂ hb2]
    · exfalso
      have hpos2 : ∀ i : Fin (n + 1), 0 < t₂.1 i := fun i => by
        by_contra hle; push_neg at hle; exact hb2 ⟨i, le_antisymm hle (zero_le _)⟩
      rw [geomRealUnit_oneEMSimplex_boundary n hn t₁ hb1] at heq
      have hd2 : (normMap (emSimpSet n) (emSimplexMap (oneEMSimplex n) t₂)).dim = n := by
        change (normMap (emSimpSet n) (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, oneEMSimplex n⟩, t₂⟩)).dim = n
        rw [normMap_mk_nondeg (emSimpSet n) (oneEMSimplex n) hnd_nf t₂ hpos2]
      rw [heq] at hdim0; omega
  · by_cases hb2 : t₂ ∈ stdSimplexBoundary n
    · exfalso
      have hpos1 : ∀ i : Fin (n + 1), 0 < t₁.1 i := fun i => by
        by_contra hle; push_neg at hle; exact hb1 ⟨i, le_antisymm hle (zero_le _)⟩
      rw [geomRealUnit_oneEMSimplex_boundary n hn t₂ hb2] at heq
      have hd1 : (normMap (emSimpSet n) (emSimplexMap (oneEMSimplex n) t₁)).dim = n := by
        change (normMap (emSimpSet n) (Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, oneEMSimplex n⟩, t₁⟩)).dim = n
        rw [normMap_mk_nondeg (emSimpSet n) (oneEMSimplex n) hnd_nf t₁ hpos1]
      rw [← heq] at hdim0; omega
    · have hpos1 : ∀ i : Fin (n + 1), 0 < t₁.1 i := fun i => by
        by_contra hle; push_neg at hle; exact hb1 ⟨i, le_antisymm hle (zero_le _)⟩
      have hpos2 : ∀ i : Fin (n + 1), 0 < t₂.1 i := fun i => by
        by_contra hle; push_neg at hle; exact hb2 ⟨i, le_antisymm hle (zero_le _)⟩
      have hnm1 := normMap_mk_nondeg (emSimpSet n) (oneEMSimplex n) hnd_nf t₁ hpos1
      have hnm2 := normMap_mk_nondeg (emSimpSet n) (oneEMSimplex n) hnd_nf t₂ hpos2
      have hnm : (⟨n, oneEMSimplex n, hnd_nf, t₁, hpos1⟩ : NDPoint (emSimpSet n)) =
          ⟨n, oneEMSimplex n, hnd_nf, t₂, hpos2⟩ := by
        rw [← hnm1, ← hnm2]; exact congrArg (normMap (emSimpSet n)) heq
      cases hnm; rfl

private lemma isClosedMap_emFundSphereToSk (n : ℕ) (hn : 1 ≤ n) :
    IsClosedMap (fun z : Sphere n => (⟨emFundSphereMap n hn z, emFundSphereMap_mem_sk n hn z⟩ :
      ↥(sk (emSimpSet n) n))) := by
  let toSk : Sphere n → ↥(sk (emSimpSet n) n) :=
    fun z => ⟨emFundSphereMap n hn z, emFundSphereMap_mem_sk n hn z⟩
  obtain ⟨hopen, ⟨e, he⟩, hclosed, _⟩ :=
    geomRealCellTop (emSimpSet n) n hn (oneEMSimplex n) (oneEMSimplex_not_degenerate n)
  intro C hC
  by_cases hs : sphereSouth n ∈ C
  · let U' : Set (StdSimplexInt n) :=
      (fun t : StdSimplexInt n => stdSimplexToSphere n t.1) ⁻¹' Cᶜ
    have heU'_open : IsOpen (e '' U') :=
      e.isOpenMap _ (hC.isOpen_compl.preimage ((stdSimplexToSphere n).continuous.comp continuous_subtype_val))
    let incl : ↥(openCell (emSimpSet n) n (oneEMSimplex n)) → ↥(sk (emSimpSet n) n) :=
      fun p => ⟨p.1, by rcases p.2 with ⟨t, ht⟩; exact ⟨n, le_rfl, oneEMSimplex n, t.1, ht⟩⟩
    have hOpenSub : IsOpen (Set.range incl) := by
      have hr : Set.range incl = { y : ↥(sk (emSimpSet n) n) |
          y.1 ∈ openCell (emSimpSet n) n (oneEMSimplex n) } := by
        ext y; exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩
      rw [hr]; exact hopen
    have hincl_emb : Topology.IsOpenEmbedding incl := by
      refine ⟨⟨?_, fun p₁ p₂ h => Subtype.ext (congrArg (Subtype.val : ↥(sk (emSimpSet n) n) → emSpace n) h)⟩, hOpenSub⟩
      rw [Topology.isInducing_iff]
      change TopologicalSpace.induced Subtype.val _ = TopologicalSpace.induced incl (TopologicalSpace.induced Subtype.val _)
      rw [induced_compose]
      rfl
    have hcompl : (toSk '' C)ᶜ = incl '' (e '' U') := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_image]
      constructor
      · intro hy
        obtain ⟨z, hz⟩ := emFundSphereMap_surj_sk n hn y.2
        have hzy : toSk z = y := Subtype.ext hz
        have hzC : z ∉ C := fun h => hy ⟨z, h, hzy⟩
        have hz_ne : z ≠ sphereSouth n := fun h => hzC (h ▸ hs)
        obtain ⟨t, rfl⟩ := stdSimplexToSphere_surjective n hn z
        have ht_pos : ∀ i : Fin (n + 1), 0 < t.1 i := fun i => by
          by_contra hle; push_neg at hle
          exact hz_ne (stdSimplexToSphere_boundary n t ⟨i, le_antisymm hle (zero_le _)⟩)
        refine ⟨e ⟨t, ht_pos⟩, ⟨⟨t, ht_pos⟩, hzC, rfl⟩, Subtype.ext ?_⟩
        change (e ⟨t, ht_pos⟩).1 = y.1
        rw [he ⟨t, ht_pos⟩, ← hz]
        exact (emFundSphereMap_apply_simplex n hn t).symm
      · rintro ⟨_, ⟨t, htU', rfl⟩, hty⟩ ⟨z, hzC, hzy⟩
        have hsame : emFundSphereMap n hn z = emFundSphereMap n hn (stdSimplexToSphere n t.1) := by
          calc emFundSphereMap n hn z = y.1 := congrArg Subtype.val hzy
            _ = (e t).1 := (congrArg Subtype.val hty).symm
            _ = Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, oneEMSimplex n⟩, t.1⟩ := he t
            _ = emFundSphereMap n hn (stdSimplexToSphere n t.1) :=
              (emFundSphereMap_apply_simplex n hn t.1).symm
        have hzeq := emFundSphereMap_injective n hn hsame
        rw [hzeq] at hzC
        exact htU' hzC
    rw [← isOpen_compl_iff, hcompl]
    exact hincl_emb.isOpenMap _ heU'_open
  · haveI : CompactSpace (StdSimplex n) := compactSpace_stdSimplex n
    let C' : Set (StdSimplexInt n) :=
      (fun t : StdSimplexInt n => stdSimplexToSphere n t.1) ⁻¹' C
    have hC'_comp : IsCompact C' := by
      have hval_cl : IsClosed ((Subtype.val : StdSimplexInt n → StdSimplex n) '' C') := by
        have heq : (Subtype.val : StdSimplexInt n → StdSimplex n) '' C' =
            (stdSimplexToSphere n) ⁻¹' C := by
          ext t; simp only [Set.mem_image, Set.mem_preimage, C']
          constructor
          · rintro ⟨⟨t', _⟩, htC, rfl⟩; exact htC
          · intro htC
            have ht_pos : ∀ i : Fin (n + 1), 0 < t.1 i := fun i => by
              by_contra hle; push_neg at hle
              exact hs (stdSimplexToSphere_boundary n t ⟨i, le_antisymm hle (zero_le _)⟩ ▸ htC)
            exact ⟨⟨t, ht_pos⟩, htC, rfl⟩
        rw [heq]; exact hC.preimage (stdSimplexToSphere n).continuous
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hval_cl.isCompact
    have hcl_amb := hclosed C' hC'_comp
    have hset : toSk '' C = (Subtype.val : ↥(sk (emSimpSet n) n) → emSpace n) ⁻¹'
        ((fun t : StdSimplexInt n => Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨n, oneEMSimplex n⟩, t.1⟩) '' C') := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hzC, rfl⟩
        have hz_ne : z ≠ sphereSouth n := fun h => hs (h ▸ hzC)
        obtain ⟨t, rfl⟩ := stdSimplexToSphere_surjective n hn z
        have ht_pos : ∀ i : Fin (n + 1), 0 < t.1 i := fun i => by
          by_contra hle; push_neg at hle
          exact hz_ne (stdSimplexToSphere_boundary n t ⟨i, le_antisymm hle (zero_le _)⟩)
        exact ⟨⟨t, ht_pos⟩, hzC, (emFundSphereMap_apply_simplex n hn t).symm⟩
      · rintro ⟨t, htC, hty⟩
        exact ⟨stdSimplexToSphere n t.1, htC, Subtype.ext ((emFundSphereMap_apply_simplex n hn t.1).trans hty)⟩
    rw [hset]
    exact hcl_amb.preimage continuous_subtype_val

/-- Cellular approximation for `S^n → |emSimpSet n|` (`n ≥ 1`): every continuous map
factors up to homotopy through `emFundSphereMap n hn`. -/
theorem emSpacePiNCellApprox : EMSpacePiNCellApproxStatement := by
  intro n hn f
  obtain ⟨f', hhom, hf'⟩ := push_into_n_skel hn f
  let toSk : Sphere n → ↥(sk (emSimpSet n) n) :=
    fun z => ⟨emFundSphereMap n hn z, emFundSphereMap_mem_sk n hn z⟩
  have hbij : Function.Bijective toSk :=
    ⟨fun z₁ z₂ h => emFundSphereMap_injective n hn (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => let ⟨z, hz⟩ := emFundSphereMap_surj_sk n hn hy; ⟨z, Subtype.ext hz⟩⟩
  let eqv : Sphere n ≃ ↥(sk (emSimpSet n) n) := Equiv.ofBijective toSk hbij
  have hinv_cont : Continuous eqv.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : eqv.symm ⁻¹' C = toSk '' C := by
      ext y
      exact ⟨fun hy => ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩,
        fun ⟨z, hzC, hzy⟩ => by
          have : eqv.symm y = z := eqv.symm_apply_eq.mpr hzy.symm
          rwa [Set.mem_preimage, this]⟩
    rw [hpre]
    exact isClosedMap_emFundSphereToSk n hn C hC
  let f'_sk : C(Sphere n, ↥(sk (emSimpSet n) n)) :=
    ⟨fun z => ⟨f' z, hf' ⟨z, rfl⟩⟩, f'.continuous.subtype_mk _⟩
  let φ : C(Sphere n, Sphere n) := ⟨fun z => eqv.symm (f'_sk z), hinv_cont.comp f'_sk.continuous⟩
  have hfac : (emFundSphereMap n hn).comp φ = f' := by
    apply ContinuousMap.ext; intro z
    exact congrArg Subtype.val (eqv.apply_symm_apply (f'_sk z))
  exact ⟨φ, hfac ▸ hhom⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic
