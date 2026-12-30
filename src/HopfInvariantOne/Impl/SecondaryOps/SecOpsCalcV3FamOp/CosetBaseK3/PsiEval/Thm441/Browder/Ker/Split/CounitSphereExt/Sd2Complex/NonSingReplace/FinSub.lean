import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-!
# Finite Subcomplex Factorization Preserving Non-Degeneracy

Provides `compactSpace_geomReal_of_isFiniteSimpSet` and `compactFactorsThroughFiniteSubSimpSet`:
any continuous map from a compact space `X` into `|S|` factors through a finite simplicial subset
`B ⊆ S` whose inclusion `ι : B → S` is levelwise injective and preserves non-degenerate simplices.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FinSub

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

private noncomputable def ndCell (S : SimpSet) (y : GeomReal S) : Σ d : ℕ, S.obj d :=
  ⟨(normMap S y).dim, (normMap S y).simplex⟩

private lemma transport_sigma_prop {α : Type*} {β : α → Type*} {P : (a : α) → β a → Prop}
    {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (h : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩) (h₁ : P a₁ b₁) : P a₂ b₂ := by
  cases h; exact h₁

private lemma finite_ndCells_of_isCompact (S : SimpSet) (K : Set (GeomReal S)) (hK : IsCompact K) :
    (ndCell S '' K).Finite := by
  classical
  by_contra hinf
  have hinf' : (ndCell S '' K).Infinite := hinf
  let emb := hinf'.natEmbedding
  have hpick : ∀ n : ℕ, ∃ y ∈ K, ndCell S y = (emb n).1 := fun n => (emb n).2
  let seq : ℕ → GeomReal S := fun n => Classical.choose (hpick n)
  have hseq_mem : ∀ n : ℕ, seq n ∈ K := fun n => (Classical.choose_spec (hpick n)).1
  have hseq_cell : ∀ n : ℕ, ndCell S (seq n) = (emb n).1 := fun n => (Classical.choose_spec (hpick n)).2
  have hseq_cell_inj : Function.Injective (fun n => ndCell S (seq n)) := by
    intro a b hab
    dsimp only at hab
    apply emb.injective
    apply Subtype.ext
    rw [← hseq_cell a, ← hseq_cell b, hab]
  have hseq_inj : Function.Injective seq := fun a b hab =>
    hseq_cell_inj (by dsimp only; rw [hab])
  let E : Set (GeomReal S) := Set.range seq
  have hD_closed : ∀ D ⊆ E, IsClosed D := by
    intro D hDE
    rw [isClosed_coinduced, isClosed_sigma_iff]
    rintro ⟨m, x⟩
    let cellMap : StdSimplex m → GeomReal S := fun t => Quot.mk (GeomRealRel S) ⟨⟨m, x⟩, t⟩
    have hcell_cont : Continuous cellMap :=
      ((geomRealUnit S).toFun m x : C(StdSimplex m, GeomReal S)).continuous
    let V : Set (GeomReal S) := D ∩ Set.range cellMap
    have hV_fin : V.Finite := by
      have hV_wit : ∀ y : V, ∃ (r : Fin (m + 1))
          (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m)
          (σ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk (normMap S y.1).dim),
          Function.Surjective σ.toOrderHom ∧
          S.map ι x = S.map σ (normMap S y.1).simplex := by
        rintro ⟨y, -, t, rfl⟩
        obtain ⟨r, ι, t_int, σ, hι_inj, -, -, hσ_surj, hσx, -⟩ :
            IsNDRep S ⟨⟨m, x⟩, t⟩ (normMap S (cellMap t)) :=
          Classical.choose_spec (exists_isNDRep S ⟨⟨m, x⟩, t⟩)
        have hrm : r ≤ m := by
          have hcard := Fintype.card_le_of_injective ι.toOrderHom hι_inj
          simp only [SimplexCategory.len_mk, Fintype.card_fin] at hcard
          omega
        exact ⟨⟨r, Nat.lt_succ_of_le hrm⟩, ι, σ, hσ_surj, hσx⟩
      let idx : V → Σ r : Fin (m + 1), (SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m) :=
        fun y => ⟨Classical.choose (hV_wit y), Classical.choose (Classical.choose_spec (hV_wit y))⟩
      have hidx_inj : Function.Injective idx := by
        intro y₁ y₂ heq
        have h1 : ∃ σ₁ : SimplexCategory.mk (idx y₁).1.1 ⟶ SimplexCategory.mk (normMap S y₁.1).dim,
            Function.Surjective σ₁.toOrderHom ∧
            S.map (idx y₁).2 x = S.map σ₁ (normMap S y₁.1).simplex :=
          Classical.choose_spec (Classical.choose_spec (hV_wit y₁))
        have h2 : ∃ σ₂ : SimplexCategory.mk (idx y₂).1.1 ⟶ SimplexCategory.mk (normMap S y₂.1).dim,
            Function.Surjective σ₂.toOrderHom ∧
            S.map (idx y₂).2 x = S.map σ₂ (normMap S y₂.1).simplex :=
          Classical.choose_spec (Classical.choose_spec (hV_wit y₂))
        have h1' : ∃ σ₁ : SimplexCategory.mk (idx y₂).1.1 ⟶ SimplexCategory.mk (normMap S y₁.1).dim,
            Function.Surjective σ₁.toOrderHom ∧
            S.map (idx y₂).2 x = S.map σ₁ (normMap S y₁.1).simplex :=
          transport_sigma_prop
            (P := fun (r : Fin (m + 1)) (ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m) =>
              ∃ σ₁ : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk (normMap S y₁.1).dim,
                Function.Surjective σ₁.toOrderHom ∧
                S.map ι x = S.map σ₁ (normMap S y₁.1).simplex)
            heq h1
        rcases h1' with ⟨σ₁, hσ₁, hx₁⟩
        rcases h2 with ⟨σ₂, hσ₂, hx₂⟩
        have hcell_eq : ndCell S y₁.1 = ndCell S y₂.1 := by
          have hheq : S.map σ₁ (normMap S y₁.1).simplex = S.map σ₂ (normMap S y₂.1).simplex :=
            hx₁.symm.trans hx₂
          obtain ⟨hd, -, hsimp⟩ := eilenberg_zilber_unique σ₁ σ₂ hσ₁ hσ₂
            (normMap S y₁.1).simplex (normMap S y₂.1).simplex
            (normMap S y₁.1).nondeg (normMap S y₂.1).nondeg hheq
          unfold ndCell
          exact Sigma.ext hd (by rw [← hsimp]; exact (eqRec_heq hd _).symm)
        obtain ⟨n₁, hn₁⟩ := hDE y₁.2.1
        obtain ⟨n₂, hn₂⟩ := hDE y₂.2.1
        have hn : n₁ = n₂ := hseq_cell_inj (by dsimp only; rw [hn₁, hn₂, hcell_eq])
        apply Subtype.ext
        rw [← hn₁, ← hn₂, hn]
      haveI : ∀ r : Fin (m + 1), Finite (SimplexCategory.mk r.1 ⟶ SimplexCategory.mk m) :=
        fun r => finite_simplexHom_high r.1 m
      haveI : Finite V := Finite.of_injective idx hidx_inj
      exact Set.toFinite V
    have hpre : cellMap ⁻¹' D = ⋃ y ∈ V, cellMap ⁻¹' {y} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro ht
        exact ⟨cellMap t, ⟨ht, ⟨t, rfl⟩⟩, rfl⟩
      · rintro ⟨y, ⟨hyD, -⟩, hty⟩
        rw [hty]; exact hyD
    change IsClosed (cellMap ⁻¹' D)
    rw [hpre]
    exact hV_fin.isClosed_biUnion fun y _ => isClosed_singleton.preimage hcell_cont
  have hE_closed : IsClosed E := hD_closed E Set.Subset.rfl
  have hE_sub : E ⊆ K := by
    rintro _ ⟨n, rfl⟩; exact hseq_mem n
  have hE_comp : IsCompact E := hK.of_isClosed_subset hE_closed hE_sub
  let U : ℕ → Set (GeomReal S) := fun n => (E \ {seq n})ᶜ
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    (hD_closed (E \ {seq n}) Set.diff_subset).isOpen_compl
  have hU_cov : E ⊆ ⋃ n, U n := by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, fun h => h.2 rfl⟩
  obtain ⟨t, ht⟩ := hE_comp.elim_finite_subcover U hU_open hU_cov
  let m : ℕ := t.sup id + 1
  have hm_not : m ∉ t := by
    intro hm
    have hle : m ≤ t.sup id := Finset.le_sup (f := id) hm
    omega
  have hm_mem : seq m ∈ ⋃ n ∈ t, U n := ht ⟨m, rfl⟩
  simp only [Set.mem_iUnion, exists_prop] at hm_mem
  rcases hm_mem with ⟨n, hnt, hmn⟩
  have hseq_eq : seq m = seq n := by
    by_contra hne
    exact hmn ⟨⟨m, rfl⟩, hne⟩
  exact hm_not (hseq_inj hseq_eq ▸ hnt)

private def genSimpSet (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d)) : SimpSet where
  obj k := { y : S.obj k // ∃ p ∈ F, ∃ α : SimplexCategory.mk k ⟶ SimplexCategory.mk p.1,
    S.map α p.2 = y }
  map {m n} β y :=
    ⟨S.map β y.1, by
      rcases y.2 with ⟨p, hp, α, hα⟩
      exact ⟨p, hp, β ≫ α, by rw [S.map_comp, hα]⟩⟩
  map_id y := Subtype.ext (S.map_id y.1)
  map_comp β γ y := Subtype.ext (S.map_comp β γ y.1)

private def genSimpIncl (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d)) :
    SimpMap (genSimpSet S F) S where
  toFun _ y := y.1
  naturality _ _ := rfl

private lemma isFiniteSimpSet_genSimpSet (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d)) :
    IsFiniteSimpSet (genSimpSet S F) := by
  refine ⟨fun d => ?_, F.sup (fun p => p.1), fun d hd x => ?_⟩
  · haveI : ∀ p : F, Finite (SimplexCategory.mk d ⟶ SimplexCategory.mk p.1.1) :=
      fun p => finite_simplexHom_high d p.1.1
    let ψ : (Σ p : F, (SimplexCategory.mk d ⟶ SimplexCategory.mk p.1.1)) →
        (genSimpSet S F).obj d :=
      fun ⟨p, α⟩ => ⟨S.map α p.1.2, p.1, p.2, α, rfl⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨y, p, hp, α, rfl⟩
      exact ⟨⟨⟨p, hp⟩, α⟩, rfl⟩
    exact Finite.of_surjective ψ hψ
  · rcases x.2 with ⟨p, hp, α, hα⟩
    have hp_le : p.1 ≤ F.sup (fun q => q.1) := Finset.le_sup (f := fun q => q.1) hp
    let pA : (genSimpSet S F).obj p.1 := ⟨p.2, p, hp, 𝟙 _, S.map_id p.2⟩
    exact ⟨p.1, by omega, α, pA, Subtype.ext hα⟩

private lemma nondeg_genSimpIncl (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d))
    {d : ℕ} (a : (genSimpSet S F).obj d) (ha : ¬ IsDegenerate (genSimpSet S F) a) :
    ¬ IsDegenerate S ((genSimpIncl S F).toFun d a) := by
  rintro ⟨m, σ, y, hmd, hσy⟩
  change S.map σ y = a.1 at hσy
  obtain ⟨r, τ, κ, hrm, hτ_surj, -, hfac⟩ := epi_mono_factor σ
  obtain ⟨s, hs, -⟩ := exists_section_through τ hτ_surj 0
  let z : (genSimpSet S F).obj r := (genSimpSet S F).map s a
  have hz : z.1 = S.map κ y := by
    change S.map s a.1 = S.map κ y
    rw [← hσy, ← S.map_comp, ← hfac, ← Category.assoc, hs, Category.id_comp]
  have hτz : (genSimpSet S F).map τ z = a := by
    apply Subtype.ext
    change S.map τ z.1 = a.1
    rw [hz, ← S.map_comp, hfac, hσy]
  exact ha ⟨r, τ, z, by omega, hτz⟩

private lemma nondegSimp_genSimpIncl (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d))
    {d : ℕ} (a : (genSimpSet S F).obj d) (ha : ¬ IsDegenerateSimp (genSimpSet S F) a) :
    ¬ IsDegenerateSimp S ((genSimpIncl S F).toFun d a) := by
  have ha' : ¬ IsDegenerate (genSimpSet S F) a := by
    rintro ⟨m, σ, y, hmd, hσy⟩
    exact ha ⟨m, hmd, σ, y, hσy⟩
  have hS := nondeg_genSimpIncl S F a ha'
  rintro ⟨m, hmd, σ, y, hσy⟩
  exact hS ⟨m, σ, y, hmd, hσy⟩

private lemma normMap_geomRealMap_genSimpIncl (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d))
    (z : GeomReal (genSimpSet S F)) :
    normMap S (geomRealMap (genSimpIncl S F) z) =
      ⟨(normMap (genSimpSet S F) z).dim,
       (genSimpIncl S F).toFun _ (normMap (genSimpSet S F) z).simplex,
       nondeg_genSimpIncl S F _ (normMap (genSimpSet S F) z).nondeg,
       (normMap (genSimpSet S F) z).pt,
       (normMap (genSimpSet S F) z).pos⟩ := by
  set p := normMap (genSimpSet S F) z
  have hz : geomRealMap (genSimpIncl S F) z =
      Quot.mk (GeomRealRel S) ⟨⟨p.dim, (genSimpIncl S F).toFun p.dim p.simplex⟩, p.pt⟩ := by
    conv_lhs => rw [← mk_normMap (genSimpSet S F) z]
    rfl
  rw [hz]
  let pS : NDPoint S :=
    ⟨p.dim, (genSimpIncl S F).toFun p.dim p.simplex,
     nondeg_genSimpIncl S F p.simplex p.nondeg, p.pt, p.pos⟩
  have htoTop_id : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk p.dim)) p.pt = p.pt := by
    rw [SimplexCategory.toTop.map_id]; rfl
  have hrep : IsNDRep S ⟨⟨p.dim, (genSimpIncl S F).toFun p.dim p.simplex⟩, p.pt⟩ pS :=
    ⟨p.dim, 𝟙 _, p.pt, 𝟙 _, Function.injective_id, p.pos, htoTop_id,
      Function.surjective_id, rfl, htoTop_id⟩
  exact isNDRep_unique (Classical.choose_spec (exists_isNDRep S _)) hrep

private lemma injective_geomRealMap_genSimpIncl (S : SimpSet) (F : Finset (Σ d : ℕ, S.obj d)) :
    Function.Injective (geomRealMap (genSimpIncl S F)) := by
  intro z₁ z₂ h
  have hn := congrArg (normMap S) h
  rw [normMap_geomRealMap_genSimpIncl, normMap_geomRealMap_genSimpIncl] at hn
  generalize hp₁ : normMap (genSimpSet S F) z₁ = p₁ at hn
  generalize hp₂ : normMap (genSimpSet S F) z₂ = p₂ at hn
  have hp : p₁ = p₂ := by
    cases p₁ with | mk d₁ x₁ hnd₁ t₁ hpos₁ =>
    cases p₂ with | mk d₂ x₂ hnd₂ t₂ hpos₂ =>
    simp only [NDPoint.mk.injEq] at hn
    rcases hn with ⟨rfl, hx, ht⟩
    have hx' : x₁ = x₂ := Subtype.ext (eq_of_heq hx)
    have ht' : t₁ = t₂ := eq_of_heq ht
    subst hx' ht'
    rfl
  rw [← mk_normMap (genSimpSet S F) z₁, ← mk_normMap (genSimpSet S F) z₂, hp₁, hp₂, hp]

theorem compactSpace_geomReal_of_isFiniteSimpSet (A : SimpSet) (hA : IsFiniteSimpSet A) :
    CompactSpace (GeomReal A) := by
  rcases hA with ⟨hfin, N, hN⟩
  have hsk : skSet A N = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, mem_skSet_iff]
    by_contra hgt
    have hgt' : N < (normMap A y).dim := Nat.lt_of_not_le hgt
    obtain ⟨m, hmd, α, x, hα⟩ := hN (normMap A y).dim hgt' (normMap A y).simplex
    exact (normMap A y).nondeg ⟨m, α, x, hmd, hα⟩
  haveI : CompactSpace (skSet A N) := compactSpace_skSet A hfin N
  constructor
  have huniv : (Set.univ : Set (GeomReal A)) = Subtype.val '' (Set.univ : Set (skSet A N)) := by
    ext y
    simp only [Set.mem_univ, Set.mem_image, true_and, Subtype.exists, exists_and_right,
      exists_eq_right, true_iff]
    rw [hsk]; exact ⟨y, trivial, rfl⟩
  rw [huniv]
  exact isCompact_univ.image continuous_subtype_val

theorem compactFactorsThroughFiniteSubSimpSet {S : SimpSet} {X : Type}
    [TopologicalSpace X] [CompactSpace X] (g : C(X, GeomReal S)) :
    ∃ (B : SimpSet) (_ : IsFiniteSimpSet B) (ι : SimpMap B S) (gB : C(X, GeomReal B)),
      (∀ {d : ℕ} (x : B.obj d), ¬ IsDegenerateSimp B x → ¬ IsDegenerateSimp S (ι.toFun d x)) ∧
      (∀ {d : ℕ}, Function.Injective (ι.toFun d)) ∧
      (geomRealMap ι).comp gB = g := by
  classical
  let K : Set (GeomReal S) := Set.range g
  have hfin : (ndCell S '' K).Finite :=
    finite_ndCells_of_isCompact S K (isCompact_range g.continuous)
  let F : Finset (Σ d : ℕ, S.obj d) := hfin.toFinset
  let B : SimpSet := genSimpSet S F
  let ι : SimpMap B S := genSimpIncl S F
  have hB_fin : IsFiniteSimpSet B := isFiniteSimpSet_genSimpSet S F
  haveI : CompactSpace (GeomReal B) := compactSpace_geomReal_of_isFiniteSimpSet B hB_fin
  have hinj : Function.Injective (geomRealMap ι) := injective_geomRealMap_genSimpIncl S F
  have hclosed : IsClosedMap (geomRealMap ι) := (geomRealMap ι).continuous.isClosedMap
  have hmem_range : ∀ x : X, ∃ z : GeomReal B, geomRealMap ι z = g x := by
    intro x
    set p := normMap S (g x)
    have hpF : (⟨p.dim, p.simplex⟩ : Σ d : ℕ, S.obj d) ∈ F :=
      hfin.mem_toFinset.mpr ⟨g x, ⟨x, rfl⟩, rfl⟩
    let b : B.obj p.dim := ⟨p.simplex, ⟨p.dim, p.simplex⟩, hpF, 𝟙 _, S.map_id p.simplex⟩
    refine ⟨Quot.mk (GeomRealRel B) ⟨⟨p.dim, b⟩, p.pt⟩, ?_⟩
    change Quot.mk (GeomRealRel S) ⟨⟨p.dim, p.simplex⟩, p.pt⟩ = g x
    exact mk_normMap S (g x)
  let gB_fun : X → GeomReal B := fun x => Classical.choose (hmem_range x)
  have hgB_eq : ∀ x : X, geomRealMap ι (gB_fun x) = g x :=
    fun x => Classical.choose_spec (hmem_range x)
  have hgB_cont : Continuous gB_fun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : gB_fun ⁻¹' C = g ⁻¹' ((geomRealMap ι) '' C) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨gB_fun x, hx, hgB_eq x⟩
      · rintro ⟨z, hzC, hzg⟩
        have heq : z = gB_fun x := hinj (hzg.trans (hgB_eq x).symm)
        rwa [← heq]
    rw [hpre]
    exact (hclosed C hC).preimage g.continuous
  refine ⟨B, hB_fin, ι, ⟨gB_fun, hgB_cont⟩,
    fun x hx => nondegSimp_genSimpIncl S F x hx,
    fun {_} _ _ h => Subtype.ext h, ?_⟩
  ext x
  exact hgB_eq x

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FinSub
