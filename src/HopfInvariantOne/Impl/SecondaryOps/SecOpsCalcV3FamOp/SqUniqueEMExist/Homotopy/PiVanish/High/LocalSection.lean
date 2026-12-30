import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-!
# Local Continuous Sections of `|pathProj n|` over Finite Skeleta

Proves by induction on the skeleton dimension `K` that every point of `skSet (emSimpSet (n + 1)) K`
admits an open neighborhood in `skSet (emSimpSet (n + 1)) K` with a continuous local section of
`geomRealMap (pathProj n)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.LocalSection

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

private lemma isQuotientMap_skQuot (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) (M : ℕ) :
    Topology.IsQuotientMap (skQuot S M) := by
  haveI := compactSpace_skPre S hfin M
  exact (continuous_skQuot S M).isClosedMap.isQuotientMap (continuous_skQuot S M) (surjective_skQuot S M)

/-- A boundary point of `Δ^{K+1}` maps into the `K`-skeleton. -/
private lemma mk_mem_skSet_of_mem_boundary (S : SimpSet) (K : ℕ) (σ : S.obj (K + 1))
    (t : StdSimplex (K + 1)) (ht : t ∈ simpBoundary (K + 1)) :
    Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, t⟩ ∈ skSet S K := by
  rcases ht with ⟨i, hi⟩
  refine ⟨K, le_rfl, S.map (SimplexCategory.δ i) σ, dropCoord i t hi, ?_⟩
  conv_rhs => rw [← toTopMap_delta_dropCoord i t hi]
  exact Quot.sound (GeomRealRel.glue (S := S) (SimplexCategory.δ i) σ (dropCoord i t hi))

/-- A degenerate `(K+1)`-simplex maps entirely into the `K`-skeleton. -/
private lemma mk_mem_skSet_of_isDegenerate (S : SimpSet) (K : ℕ) (σ : S.obj (K + 1))
    (hdeg : IsDegenerate S σ) (t : StdSimplex (K + 1)) :
    Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, t⟩ ∈ skSet S K := by
  rcases hdeg with ⟨d, α, y, hlt, hα⟩
  refine ⟨d, Nat.le_of_lt_succ hlt, y, SimplexCategory.toTop.map α t, ?_⟩
  rw [← hα]
  exact (Quot.sound (GeomRealRel.glue (S := S) α y t)).symm

private lemma toTopMap_id' {q : ℕ} (w : StdSimplex q) :
    SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk q)) w = w := by
  rw [SimplexCategory.toTop.map_id]; rfl

/-- Normal form of a non-degenerate `(K+1)`-simplex at an interior point. -/
private lemma normMap_nondeg_interior (S : SimpSet) (K : ℕ) (σ : S.obj (K + 1))
    (hnd : ¬ IsDegenerate S σ) (t : StdSimplex (K + 1)) (ht : t ∉ simpBoundary (K + 1)) :
    normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, t⟩) =
    ⟨K + 1, σ, hnd, t, fun i => lt_of_le_of_ne (zero_le _) (Ne.symm fun h0 => ht ⟨i, h0⟩)⟩ := by
  have hint : ∀ i, 0 < t.1 i := fun i => lt_of_le_of_ne (zero_le _) (Ne.symm fun h0 => ht ⟨i, h0⟩)
  let p : NDPoint S := ⟨K + 1, σ, hnd, t, hint⟩
  have hrep : IsNDRep S ⟨⟨K + 1, σ⟩, t⟩ p :=
    ⟨K + 1, 𝟙 _, t, 𝟙 _, fun _ _ h => h, hint, toTopMap_id' t, fun i => ⟨i, rfl⟩,
      rfl, toTopMap_id' t⟩
  exact isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨K + 1, σ⟩, t⟩)) hrep

private lemma ndPoint_cast_eq {S : SimpSet} {K : ℕ} (q : NDPoint S) (σ : S.obj (K + 1))
    (hnd : ¬ IsDegenerate S σ) (t : StdSimplex (K + 1)) (hpos : ∀ i, 0 < t.1 i)
    (hq : q = ⟨K + 1, σ, hnd, t, hpos⟩) (hdim : q.dim = K + 1) :
    cast (congrArg S.obj hdim) q.simplex = σ ∧ cast (congrArg StdSimplex hdim) q.pt = t := by
  subst hq; exact ⟨rfl, rfl⟩

/-- Helper: continuity of a map on an open subset `W ⊆ skSet S M` via its preimage in `SkPre S M`. -/
private lemma continuous_on_open_skSet {S : SimpSet} (hfin : ∀ d, Finite (S.obj d)) (M : ℕ)
    {W : Set (skSet S M)} (hW : IsOpen W) {Y : Type*} [TopologicalSpace Y]
    (f : W → Y)
    (hf : ∀ (d : Fin (M + 1)) (τ : S.obj d.1),
      Continuous (fun u : ((fun t : StdSimplex d.1 => skQuot S M ⟨⟨d, τ⟩, t⟩) ⁻¹' W) =>
        f ⟨skQuot S M ⟨⟨d, τ⟩, u.1⟩, u.2⟩)) :
    Continuous f := by
  have hq : Topology.IsQuotientMap (W.restrictPreimage (skQuot S M)) :=
    (isQuotientMap_skQuot S hfin M).restrictPreimage_isOpen hW
  rw [hq.continuous_iff, continuous_def]
  intro U hU
  have hopen_pre : IsOpen (skQuot S M ⁻¹' W) := hW.preimage (continuous_skQuot S M)
  rw [hopen_pre.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, isOpen_sigma_iff]
  rintro ⟨d, τ⟩
  let cell (t : StdSimplex d.1) : skSet S M := skQuot S M ⟨⟨d, τ⟩, t⟩
  have hcell_cont : Continuous cell := (continuous_skQuot S M).comp continuous_sigmaMk
  have hdom_open : IsOpen (cell ⁻¹' W) := hW.preimage hcell_cont
  let g (u : cell ⁻¹' W) : Y := f ⟨cell u.1, u.2⟩
  have hg_cont : Continuous g := hf d τ
  have hEq : Sigma.mk ⟨d, τ⟩ ⁻¹' (Subtype.val '' ((f ∘ W.restrictPreimage (skQuot S M)) ⁻¹' U)) =
      Subtype.val '' (g ⁻¹' U) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨⟨⟨⟨d', τ'⟩, t'⟩, ht'W⟩, ht'U, hEq⟩
      dsimp only at hEq; cases hEq
      exact ⟨⟨t, ht'W⟩, ht'U, rfl⟩
    · rintro ⟨⟨t', ht'W⟩, ht'U, rfl⟩
      exact ⟨⟨⟨⟨d, τ⟩, t'⟩, ht'W⟩, ht'U, rfl⟩
  rw [hEq]
  exact hdom_open.isOpenMap_subtype_val _ (hU.preimage hg_cont)

/-- Every point of `skSet (emSimpSet (n + 1)) K` has an open neighborhood with a continuous local
section of `geomRealMap (pathProj n)`. -/
theorem exists_localSection_sk (n K : ℕ) (x : skSet (emSimpSet (n + 1)) K) :
    ∃ (W : Set (skSet (emSimpSet (n + 1)) K)),
      IsOpen W ∧ x ∈ W ∧
      ∃ s : C(W, GeomReal (pathEM n)),
        ∀ y : W, geomRealMap (pathProj n) (s y) = y.1.1 := by
  classical
  let S := emSimpSet (n + 1)
  have hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle (n + 1) d
  induction K with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, trivial, ContinuousMap.const _ (pathBasePt n), fun y => ?_⟩
    rcases y with ⟨⟨yval, d, hd, c, t, rfl⟩, _⟩
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    have hc0 : c = zeroEMCocycle (n + 1) 0 := by
      apply Subtype.ext; funext α
      apply c.2.1 α
      intro hinj
      have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
      simp only [Fintype.card_fin] at hcard
      change n + 2 ≤ 1 at hcard; omega
    have ht0 : t = stdSimplex0Pt := by
      apply Subtype.ext; funext i; fin_cases i
      have h : ∑ j : Fin 1, t.1 j = 1 := t.2
      rw [Fin.sum_univ_one] at h; exact h
    rw [hc0, ht0]
    change Quot.mk (GeomRealRel (emSimpSet (n + 1)))
      ⟨⟨0, (pathProj n).toFun 0 (zeroEMCochain n 0)⟩, stdSimplex0Pt⟩ = _
    congr 1; refine Sigma.ext (Sigma.ext rfl (heq_of_eq ?_)) (heq_of_eq rfl)
    apply Subtype.ext; funext γ; change ∑ _ : Fin (n + 2), (0 : ZMod 2) = 0; simp
  | succ K ih =>
    by_cases hxK : x.1 ∈ skSet S K
    · -- Case 2: `x ∈ sk_K`. Extend the IH local section radially into every non-degenerate (K+1)-cell.
      obtain ⟨U₀, hU₀_open, hxU₀, s₀, hs₀⟩ := ih ⟨x.1, hxK⟩
      let W : Set (skSet S (K + 1)) :=
        { y | (h : y.1 ∈ skSet S K) → ⟨y.1, h⟩ ∈ U₀ } ∩
        { y | ∀ (hnot : y.1 ∉ skSet S K),
          let p := normMap S y.1
          have hp : p.dim = K + 1 := by
            have hle : p.dim ≤ K + 1 := (mem_skSet_iff S (K + 1) y.1).mp y.2
            have hgt : ¬ p.dim ≤ K := fun h => hnot ((mem_skSet_iff S K y.1).mpr h)
            omega
          let t : StdSimplex (K + 1) := cast (congrArg StdSimplex hp) p.pt
          let σ : S.obj (K + 1) := cast (congrArg S.obj hp) p.simplex
          ∃ hlam : radLam t < 1,
            ⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, radProj t hlam⟩,
              mk_mem_skSet_of_mem_boundary S K σ (radProj t hlam) (radProj_mem_boundary t hlam)⟩ ∈ U₀ }
      have hxW : x ∈ W := ⟨fun _ => hxU₀, fun hnot => False.elim (hnot hxK)⟩
      have hW_pre_le : ∀ (d : Fin (K + 2)) (hd : d.1 ≤ K) (τ : S.obj d.1),
          (fun t : StdSimplex d.1 => skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩) ⁻¹' W =
          (fun t : StdSimplex d.1 => (⟨Quot.mk (GeomRealRel S) ⟨⟨d.1, τ⟩, t⟩,
            ⟨d.1, hd, τ, t, rfl⟩⟩ : skSet S K)) ⁻¹' U₀ := by
        intro d hd τ
        ext t; simp only [Set.mem_preimage, W, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hmem : (skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩).1 ∈ skSet S K := ⟨d.1, hd, τ, t, rfl⟩
        exact ⟨fun h => h.1 hmem, fun h => ⟨fun _ => h, fun hnot => False.elim (hnot hmem)⟩⟩
      have hW_pre_deg : ∀ (hdv : K + 1 < K + 2) (τ : S.obj (K + 1)) (hdeg : IsDegenerate S τ),
          (fun t : StdSimplex (K + 1) => skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩) ⁻¹' W =
          (fun t : StdSimplex (K + 1) => (⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, t⟩,
            mk_mem_skSet_of_isDegenerate S K τ hdeg t⟩ : skSet S K)) ⁻¹' U₀ := by
        intro hdv τ hdeg
        ext t; simp only [Set.mem_preimage, W, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hmem : (skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩).1 ∈ skSet S K :=
          mk_mem_skSet_of_isDegenerate S K τ hdeg t
        exact ⟨fun h => h.1 hmem, fun h => ⟨fun _ => h, fun hnot => False.elim (hnot hmem)⟩⟩
      have hW_pre_nd : ∀ (hdv : K + 1 < K + 2) (τ : S.obj (K + 1)) (hnd : ¬ IsDegenerate S τ),
          (fun t : StdSimplex (K + 1) => skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩) ⁻¹' W =
          { t : StdSimplex (K + 1) | ∃ hlam : radLam t < 1,
            ⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, radProj t hlam⟩,
              mk_mem_skSet_of_mem_boundary S K τ (radProj t hlam) (radProj_mem_boundary t hlam)⟩ ∈ U₀ } := by
        intro hdv τ hnd
        ext t; simp only [Set.mem_preimage, W, Set.mem_inter_iff, Set.mem_setOf_eq]
        by_cases hbd : t ∈ simpBoundary (K + 1)
        · have hmem : (skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩).1 ∈ skSet S K :=
            mk_mem_skSet_of_mem_boundary S K τ t hbd
          have hlam : radLam t < 1 := by rw [radLam_eq_zero_of_mem_boundary hbd]; norm_num
          constructor
          · intro h
            refine ⟨hlam, ?_⟩
            have hproj : radProj t hlam = t := radProj_eq_self hbd hlam
            simpa only [hproj] using h.1 hmem
          · rintro ⟨hlam', hU⟩
            have hproj : radProj t hlam' = t := radProj_eq_self hbd hlam'
            refine ⟨fun _ => ?_, fun hnot => False.elim (hnot hmem)⟩
            simpa only [hproj] using hU
        · have hnorm := normMap_nondeg_interior S K τ hnd t hbd
          have hnot : (skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩).1 ∉ skSet S K := by
            rw [mem_skSet_iff]; change ¬ (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, t⟩)).dim ≤ K
            rw [hnorm]; dsimp only; omega
          have hdim : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, t⟩)).dim = K + 1 := by
            rw [hnorm]
          have hσ := (ndPoint_cast_eq _ τ hnd t _ hnorm hdim).1
          have ht := (ndPoint_cast_eq _ τ hnd t _ hnorm hdim).2
          constructor
          · intro h
            have h2 := h.2 hnot
            dsimp only [skQuot] at h2
            rw [hσ, ht] at h2
            exact h2
          · rintro ⟨hlam, hU⟩
            refine ⟨fun hmem => False.elim (hnot hmem), fun _ => ?_⟩
            dsimp only [skQuot]
            rw [hσ, ht]
            exact ⟨hlam, hU⟩
      have hW_open : IsOpen W := by
        rw [← (isQuotientMap_skQuot S hfin (K + 1)).isOpen_preimage, isOpen_sigma_iff]
        rintro ⟨d, τ⟩
        change IsOpen ((fun t : StdSimplex d.1 => skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩) ⁻¹' W)
        by_cases hd : d.1 ≤ K
        · rw [hW_pre_le d hd τ]
          exact hU₀_open.preimage (Continuous.subtype_mk
            ((geomRealUnit S).toFun d.1 τ : C(StdSimplex d.1, GeomReal S)).continuous _)
        · have hdeq : d.1 = K + 1 := by omega
          rcases d with ⟨dv, hdv⟩; dsimp only at hd hdeq; subst hdeq
          by_cases hdeg : IsDegenerate S τ
          · rw [hW_pre_deg hdv τ hdeg]
            exact hU₀_open.preimage (Continuous.subtype_mk
              ((geomRealUnit S).toFun (K + 1) τ : C(StdSimplex (K + 1), GeomReal S)).continuous _)
          · rw [hW_pre_nd hdv τ hdeg]
            have hopen1 : IsOpen { t : StdSimplex (K + 1) | radLam t < 1 } :=
              isOpen_lt (continuous_radLam (K + 1)) continuous_const
            let g : { t : StdSimplex (K + 1) // radLam t < 1 } → skSet S K := fun t =>
              ⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, radProj t.1 t.2⟩,
                mk_mem_skSet_of_mem_boundary S K τ (radProj t.1 t.2) (radProj_mem_boundary t.1 t.2)⟩
            have hg_cont : Continuous g := by
              refine Continuous.subtype_mk ?_ _
              exact ((geomRealUnit S).toFun (K + 1) τ : C(StdSimplex (K + 1), GeomReal S)).continuous.comp
                (continuous_subtype_val.comp (continuous_radProj (K + 1)))
            have hEq : { t : StdSimplex (K + 1) | ∃ hlam : radLam t < 1,
                ⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, radProj t hlam⟩,
                  mk_mem_skSet_of_mem_boundary S K τ (radProj t hlam) (radProj_mem_boundary t hlam)⟩ ∈ U₀ } =
                Subtype.val '' (g ⁻¹' U₀) := by
              ext t; simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage]
              exact ⟨fun ⟨hlam, hU⟩ => ⟨⟨t, hlam⟩, hU, rfl⟩, fun ⟨⟨t', hlam⟩, hU, hEq⟩ => hEq ▸ ⟨hlam, hU⟩⟩
            rw [hEq]
            exact hopen1.isOpenMap_subtype_val _ (hU₀_open.preimage hg_cont)
      -- Define the section `s_fun : W → GeomReal (pathEM n)`
      let conePt (σ : S.obj (K + 1)) (t : StdSimplex (K + 1)) : GeomReal (pathEM n) :=
        Quot.mk (GeomRealRel (pathEM n)) ⟨⟨K + 1, coneSec n (K + 1) σ⟩, t⟩
      let s_fun : W → GeomReal (pathEM n) := fun y =>
        if hyK : y.1.1 ∈ skSet S K then
          s₀ ⟨⟨y.1.1, hyK⟩, y.2.1 hyK⟩
        else
          let p := normMap S y.1.1
          have hp : p.dim = K + 1 := by
            have hle : p.dim ≤ K + 1 := (mem_skSet_iff S (K + 1) y.1.1).mp y.1.2
            have hgt : ¬ p.dim ≤ K := fun h => hyK ((mem_skSet_iff S K y.1.1).mpr h)
            omega
          let t : StdSimplex (K + 1) := cast (congrArg StdSimplex hp) p.pt
          let σ : S.obj (K + 1) := cast (congrArg S.obj hp) p.simplex
          let h2 := y.2.2 hyK
          pathAddFun n (conePt σ t)
            (pathAddFun n (conePt σ (radProj t h2.1))
              (s₀ ⟨⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, radProj t h2.1⟩,
                mk_mem_skSet_of_mem_boundary S K σ (radProj t h2.1) (radProj_mem_boundary t h2.1)⟩, h2.2⟩))
      have hs_cont : Continuous s_fun := by
        refine continuous_on_open_skSet hfin (K + 1) hW_open s_fun fun d τ => ?_
        by_cases hd : d.1 ≤ K
        · let g (t : StdSimplex d.1) : skSet S K :=
            ⟨Quot.mk (GeomRealRel S) ⟨⟨d.1, τ⟩, t⟩, ⟨d.1, hd, τ, t, rfl⟩⟩
          have hg_cont : Continuous g := Continuous.subtype_mk
            ((geomRealUnit S).toFun d.1 τ : C(StdSimplex d.1, GeomReal S)).continuous _
          have hpre := hW_pre_le d hd τ
          have hbase_cont : Continuous (fun u : ((fun t : StdSimplex d.1 => skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩) ⁻¹' W) =>
              s₀ ⟨g u.1, (Set.ext_iff.mp hpre u.1).mp u.2⟩) :=
            s₀.continuous.comp (Continuous.subtype_mk (hg_cont.comp continuous_subtype_val) _)
          refine hbase_cont.congr fun u => ?_
          have hmem : (skQuot S (K + 1) ⟨⟨d, τ⟩, u.1⟩).1 ∈ skSet S K := ⟨d.1, hd, τ, u.1, rfl⟩
          simp only [s_fun, dif_pos hmem]; rfl
        · have hdeq : d.1 = K + 1 := by omega
          rcases d with ⟨dv, hdv⟩; dsimp only at hd hdeq; subst hdeq
          by_cases hdeg : IsDegenerate S τ
          · let g (t : StdSimplex (K + 1)) : skSet S K :=
              ⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, t⟩, mk_mem_skSet_of_isDegenerate S K τ hdeg t⟩
            have hg_cont : Continuous g := Continuous.subtype_mk
              ((geomRealUnit S).toFun (K + 1) τ : C(StdSimplex (K + 1), GeomReal S)).continuous _
            have hpre := hW_pre_deg hdv τ hdeg
            have hbase_cont : Continuous (fun u : ((fun t : StdSimplex (K + 1) => skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩) ⁻¹' W) =>
                s₀ ⟨g u.1, (Set.ext_iff.mp hpre u.1).mp u.2⟩) :=
              s₀.continuous.comp (Continuous.subtype_mk (hg_cont.comp continuous_subtype_val) _)
            refine hbase_cont.congr fun u => ?_
            have hmem : (skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, u.1⟩).1 ∈ skSet S K :=
              mk_mem_skSet_of_isDegenerate S K τ hdeg u.1
            simp only [s_fun, dif_pos hmem]; rfl
          · have hpre := hW_pre_nd hdv τ hdeg
            let Dom := (fun t : StdSimplex (K + 1) => skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, t⟩) ⁻¹' W
            have hlam_of : ∀ u : Dom, radLam u.1 < 1 := fun u =>
              ((Set.ext_iff.mp hpre u.1).mp u.2).1
            have hU_of : ∀ u : Dom,
                ⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, radProj u.1 (hlam_of u)⟩,
                  mk_mem_skSet_of_mem_boundary S K τ (radProj u.1 (hlam_of u))
                    (radProj_mem_boundary u.1 (hlam_of u))⟩ ∈ U₀ := fun u =>
              ((Set.ext_iff.mp hpre u.1).mp u.2).2
            have hcone_cont : Continuous (fun t : StdSimplex (K + 1) =>
                (⟨conePt τ t, ⟨K + 1, le_rfl, coneSec n (K + 1) τ, t, rfl⟩⟩ : skSet (pathEM n) (K + 1))) :=
              Continuous.subtype_mk
                ((geomRealUnit (pathEM n)).toFun (K + 1) (coneSec n (K + 1) τ) :
                  C(StdSimplex (K + 1), GeomReal (pathEM n))).continuous _
            have hrad_cont : Continuous (fun u : Dom => radProj u.1 (hlam_of u)) :=
              continuous_subtype_val.comp ((continuous_radProj (K + 1)).comp
                (Continuous.subtype_mk continuous_subtype_val hlam_of))
            have hs0_rad_cont : Continuous (fun u : Dom =>
                s₀ ⟨⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, radProj u.1 (hlam_of u)⟩,
                  mk_mem_skSet_of_mem_boundary S K τ (radProj u.1 (hlam_of u))
                    (radProj_mem_boundary u.1 (hlam_of u))⟩, hU_of u⟩) :=
              s₀.continuous.comp (Continuous.subtype_mk (Continuous.subtype_mk
                (((geomRealUnit S).toFun (K + 1) τ : C(StdSimplex (K + 1), GeomReal S)).continuous.comp hrad_cont) _) _)
            have hcomb_cont : Continuous (fun u : Dom =>
                pathAddSk n (K + 1)
                  (⟨conePt τ u.1, ⟨K + 1, le_rfl, coneSec n (K + 1) τ, u.1, rfl⟩⟩,
                   pathAddSk n (K + 1)
                     (⟨conePt τ (radProj u.1 (hlam_of u)),
                        ⟨K + 1, le_rfl, coneSec n (K + 1) τ, radProj u.1 (hlam_of u), rfl⟩⟩,
                      s₀ ⟨⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, radProj u.1 (hlam_of u)⟩,
                        mk_mem_skSet_of_mem_boundary S K τ (radProj u.1 (hlam_of u))
                          (radProj_mem_boundary u.1 (hlam_of u))⟩, hU_of u⟩))) :=
              (pathAddSk n (K + 1)).continuous.comp
                ((hcone_cont.comp continuous_subtype_val).prod_mk
                  ((pathAddSk n (K + 1)).continuous.comp ((hcone_cont.comp hrad_cont).prod_mk hs0_rad_cont)))
            refine hcomb_cont.congr fun u => ?_
            change pathAddFun n (conePt τ u.1) (pathAddFun n (conePt τ (radProj u.1 (hlam_of u))) _) =
              s_fun ⟨skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, u.1⟩, u.2⟩
            by_cases hbd : u.1 ∈ simpBoundary (K + 1)
            · have hmem : (skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, u.1⟩).1 ∈ skSet S K :=
                mk_mem_skSet_of_mem_boundary S K τ u.1 hbd
              simp only [s_fun, dif_pos hmem]
              have hproj : radProj u.1 (hlam_of u) = u.1 := radProj_eq_self hbd (hlam_of u)
              simp only [hproj, pathAddFun_cancel_left]; rfl
            · have hnorm := normMap_nondeg_interior S K τ hdeg u.1 hbd
              have hnot : (skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, τ⟩, u.1⟩).1 ∉ skSet S K := by
                rw [mem_skSet_iff]; change ¬ (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, u.1⟩)).dim ≤ K
                rw [hnorm]; dsimp only; omega
              have hdim : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, u.1⟩)).dim = K + 1 := by
                rw [hnorm]
              have hσ := (ndPoint_cast_eq _ τ hdeg u.1 _ hnorm hdim).1
              have ht := (ndPoint_cast_eq _ τ hdeg u.1 _ hnorm hdim).2
              dsimp only [skQuot] at hnot
              dsimp only [s_fun, skQuot]
              rw [dif_neg hnot]
              simp only [hσ, ht]
              congr 3
              apply Subtype.ext; apply Subtype.ext; dsimp only; rw [hσ]
      refine ⟨W, hW_open, hxW, ⟨s_fun, hs_cont⟩, fun y => ?_⟩
      change geomRealMap (pathProj n) (s_fun y) = y.1.1
      by_cases hyK : y.1.1 ∈ skSet S K
      · simp only [s_fun, dif_pos hyK]
        exact hs₀ ⟨⟨y.1.1, hyK⟩, y.2.1 hyK⟩
      · simp only [s_fun, dif_neg hyK]
        let p := normMap S y.1.1
        have hp : p.dim = K + 1 := by
          have hle : p.dim ≤ K + 1 := (mem_skSet_iff S (K + 1) y.1.1).mp y.1.2
          have hgt : ¬ p.dim ≤ K := fun h => hyK ((mem_skSet_iff S K y.1.1).mpr h)
          omega
        let t : StdSimplex (K + 1) := cast (congrArg StdSimplex hp) p.pt
        let σ : S.obj (K + 1) := cast (congrArg S.obj hp) p.simplex
        have hproj_cone : ∀ u : StdSimplex (K + 1),
            geomRealMap (pathProj n) (conePt σ u) = Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, u⟩ := fun u => by
          change Quot.mk (GeomRealRel S) ⟨⟨K + 1, (pathProj n).toFun (K + 1) (coneSec n (K + 1) σ)⟩, u⟩ = _
          rw [pathProj_coneSec]
        have hfib : geomRealMap (pathProj n)
            (pathAddFun n (conePt σ (radProj t (y.2.2 hyK).1))
              (s₀ ⟨⟨Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ⟩, radProj t (y.2.2 hyK).1⟩,
                mk_mem_skSet_of_mem_boundary S K σ (radProj t (y.2.2 hyK).1)
                  (radProj_mem_boundary t (y.2.2 hyK).1)⟩, (y.2.2 hyK).2⟩)) =
            emBasePt (n + 1) := by
          apply pathProj_pathAddFun_eq_of_eq
          rw [hproj_cone (radProj t (y.2.2 hyK).1), hs₀]
        rw [pathAddFun_comm, pathProj_pathAddFun_fiber n _ _ hfib, hproj_cone t]
        have hmk := mk_normMap S y.1.1
        have hcast : ∀ (q : NDPoint S) (hq : q.dim = K + 1),
            (⟨⟨K + 1, cast (congrArg S.obj hq) q.simplex⟩, cast (congrArg StdSimplex hq) q.pt⟩ :
              Σ r : (Σ d : ℕ, S.obj d), StdSimplex r.1) =
            ⟨⟨q.dim, q.simplex⟩, q.pt⟩ := by
          rintro ⟨d, s, _, pt, _⟩ hq; dsimp only at hq; subst hq; rfl
        rw [hcast (normMap S y.1.1) hp, hmk]
    · -- Case 1: `x ∉ sk_K`. Open cell of `normMap S x.1` with section `coneSec`.
      let p₀ := normMap S x.1
      have hp₀ : p₀.dim = K + 1 := by
        have hle : p₀.dim ≤ K + 1 := (mem_skSet_iff S (K + 1) x.1).mp x.2
        have hgt : ¬ p₀.dim ≤ K := fun h => hxK ((mem_skSet_iff S K x.1).mpr h)
        omega
      let σ₀ : S.obj (K + 1) := cast (congrArg S.obj hp₀) p₀.simplex
      have hσ₀_nd : ¬ IsDegenerate S σ₀ := by
        have haux : ∀ (q : NDPoint S) (hq : q.dim = K + 1), ¬ IsDegenerate S (cast (congrArg S.obj hq) q.simplex) := by
          rintro ⟨d, s, nd, _, _⟩ hq; dsimp only at hq; subst hq; exact nd
        exact haux p₀ hp₀
      let W : Set (skSet S (K + 1)) :=
        { y | (normMap S y.1).dim = K + 1 ∧ HEq (normMap S y.1).simplex σ₀ }
      have hxW : x ∈ W := ⟨hp₀, by
        have haux : ∀ (q : NDPoint S) (hq : q.dim = K + 1), HEq q.simplex (cast (congrArg S.obj hq) q.simplex) := by
          rintro ⟨d, s, _, _, _⟩ hq; dsimp only at hq; subst hq; exact HEq.rfl
        exact haux p₀ hp₀⟩
      have hW_pre : ∀ (d : Fin (K + 2)) (τ : S.obj d.1),
          (fun t : StdSimplex d.1 => skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩) ⁻¹' W =
          if h : d.1 = K + 1 ∧ HEq τ σ₀ then (simpBoundary d.1)ᶜ else ∅ := by
        intro d τ
        by_cases h : d.1 = K + 1 ∧ HEq τ σ₀
        · rw [dif_pos h]
          rcases d with ⟨dv, hdv⟩; rcases h with ⟨rfl, hτ⟩
          have hτeq : τ = σ₀ := eq_of_heq hτ; subst hτeq
          ext t; simp only [Set.mem_preimage, W, Set.mem_setOf_eq, Set.mem_compl_iff, skQuot]
          constructor
          · intro ⟨hdim, _⟩ hbd
            have hle : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ₀⟩, t⟩)).dim ≤ K :=
              (mem_skSet_iff S K _).mp (mk_mem_skSet_of_mem_boundary S K σ₀ t hbd)
            omega
          · intro hbd
            have hnorm := normMap_nondeg_interior S K σ₀ hσ₀_nd t hbd
            exact ⟨by rw [hnorm], by rw [hnorm]⟩
        · rw [dif_neg h]
          ext t; simp only [Set.mem_preimage, W, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, skQuot]
          rintro ⟨hdim, hsimp⟩
          by_cases hd : d.1 ≤ K
          · have hle : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨d.1, τ⟩, t⟩)).dim ≤ K :=
              le_trans (normMap_dim_le_of_mk S d.1 τ t) hd
            omega
          · have hdeq : d.1 = K + 1 := by omega
            rcases d with ⟨dv, hdv⟩; dsimp only at hd hdeq h hdim hsimp; subst hdeq
            by_cases hdeg : IsDegenerate S τ
            · have hle : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, t⟩)).dim ≤ K :=
                (mem_skSet_iff S K _).mp (mk_mem_skSet_of_isDegenerate S K τ hdeg t)
              omega
            · by_cases hbd : t ∈ simpBoundary (K + 1)
              · have hle : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, τ⟩, t⟩)).dim ≤ K :=
                  (mem_skSet_iff S K _).mp (mk_mem_skSet_of_mem_boundary S K τ t hbd)
                omega
              · have hnorm := normMap_nondeg_interior S K τ hdeg t hbd
                rw [hnorm] at hsimp
                exact h ⟨rfl, hsimp⟩
      have hW_open : IsOpen W := by
        rw [← (isQuotientMap_skQuot S hfin (K + 1)).isOpen_preimage, isOpen_sigma_iff]
        rintro ⟨d, τ⟩
        change IsOpen ((fun t : StdSimplex d.1 => skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩) ⁻¹' W)
        rw [hW_pre d τ]
        split_ifs
        · exact (isClosed_simpBoundary d.1).isOpen_compl
        · exact isOpen_empty
      let s_fun : W → GeomReal (pathEM n) := fun y =>
        Quot.mk (GeomRealRel (pathEM n))
          ⟨⟨K + 1, coneSec n (K + 1) σ₀⟩, cast (congrArg StdSimplex y.2.1) (normMap S y.1.1).pt⟩
      have hs_cont : Continuous s_fun := by
        refine continuous_on_open_skSet hfin (K + 1) hW_open s_fun fun d τ => ?_
        by_cases h : d.1 = K + 1 ∧ HEq τ σ₀
        · rcases d with ⟨dv, hdv⟩; rcases h with ⟨rfl, hτ⟩
          have hτeq : τ = σ₀ := eq_of_heq hτ; subst hτeq
          have hbase : Continuous (fun u : ((fun t : StdSimplex (K + 1) => skQuot S (K + 1) ⟨⟨⟨K + 1, hdv⟩, σ₀⟩, t⟩) ⁻¹' W) =>
              Quot.mk (GeomRealRel (pathEM n)) ⟨⟨K + 1, coneSec n (K + 1) σ₀⟩, u.1⟩) :=
            ((geomRealUnit (pathEM n)).toFun (K + 1) (coneSec n (K + 1) σ₀) :
              C(StdSimplex (K + 1), GeomReal (pathEM n))).continuous.comp continuous_subtype_val
          refine hbase.congr fun u => ?_
          have hbd : u.1 ∉ simpBoundary (K + 1) := by
            have hu := (Set.ext_iff.mp (hW_pre ⟨K + 1, hdv⟩ σ₀) u.1).mp u.2
            rw [dif_pos ⟨rfl, HEq.rfl⟩] at hu; exact hu
          have hnorm := normMap_nondeg_interior S K σ₀ hσ₀_nd u.1 hbd
          have hdim : (normMap S (Quot.mk (GeomRealRel S) ⟨⟨K + 1, σ₀⟩, u.1⟩)).dim = K + 1 := by
            rw [hnorm]
          have ht := (ndPoint_cast_eq _ σ₀ hσ₀_nd u.1 _ hnorm hdim).2
          dsimp only [s_fun, skQuot]
          rw [ht]
        · have hemp : IsEmpty ((fun t : StdSimplex d.1 => skQuot S (K + 1) ⟨⟨d, τ⟩, t⟩) ⁻¹' W) := by
            refine ⟨fun u => ?_⟩
            have hu := (Set.ext_iff.mp (hW_pre d τ) u.1).mp u.2
            rw [dif_neg h] at hu; exact hu
          exact continuous_of_discreteTopology
      refine ⟨W, hW_open, hxW, ⟨s_fun, hs_cont⟩, fun y => ?_⟩
      change Quot.mk (GeomRealRel S)
        ⟨⟨K + 1, (pathProj n).toFun (K + 1) (coneSec n (K + 1) σ₀)⟩,
          cast (congrArg StdSimplex y.2.1) (normMap S y.1.1).pt⟩ = y.1.1
      rw [pathProj_coneSec]
      have hmk := mk_normMap S y.1.1
      have hcast : ∀ (q : NDPoint S) (hdim : q.dim = K + 1) (hsimp : HEq q.simplex σ₀),
          (⟨⟨K + 1, σ₀⟩, cast (congrArg StdSimplex hdim) q.pt⟩ :
            Σ r : (Σ d : ℕ, S.obj d), StdSimplex r.1) =
          ⟨⟨q.dim, q.simplex⟩, q.pt⟩ := by
        rintro ⟨d, s, _, pt, _⟩ hdim hsimp; dsimp only at hdim hsimp; subst hdim
        have hs := eq_of_heq hsimp; subst hs; rfl
      rw [hcast (normMap S y.1.1) y.2.1 y.2.2, hmk]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.LocalSection
