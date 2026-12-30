import Mathlib.Topology.Compactness.Compact
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

/-!
# Skeletal Topology of `GeomReal S`

Establishes that each skeleton `skel S k` is closed in `GeomReal S` and carries
the quotient topology from `Σ (d : Fin (k + 1)) (z : S.obj d.1), StdSimplex d.1`,
together with the `k = 0` homeomorphism `skel S 1 ≃ₜ Σ x : NonDeg S 0, StdSimplex 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

lemma mem_skel_iff (S : SimpSet) (k : ℕ) (p : GeomReal S) :
    p ∈ skel S k ↔ (normMap S p).dim < k := by
  constructor
  · rintro ⟨d, hd, x, t, rfl⟩
    exact lt_of_le_of_lt (normMap_dim_le_of_mk S d x t) hd
  · intro hlt
    exact ⟨(normMap S p).dim, hlt, (normMap S p).simplex, (normMap S p).pt,
      (mk_normMap S p).symm⟩

lemma mem_skelSub_iff (S : SimpSet) (k : ℕ) (p : skel S (k + 1)) :
    p ∈ skelSub S k ↔ (normMap S p.1).dim < k :=
  mem_skel_iff S k p.1

lemma not_mem_skelSub_iff (S : SimpSet) (k : ℕ) (p : skel S (k + 1)) :
    p ∉ skelSub S k ↔ (normMap S p.1).dim = k := by
  have hle : (normMap S p.1).dim ≤ k :=
    Nat.lt_succ_iff.mp ((mem_skel_iff S (k + 1) p.1).mp p.2)
  rw [mem_skelSub_iff]
  omega

lemma not_mem_stdSimplexBdry_iff {k : ℕ} (t : StdSimplex k) :
    t ∉ stdSimplexBdry k ↔ ∀ i : Fin (k + 1), 0 < t.1 i := by
  simp only [stdSimplexBdry, Set.mem_setOf_eq, not_exists]
  constructor
  · intro h i; exact lt_of_le_of_ne (zero_le (t.1 i)) (Ne.symm (h i))
  · intro h i hi; exact (ne_of_gt (h i)) hi

lemma normMap_mk_nondeg (S : SimpSet) {k : ℕ} (x : S.obj k)
    (hx : ¬ HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S x)
    (t : StdSimplex k) (ht : ∀ i : Fin (k + 1), 0 < t.1 i) :
    normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩) = ⟨k, x, hx, t, ht⟩ := by
  have hid : SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk k)) t = t := by
    rw [SimplexCategory.toTop.map_id]; rfl
  have hrep : IsNDRep S ⟨⟨k, x⟩, t⟩ ⟨k, x, hx, t, ht⟩ :=
    ⟨k, 𝟙 _, t, 𝟙 _, fun _ _ h => h, ht, hid, fun a => ⟨a, rfl⟩, rfl, hid⟩
  exact isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨k, x⟩, t⟩)) hrep

lemma mem_skelSub_of_degenerate (S : SimpSet) {k : ℕ} (z : S.obj k)
    (hz : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S z)
    (t : StdSimplex k) :
    charMapInSkel S k z t ∈ skelSub S k := by
  rcases hz with ⟨d, α, y, hdk, rfl⟩
  rw [mem_skelSub_iff]
  have hrel : (charMapInSkel S k (S.map α y) t).1 =
      Quot.mk (GeomRealRel S) ⟨⟨d, y⟩, SimplexCategory.toTop.map α t⟩ :=
    Quot.sound (GeomRealRel.glue α y t)
  rw [hrel]
  exact lt_of_le_of_lt (normMap_dim_le_of_mk S d y _) hdk

/-- Every standard topological `r`-simplex is compact. -/
instance instCompactSpaceStdSimplex (r : ℕ) : CompactSpace (StdSimplex r) := by
  rw [← isCompact_univ_iff]
  have hsub : (Subtype.val : StdSimplex r → (Fin (r + 1) → NNReal)) '' Set.univ ⊆
      Set.pi Set.univ (fun _ : Fin (r + 1) => Set.Icc (0 : NNReal) 1) := by
    rintro _ ⟨t, _, rfl⟩ i _
    refine ⟨zero_le _, ?_⟩
    have hs : ∑ j : Fin (r + 1), t.1 j = 1 := t.2
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => zero_le (t.1 j)) (Finset.mem_univ i)
  have hclosed : IsClosed ((Subtype.val : StdSimplex r → (Fin (r + 1) → NNReal)) '' Set.univ) := by
    have hEq : (Subtype.val : StdSimplex r → (Fin (r + 1) → NNReal)) '' Set.univ =
        { f : Fin (r + 1) → NNReal | ∑ i, f i = 1 } := by
      ext f; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩
    rw [hEq]
    exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hcomp : IsCompact ((Subtype.val : StdSimplex r → (Fin (r + 1) → NNReal)) '' Set.univ) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr hcomp

private lemma finite_simplexHom (a b : ℕ) :
    Finite (SimplexCategory.mk a ⟶ SimplexCategory.mk b) := by
  refine Finite.of_injective (fun α : SimplexCategory.mk a ⟶ SimplexCategory.mk b =>
    (α.toOrderHom : Fin (a + 1) → Fin (b + 1))) ?_
  intro α β h
  apply SimplexCategory.Hom.ext; ext i
  exact congrArg Fin.val (congrFun h i)

/-- A subset `A ⊆ skel S (k + 1)` is closed in `GeomReal S` iff its preimage in every
`d`-simplex (`d ≤ k`) is closed in `StdSimplex d`. -/
theorem isClosed_in_geomReal_of_skel (S : SimpSet) (k : ℕ) {A : Set (GeomReal S)}
    (hA_sub : A ⊆ skel S (k + 1))
    (hA_cell : ∀ (d : ℕ) (_ : d ≤ k) (z : S.obj d),
      IsClosed { t : StdSimplex d | Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, t⟩ ∈ A }) :
    IsClosed A := by
  classical
  rw [isClosed_coinduced, isClosed_sigma_iff]
  rintro ⟨n, y⟩
  let cell (t : StdSimplex n) : GeomReal S := Quot.mk (GeomRealRel S) ⟨⟨n, y⟩, t⟩
  change IsClosed (cell ⁻¹' A)
  let Idx : Type :=
    Σ r : Fin (n + 1), { ι : SimplexCategory.mk r.1 ⟶ SimplexCategory.mk n //
      Function.Injective ι.toOrderHom }
  haveI : Finite Idx := by
    haveI : ∀ r : Fin (n + 1), Finite (SimplexCategory.mk r.1 ⟶ SimplexCategory.mk n) :=
      fun r => finite_simplexHom r.1 n
    infer_instance
  let Piece (idx : Idx) : Set (StdSimplex n) :=
    let decomp := nondeg_decomp S (S.map idx.2.1 y)
    let d := Classical.choose decomp
    let rest1 := Classical.choose_spec decomp
    let σ := Classical.choose rest1
    let rest2 := Classical.choose_spec rest1
    let z := Classical.choose rest2
    if _ : d ≤ k then
      (SimplexCategory.toTop.map idx.2.1) ''
        ((SimplexCategory.toTop.map σ) ⁻¹'
          { s : StdSimplex d | Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, s⟩ ∈ A })
    else ∅
  have hPiece_closed : ∀ idx : Idx, IsClosed (Piece idx) := by
    intro idx
    dsimp only [Piece]
    split_ifs with hdk
    · set d := Classical.choose (nondeg_decomp S (S.map idx.2.1 y))
      set σ := Classical.choose (Classical.choose_spec (nondeg_decomp S (S.map idx.2.1 y)))
      set z := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (nondeg_decomp S (S.map idx.2.1 y))))
      have hK_closed : IsClosed ((SimplexCategory.toTop.map σ) ⁻¹'
          { s : StdSimplex d | Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, s⟩ ∈ A }) :=
        (hA_cell d hdk z).preimage (SimplexCategory.toTop.map σ).continuous
      haveI : CompactSpace ↑(SimplexCategory.toTop.obj (SimplexCategory.mk idx.1.1)) :=
        instCompactSpaceStdSimplex idx.1.1
      haveI : T2Space ↑(SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
        inferInstanceAs (T2Space (StdSimplex n))
      exact (hK_closed.isCompact.image (SimplexCategory.toTop.map idx.2.1).continuous).isClosed
    · exact isClosed_empty
  have hEq : cell ⁻¹' A = ⋃ idx : Idx, Piece idx := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨r, ι, t_int, hι_inj, ht_pos, hι_t⟩ := support_decomp t
      have hr : r < n + 1 := by
        have hle := Fintype.card_le_of_injective ι.toOrderHom hι_inj
        simp only [Fintype.card_fin] at hle
        change r + 1 ≤ n + 1 at hle; omega
      refine ⟨⟨⟨r, hr⟩, ⟨ι, hι_inj⟩⟩, ?_⟩
      dsimp only [Piece]
      set d := Classical.choose (nondeg_decomp S (S.map ι y))
      set h1 := Classical.choose_spec (nondeg_decomp S (S.map ι y))
      set σ := Classical.choose h1
      set h2 := Classical.choose_spec h1
      set z := Classical.choose h2
      obtain ⟨hσ_surj, hz_nd, hσz⟩ := Classical.choose_spec h2
      have hrep : IsNDRep S ⟨⟨n, y⟩, t⟩
          ⟨d, z, hz_nd, SimplexCategory.toTop.map σ t_int,
            toTopMap_pos_of_surj σ hσ_surj t_int ht_pos⟩ :=
        ⟨r, ι, t_int, σ, hι_inj, ht_pos, hι_t, hσ_surj, hσz.symm, rfl⟩
      have hnorm := isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨n, y⟩, t⟩)) hrep
      have hdk : d ≤ k := by
        have hlt := (mem_skel_iff S (k + 1) (cell t)).mp (hA_sub ht)
        change (Classical.choose (exists_isNDRep S ⟨⟨n, y⟩, t⟩)).dim < k + 1 at hlt
        rw [hnorm] at hlt; exact Nat.lt_succ_iff.mp hlt
      rw [dif_pos hdk]
      refine ⟨t_int, ?_, hι_t⟩
      change Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, SimplexCategory.toTop.map σ t_int⟩ ∈ A
      have hq : Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, SimplexCategory.toTop.map σ t_int⟩ = cell t :=
        calc Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, SimplexCategory.toTop.map σ t_int⟩
            = Quot.mk (GeomRealRel S) ⟨⟨r, S.map σ z⟩, t_int⟩ :=
              (Quot.sound (GeomRealRel.glue σ z t_int)).symm
          _ = Quot.mk (GeomRealRel S) ⟨⟨r, S.map ι y⟩, t_int⟩ := by rw [hσz]
          _ = Quot.mk (GeomRealRel S) ⟨⟨n, y⟩, SimplexCategory.toTop.map ι t_int⟩ :=
              Quot.sound (GeomRealRel.glue ι y t_int)
          _ = cell t := by rw [hι_t]
      rw [hq]; exact ht
    · rintro ⟨idx, hmem⟩
      dsimp only [Piece] at hmem
      split_ifs at hmem with hdk
      · set d := Classical.choose (nondeg_decomp S (S.map idx.2.1 y))
        set h1 := Classical.choose_spec (nondeg_decomp S (S.map idx.2.1 y))
        set σ := Classical.choose h1
        set h2 := Classical.choose_spec h1
        set z := Classical.choose h2
        obtain ⟨_, _, hσz⟩ := Classical.choose_spec h2
        rcases hmem with ⟨t', ht', rfl⟩
        have hq : cell (SimplexCategory.toTop.map idx.2.1 t') =
            Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, SimplexCategory.toTop.map σ t'⟩ :=
          calc Quot.mk (GeomRealRel S) ⟨⟨n, y⟩, SimplexCategory.toTop.map idx.2.1 t'⟩
              = Quot.mk (GeomRealRel S) ⟨⟨idx.1.1, S.map idx.2.1 y⟩, t'⟩ :=
                (Quot.sound (GeomRealRel.glue idx.2.1 y t')).symm
            _ = Quot.mk (GeomRealRel S) ⟨⟨idx.1.1, S.map σ z⟩, t'⟩ := by rw [hσz]
            _ = Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, SimplexCategory.toTop.map σ t'⟩ :=
                Quot.sound (GeomRealRel.glue σ z t')
        rw [hq]; exact ht'
      · exact False.elim hmem
  rw [hEq]
  exact isClosed_iUnion_of_finite hPiece_closed

lemma isClosed_skel (S : SimpSet) : ∀ k : ℕ, IsClosed (skel S k)
  | 0 => by
      have : skel S 0 = ∅ := by ext p; simp [mem_skel_iff]
      rw [this]; exact isClosed_empty
  | k + 1 =>
      isClosed_in_geomReal_of_skel S k (Set.Subset.refl _) fun d hd z => by
        have : { t : StdSimplex d | Quot.mk (GeomRealRel S) ⟨⟨d, z⟩, t⟩ ∈ skel S (k + 1) } =
            Set.univ := by
          ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact ⟨d, Nat.lt_succ_of_le hd, z, t, rfl⟩
        rw [this]; exact isClosed_univ

lemma isClosed_skelSub (S : SimpSet) (k : ℕ) : IsClosed (skelSub S k) :=
  (isClosed_skel S k).preimage continuous_subtype_val

/-- The total space of `d`-simplices (`d ≤ k`) mapping onto `skel S (k + 1)`. -/
abbrev SkelDom (S : SimpSet) (k : ℕ) : Type :=
  Σ p : (Σ d : Fin (k + 1), S.obj d.1), StdSimplex p.1.1

/-- Canonical quotient map from `SkelDom S k` onto `skel S (k + 1)`. -/
def skelQuotMap (S : SimpSet) (k : ℕ) : SkelDom S k → skel S (k + 1) :=
  fun q => ⟨Quot.mk (GeomRealRel S) ⟨⟨q.1.1.1, q.1.2⟩, q.2⟩,
    ⟨q.1.1.1, q.1.1.2, q.1.2, q.2, rfl⟩⟩

lemma continuous_skelQuotMap (S : SimpSet) (k : ℕ) :
    Continuous (skelQuotMap S k) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_sigma_iff]
  rintro ⟨⟨d, hd⟩, z⟩
  have h1 : Continuous (fun t : StdSimplex d =>
      (⟨⟨d, z⟩, t⟩ : Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1)) :=
    @continuous_sigmaMk (Σ n : ℕ, S.obj n) (fun p => StdSimplex p.1) _ ⟨d, z⟩
  exact continuous_coinduced_rng.comp h1

theorem isQuotientMap_skelQuotMap (S : SimpSet) (k : ℕ) :
    Topology.IsQuotientMap (skelQuotMap S k) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨?_, ?_⟩
  · intro y
    rcases y with ⟨p, hp⟩
    rcases hp with ⟨d, hd, z, t, rfl⟩
    refine ⟨Sigma.mk (Sigma.mk ⟨d, hd⟩ z) t, rfl⟩
  · intro F
    constructor
    · intro hF; exact hF.preimage (continuous_skelQuotMap S k)
    · intro hpre
      have hval_closed : IsClosed ((Subtype.val : skel S (k + 1) → GeomReal S) '' F) := by
        refine isClosed_in_geomReal_of_skel S k (by rintro _ ⟨y, _, rfl⟩; exact y.2) ?_
        intro d hd z
        rw [isClosed_sigma_iff] at hpre
        have hdz := hpre ⟨⟨d, Nat.lt_succ_of_le hd⟩, z⟩
        convert hdz using 1
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨y, hyF, hyq⟩
          have hy : y = skelQuotMap S k ⟨⟨⟨d, Nat.lt_succ_of_le hd⟩, z⟩, t⟩ := Subtype.ext hyq
          rw [← hy]; exact hyF
        · intro htF
          exact ⟨skelQuotMap S k ⟨⟨⟨d, Nat.lt_succ_of_le hd⟩, z⟩, t⟩, htF, rfl⟩
      have hpre_val : (Subtype.val : skel S (k + 1) → GeomReal S) ⁻¹' (Subtype.val '' F) = F :=
        Set.preimage_image_eq F Subtype.val_injective
      rw [← hpre_val]
      exact hval_closed.preimage continuous_subtype_val

/-- Openness criterion on `skel S (k + 1)`. -/
lemma isOpen_skel_iff (S : SimpSet) (k : ℕ) (U : Set (skel S (k + 1))) :
    IsOpen U ↔ ∀ (d : Fin (k + 1)) (z : S.obj d.1),
      IsOpen { t : StdSimplex d.1 | skelQuotMap S k ⟨⟨d, z⟩, t⟩ ∈ U } := by
  rw [(isQuotientMap_skelQuotMap S k).isOpen_preimage.symm, isOpen_sigma_iff]
  exact ⟨fun h d z => h ⟨d, z⟩, fun h ⟨d, z⟩ => h d z⟩

/-- Closedness criterion on `skel S (k + 1)`. -/
lemma isClosed_skel_iff (S : SimpSet) (k : ℕ) (F : Set (skel S (k + 1))) :
    IsClosed F ↔ ∀ (d : Fin (k + 1)) (z : S.obj d.1),
      IsClosed { t : StdSimplex d.1 | skelQuotMap S k ⟨⟨d, z⟩, t⟩ ∈ F } := by
  rw [(isQuotientMap_skelQuotMap S k).isClosed_preimage.symm, isClosed_sigma_iff]
  exact ⟨fun h d z => h ⟨d, z⟩, fun h ⟨d, z⟩ => h d z⟩

/-- Restriction of a quotient map to the preimage of a closed set is a quotient map. -/
lemma isQuotientMap_restrict_closed {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {q : E → X} (hq : Topology.IsQuotientMap q) {B : Set X} (hB : IsClosed B) :
    Topology.IsQuotientMap (fun x : ↥(q ⁻¹' B) => (⟨q x.1, x.2⟩ : ↥B)) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨e, rfl⟩ := hq.surjective y
    exact ⟨⟨e, hy⟩, rfl⟩
  · intro F
    constructor
    · intro hF; exact hF.preimage ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
    · intro hpre
      have hB_pre : IsClosed (q ⁻¹' B) := hB.preimage hq.continuous
      have hE_closed : IsClosed ((Subtype.val : ↥(q ⁻¹' B) → E) '' ((fun x : ↥(q ⁻¹' B) =>
          (⟨q x.1, x.2⟩ : ↥B)) ⁻¹' F)) :=
        (Topology.IsClosedEmbedding.subtypeVal hB_pre).isClosedMap _ hpre
      have hEq : q ⁻¹' ((Subtype.val : ↥B → X) '' F) =
          (Subtype.val : ↥(q ⁻¹' B) → E) '' ((fun x : ↥(q ⁻¹' B) =>
            (⟨q x.1, x.2⟩ : ↥B)) ⁻¹' F) := by
        ext e
        simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨y, hyB, hyF, hqe⟩
          refine ⟨e, by rw [← hqe]; exact hyB, ?_, rfl⟩
          change (⟨q e, _⟩ : ↥B) ∈ F
          convert hyF using 1; exact Subtype.ext hqe.symm
        · rintro ⟨e', he'B, he'F, rfl⟩
          exact ⟨q e', he'B, he'F, rfl⟩
      have hX_closed : IsClosed ((Subtype.val : ↥B → X) '' F) := by
        rw [← hq.isClosed_preimage, hEq]; exact hE_closed
      have hF_eq : (Subtype.val : ↥B → X) ⁻¹' (Subtype.val '' F) = F :=
        Set.preimage_image_eq F Subtype.val_injective
      rw [← hF_eq]
      exact hX_closed.preimage continuous_subtype_val

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc
