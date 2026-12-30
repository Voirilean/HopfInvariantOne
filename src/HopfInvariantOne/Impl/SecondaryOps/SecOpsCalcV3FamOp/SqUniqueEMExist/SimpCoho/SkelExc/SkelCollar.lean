import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.SkelTopo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.Collar

/-!
# Skeletal Collar and Excised Cell Homeomorphism

Inside `skel S (k + 1)`:
1. Defines the closed collar `skelCollar S k` and open collar `skelCollarOpen S k` around
   `skelSub S k`, proving `IsClosed (skelCollar S k)` and
   `closure (skelSub S k) ⊆ interior (skelCollar S k)`.
2. Constructs normal-form cell coordinates `cellCoords` on `skel S (k + 1) \ skelSub S k`.
3. Constructs the homeomorphism
   `skelExcisedHomeo S k : (Σ x : NonDeg S k, (stdSimplexBdry k)ᶜ) ≃ₜ (skelSub S k)ᶜ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

/-- Closed collar of `skelSub S k` inside `skel S (k + 1)`. -/
def skelCollar (S : SimpSet) (k : ℕ) : Set (skel S (k + 1)) :=
  skelSub S k ∪ ⋃ x : NonDeg S k, charMapInSkel S k x.1 '' cellCollar k

/-- Open collar of `skelSub S k` inside `skel S (k + 1)`. -/
def skelCollarOpen (S : SimpSet) (k : ℕ) : Set (skel S (k + 1)) :=
  skelSub S k ∪ ⋃ x : NonDeg S k, charMapInSkel S k x.1 '' cellCollarOpen k

lemma skelSub_subset_skelCollarOpen (S : SimpSet) (k : ℕ) :
    skelSub S k ⊆ skelCollarOpen S k :=
  Set.subset_union_left

lemma skelCollarOpen_subset_skelCollar (S : SimpSet) (k : ℕ) :
    skelCollarOpen S k ⊆ skelCollar S k :=
  Set.union_subset_union_right _ (Set.iUnion_mono fun _ =>
    Set.image_mono (cellCollarOpen_subset_cellCollar k))

lemma skelSub_subset_skelCollar (S : SimpSet) (k : ℕ) :
    skelSub S k ⊆ skelCollar S k :=
  Set.subset_union_left

lemma charMapInSkel_injective_on_int (S : SimpSet) {k : ℕ}
    {x y : NonDeg S k} {t s : StdSimplex k}
    (ht : t ∉ stdSimplexBdry k) (hs : s ∉ stdSimplexBdry k)
    (heq : charMapInSkel S k x.1 t = charMapInSkel S k y.1 s) :
    x = y ∧ t = s := by
  rcases x with ⟨xv, xnd⟩
  rcases y with ⟨yv, ynd⟩
  have ht' := (not_mem_stdSimplexBdry_iff t).mp ht
  have hs' := (not_mem_stdSimplexBdry_iff s).mp hs
  have h1 := normMap_mk_nondeg S xv xnd t ht'
  have h2 := normMap_mk_nondeg S yv ynd s hs'
  have hnorm : (⟨k, xv, xnd, t, ht'⟩ : NDPoint S) = ⟨k, yv, ynd, s, hs'⟩ := by
    rw [← h1, ← h2]
    exact congrArg (normMap S) (congrArg Subtype.val heq)
  cases hnorm
  exact ⟨rfl, rfl⟩

lemma charMapInSkel_mem_skelCollar_iff (S : SimpSet) {k : ℕ} (x : NonDeg S k) (t : StdSimplex k) :
    charMapInSkel S k x.1 t ∈ skelCollar S k ↔ t ∈ cellCollar k := by
  constructor
  · intro hmem
    by_cases hbd : t ∈ stdSimplexBdry k
    · exact stdSimplexBdry_subset_cellCollar k hbd
    · have ht := (not_mem_stdSimplexBdry_iff t).mp hbd
      have hnot_sub : charMapInSkel S k x.1 t ∉ skelSub S k := by
        rw [not_mem_skelSub_iff]
        change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x.1⟩, t⟩)).dim = k
        rw [normMap_mk_nondeg S x.1 x.2 t ht]
      rcases hmem with hsub | huni
      · exact False.elim (hnot_sub hsub)
      · rw [Set.mem_iUnion] at huni
        rcases huni with ⟨y, s, hs_col, hys⟩
        by_cases hsbd : s ∈ stdSimplexBdry k
        · exact False.elim (hnot_sub (hys ▸ charMapInSkel_mapsTo_bdry S k y.1 hsbd))
        · obtain ⟨_, rfl⟩ := charMapInSkel_injective_on_int S hbd hsbd hys.symm
          exact hs_col
  · intro ht
    exact Or.inr (Set.mem_iUnion.mpr ⟨x, t, ht, rfl⟩)

lemma charMapInSkel_mem_skelCollarOpen_iff (S : SimpSet) {k : ℕ} (x : NonDeg S k)
    (t : StdSimplex k) :
    charMapInSkel S k x.1 t ∈ skelCollarOpen S k ↔ t ∈ cellCollarOpen k := by
  constructor
  · intro hmem
    by_cases hbd : t ∈ stdSimplexBdry k
    · exact stdSimplexBdry_subset_cellCollarOpen k hbd
    · have ht := (not_mem_stdSimplexBdry_iff t).mp hbd
      have hnot_sub : charMapInSkel S k x.1 t ∉ skelSub S k := by
        rw [not_mem_skelSub_iff]
        change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x.1⟩, t⟩)).dim = k
        rw [normMap_mk_nondeg S x.1 x.2 t ht]
      rcases hmem with hsub | huni
      · exact False.elim (hnot_sub hsub)
      · rw [Set.mem_iUnion] at huni
        rcases huni with ⟨y, s, hs_col, hys⟩
        by_cases hsbd : s ∈ stdSimplexBdry k
        · exact False.elim (hnot_sub (hys ▸ charMapInSkel_mapsTo_bdry S k y.1 hsbd))
        · obtain ⟨_, rfl⟩ := charMapInSkel_injective_on_int S hbd hsbd hys.symm
          exact hs_col
  · intro ht
    exact Or.inr (Set.mem_iUnion.mpr ⟨x, t, ht, rfl⟩)

lemma isClosed_skelCollar (S : SimpSet) (k : ℕ) : IsClosed (skelCollar S k) := by
  rw [isClosed_skel_iff]
  rintro ⟨d, hd⟩ z
  by_cases hdk : d < k
  · have hEq : { t : StdSimplex d | skelQuotMap S k ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollar S k } =
        Set.univ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact skelSub_subset_skelCollar S k ⟨d, hdk, z, t, rfl⟩
    rw [hEq]; exact isClosed_univ
  · have hdeq : d = k := by omega
    subst hdeq
    by_cases hz : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S z
    · have hEq : { t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollar S d } =
          Set.univ := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact skelSub_subset_skelCollar S d (mem_skelSub_of_degenerate S z hz t)
      rw [hEq]; exact isClosed_univ
    · have hEq : { t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollar S d } =
          cellCollar d := by
        ext t; exact charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ t
      rw [hEq]; exact isClosed_cellCollar d

lemma isOpen_skelCollarOpen (S : SimpSet) (k : ℕ) : IsOpen (skelCollarOpen S k) := by
  rw [isOpen_skel_iff]
  rintro ⟨d, hd⟩ z
  by_cases hdk : d < k
  · have hEq : { t : StdSimplex d | skelQuotMap S k ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollarOpen S k } =
        Set.univ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact skelSub_subset_skelCollarOpen S k ⟨d, hdk, z, t, rfl⟩
    rw [hEq]; exact isOpen_univ
  · have hdeq : d = k := by omega
    subst hdeq
    by_cases hz : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S z
    · have hEq : { t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollarOpen S d } =
          Set.univ := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact skelSub_subset_skelCollarOpen S d (mem_skelSub_of_degenerate S z hz t)
      rw [hEq]; exact isOpen_univ
    · have hEq : { t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollarOpen S d } =
          cellCollarOpen d := by
        ext t; exact charMapInSkel_mem_skelCollarOpen_iff S ⟨z, hz⟩ t
      rw [hEq]; exact isOpen_cellCollarOpen d

lemma closure_skelSub_subset_interior_skelCollar (S : SimpSet) (k : ℕ) :
    closure (skelSub S k) ⊆ interior (skelCollar S k) := by
  rw [(isClosed_skelSub S k).closure_eq]
  exact (skelSub_subset_skelCollarOpen S k).trans
    (interior_maximal (skelCollarOpen_subset_skelCollar S k) (isOpen_skelCollarOpen S k))

/-! ### Normal-form coordinates on `skel S (k + 1) \ skelSub S k` -/

noncomputable def ndPointToCoords {S : SimpSet} {k : ℕ} (q : NDPoint S) (hq : q.dim = k) :
    NonDeg S k × StdSimplex k := by
  rcases q with ⟨d, sx, hnd, pt, hpos⟩
  dsimp only at hq
  subst hq
  exact (⟨sx, hnd⟩, pt)

noncomputable def cellCoords (S : SimpSet) (k : ℕ) (p : skel S (k + 1))
    (hp : p ∉ skelSub S k) : NonDeg S k × StdSimplex k :=
  ndPointToCoords (normMap S p.1) ((not_mem_skelSub_iff S k p).mp hp)

lemma charMapInSkel_cellCoords (S : SimpSet) (k : ℕ) (p : skel S (k + 1))
    (hp : p ∉ skelSub S k) :
    charMapInSkel S k (cellCoords S k p hp).1.1 (cellCoords S k p hp).2 = p := by
  apply Subtype.ext
  have hmk := mk_normMap S p.1
  dsimp only [cellCoords, charMapInSkel]
  generalize_proofs hq
  generalize hnorm : normMap S p.1 = q at hq hmk
  rcases q with ⟨d, sx, hnd, pt, hpos⟩
  dsimp only at hq hmk
  subst hq
  exact hmk

lemma cellCoords_not_mem_bdry (S : SimpSet) (k : ℕ) (p : skel S (k + 1))
    (hp : p ∉ skelSub S k) :
    (cellCoords S k p hp).2 ∉ stdSimplexBdry k := by
  intro hbd
  have hsub := charMapInSkel_mapsTo_bdry S k (cellCoords S k p hp).1.1 hbd
  rw [charMapInSkel_cellCoords] at hsub
  exact hp hsub

lemma cellCoords_mem_collar (S : SimpSet) (k : ℕ) (p : skel S (k + 1))
    (hp : p ∉ skelSub S k) (hcol : p ∈ skelCollar S k) :
    (cellCoords S k p hp).2 ∈ cellCollar k := by
  rw [← charMapInSkel_mem_skelCollar_iff S (cellCoords S k p hp).1, charMapInSkel_cellCoords]
  exact hcol

/-! ### Homeomorphism between punctured cells and `skel S (k + 1) \ skelSub S k` -/

/-- Homeomorphism identifying `Σ x : NonDeg S k, (stdSimplexBdry k)ᶜ` with
`(skelSub S k)ᶜ` inside `skel S (k + 1)`. -/
noncomputable def skelExcisedHomeo (S : SimpSet) (k : ℕ) :
    (Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) ≃ₜ
      ↥((skelSub S k)ᶜ : Set (skel S (k + 1))) where
  toFun p := ⟨charMapInSkel S k p.1.1 p.2.1, by
    rw [Set.mem_compl_iff, not_mem_skelSub_iff]
    have ht := (not_mem_stdSimplexBdry_iff p.2.1).mp p.2.2
    change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, p.1.1⟩, p.2.1⟩)).dim = k
    rw [normMap_mk_nondeg S p.1.1 p.1.2 p.2.1 ht]⟩
  invFun p :=
    let c := cellCoords S k p.1 p.2
    ⟨c.1, ⟨c.2, cellCoords_not_mem_bdry S k p.1 p.2⟩⟩
  left_inv p := by
    rcases p with ⟨x, ⟨t, ht⟩⟩
    dsimp only
    have hp : charMapInSkel S k x.1 t ∉ skelSub S k := by
      rw [not_mem_skelSub_iff]
      have ht' := (not_mem_stdSimplexBdry_iff t).mp ht
      change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x.1⟩, t⟩)).dim = k
      rw [normMap_mk_nondeg S x.1 x.2 t ht']
    have hc := charMapInSkel_cellCoords S k (charMapInSkel S k x.1 t) hp
    have hcbd := cellCoords_not_mem_bdry S k (charMapInSkel S k x.1 t) hp
    obtain ⟨hx, hteq⟩ := charMapInSkel_injective_on_int S hcbd ht hc
    exact Sigma.ext hx (heq_of_eq (Subtype.ext hteq))
  right_inv p := Subtype.ext (charMapInSkel_cellCoords S k p.1 p.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_sigma_iff]
    intro x
    exact (charMapInSkel S k x.1).continuous.comp continuous_subtype_val
  continuous_invFun := by
    rw [continuous_def]
    intro W hW
    let mkX : NonDeg S k → ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) →
        (Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) :=
      fun x t => ⟨x, t⟩
    let V : Set (skel S (k + 1)) :=
      ⋃ x : NonDeg S k, charMapInSkel S k x.1 ''
        ((Subtype.val : ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)) → StdSimplex k) ''
          (mkX x ⁻¹' W))
    have hV_open : IsOpen V := by
      rw [isOpen_skel_iff]
      rintro ⟨d, hd⟩ z
      by_cases hdk : d < k
      · have hEq : { t : StdSimplex d | skelQuotMap S k ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ V } = ∅ := by
          ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, ⟨x, rfl⟩, s, ⟨⟨s', hs'⟩, _, rfl⟩, hts⟩
          have hsub : skelQuotMap S k ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelSub S k := ⟨d, hdk, z, t, rfl⟩
          rw [← hts] at hsub
          have hs'_pos := (not_mem_stdSimplexBdry_iff s').mp hs'
          have hdim : (normMap S (charMapInSkel S k x.1 s').1).dim = k := by
            change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x.1⟩, s'⟩)).dim = k
            rw [normMap_mk_nondeg S x.1 x.2 s' hs'_pos]
          exact (not_mem_skelSub_iff S k _).mpr hdim hsub
        rw [hEq]; exact isOpen_empty
      · have hdeq : d = k := by omega
        subst hdeq
        by_cases hz : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S z
        · have hEq : { t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ V } = ∅ := by
            ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, ⟨x, rfl⟩, s, ⟨⟨s', hs'⟩, _, rfl⟩, hts⟩
            have hsub := mem_skelSub_of_degenerate S z hz t
            change skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelSub S d at hsub
            rw [← hts] at hsub
            have hs'_pos := (not_mem_stdSimplexBdry_iff s').mp hs'
            have hdim : (normMap S (charMapInSkel S d x.1 s').1).dim = d := by
              change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨d, x.1⟩, s'⟩)).dim = d
              rw [normMap_mk_nondeg S x.1 x.2 s' hs'_pos]
            exact (not_mem_skelSub_iff S d _).mpr hdim hsub
          rw [hEq]; exact isOpen_empty
        · have hEq : { t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ V } =
              (Subtype.val : ↥((stdSimplexBdry d)ᶜ : Set (StdSimplex d)) → StdSimplex d) ''
                (mkX ⟨z, hz⟩ ⁻¹' W) := by
            ext t
            simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage]
            constructor
            · intro htV
              rcases Set.mem_iUnion.mp htV with ⟨x, s, ⟨⟨s', hs'⟩, hs'W, rfl⟩, hts⟩
              have ht_not_bd : t ∉ stdSimplexBdry d := by
                intro hbd
                have hsub := charMapInSkel_mapsTo_bdry S d z hbd
                change skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelSub S d at hsub
                rw [← hts] at hsub
                have hs'_pos := (not_mem_stdSimplexBdry_iff s').mp hs'
                have hdim : (normMap S (charMapInSkel S d x.1 s').1).dim = d := by
                  change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨d, x.1⟩, s'⟩)).dim = d
                  rw [normMap_mk_nondeg S x.1 x.2 s' hs'_pos]
                exact (not_mem_skelSub_iff S d _).mpr hdim hsub
              have hts' : charMapInSkel S d x.1 s' = charMapInSkel S d (⟨z, hz⟩ : NonDeg S d).1 t :=
                hts
              obtain ⟨hx, hst⟩ := charMapInSkel_injective_on_int S hs' ht_not_bd hts'
              subst hx; subst hst
              exact ⟨⟨s', hs'⟩, hs'W, rfl⟩
            · rintro ⟨⟨s', hs'⟩, hs'W, rfl⟩
              exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, s', ⟨⟨s', hs'⟩, hs'W, rfl⟩, rfl⟩
          rw [hEq]
          have hW_x : IsOpen (mkX ⟨z, hz⟩ ⁻¹' W) := (isOpen_sigma_iff.mp hW) ⟨z, hz⟩
          exact (isClosed_stdSimplexBdry d).isOpen_compl.isOpenMap_subtype_val _ hW_x
    have hpre : (fun p : ↥((skelSub S k)ᶜ : Set (skel S (k + 1))) =>
        (⟨(cellCoords S k p.1 p.2).1,
          ⟨(cellCoords S k p.1 p.2).2, cellCoords_not_mem_bdry S k p.1 p.2⟩⟩ :
          Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k)))) ⁻¹' W =
        (Subtype.val : ↥((skelSub S k)ᶜ : Set (skel S (k + 1))) → skel S (k + 1)) ⁻¹' V := by
      ext p
      simp only [Set.mem_preimage]
      constructor
      · intro hpW
        refine Set.mem_iUnion.mpr ⟨(cellCoords S k p.1 p.2).1, (cellCoords S k p.1 p.2).2,
          ⟨⟨(cellCoords S k p.1 p.2).2, cellCoords_not_mem_bdry S k p.1 p.2⟩, hpW, rfl⟩,
          charMapInSkel_cellCoords S k p.1 p.2⟩
      · intro hpV
        rcases Set.mem_iUnion.mp hpV with ⟨x, s, ⟨⟨s', hs'⟩, hs'W, rfl⟩, hxp⟩
        have hc := charMapInSkel_cellCoords S k p.1 p.2
        have hcbd := cellCoords_not_mem_bdry S k p.1 p.2
        obtain ⟨hx, hst⟩ := charMapInSkel_injective_on_int S hcbd hs' (hc.trans hxp.symm)
        have heq : (⟨(cellCoords S k p.1 p.2).1,
            ⟨(cellCoords S k p.1 p.2).2, hcbd⟩⟩ :
            Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) = ⟨x, ⟨s', hs'⟩⟩ :=
          Sigma.ext hx (heq_of_eq (Subtype.ext hst))
        rw [heq]; exact hs'W
    rw [hpre]
    exact hV_open.preimage continuous_subtype_val

lemma skelExcisedHomeo_mem_collar_iff (S : SimpSet) (k : ℕ)
    (p : Σ _ : NonDeg S k, ↥((stdSimplexBdry k)ᶜ : Set (StdSimplex k))) :
    (skelExcisedHomeo S k p).1 ∈ skelCollar S k ↔ p.2.1 ∈ cellCollar k :=
  charMapInSkel_mem_skelCollar_iff S p.1 p.2.1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc
