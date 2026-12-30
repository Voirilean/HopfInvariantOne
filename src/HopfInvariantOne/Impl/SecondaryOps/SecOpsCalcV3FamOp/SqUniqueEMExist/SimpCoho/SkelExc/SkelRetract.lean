import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.SkelCollar

/-!
# Skeletal Collar Deformation Retraction

Proves `isDeformRetract_skelCollar`: `skelSub S k` is a strong deformation retract
of `skelCollar S k` inside `skel S (k + 1)`, by gluing the cellwise barycentric
radial homotopy along the quotient map `skelQuotMap S k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm

private noncomputable def skelRetractFun (S : SimpSet) (k : ℕ) (p : ↥(skelCollar S k)) :
    ↥(skelSub S k) := by
  classical
  exact if hp : p.1 ∈ skelSub S k then ⟨p.1, hp⟩
    else
      let c := cellCoords S k p.1 hp
      let ht : c.2 ∈ cellCollar k := cellCoords_mem_collar S k p.1 hp p.2
      ⟨charMapInSkel S k c.1.1 (radialProjVal c.2 ht),
        charMapInSkel_mapsTo_bdry S k c.1.1 (radialProjVal_mem_bdry c.2 ht)⟩

private noncomputable def skelHomotopyFun (S : SimpSet) (k : ℕ)
    (q : unitInterval × ↥(skelCollar S k)) : ↥(skelCollar S k) := by
  classical
  exact if hp : q.2.1 ∈ skelSub S k then q.2
    else
      let c := cellCoords S k q.2.1 hp
      let ht : c.2 ∈ cellCollar k := cellCoords_mem_collar S k q.2.1 hp q.2.2
      ⟨charMapInSkel S k c.1.1 (radialHomotopyVal c.2 ht q.1),
        (charMapInSkel_mem_skelCollar_iff S c.1 _).mpr
          (radialHomotopyVal_mem_collar c.2 ht q.1)⟩

private lemma skelRetractFun_on_cell (S : SimpSet) (k : ℕ) (x : NonDeg S k) (t : StdSimplex k)
    (ht : t ∈ cellCollar k) :
    skelRetractFun S k ⟨charMapInSkel S k x.1 t,
      (charMapInSkel_mem_skelCollar_iff S x t).mpr ht⟩ =
    ⟨charMapInSkel S k x.1 (radialProjVal t ht),
      charMapInSkel_mapsTo_bdry S k x.1 (radialProjVal_mem_bdry t ht)⟩ := by
  classical
  unfold skelRetractFun
  split_ifs with hp
  · have hbd : t ∈ stdSimplexBdry k := by
      by_contra hnot
      have ht' := (not_mem_stdSimplexBdry_iff t).mp hnot
      have hdim : (normMap S (charMapInSkel S k x.1 t).1).dim = k := by
        change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x.1⟩, t⟩)).dim = k
        rw [normMap_mk_nondeg S x.1 x.2 t ht']
      exact (not_mem_skelSub_iff S k _).mpr hdim hp
    apply Subtype.ext
    dsimp only
    rw [radialProjVal_of_mem_bdry t hbd]
  · have hnot : t ∉ stdSimplexBdry k := fun hbd => hp (charMapInSkel_mapsTo_bdry S k x.1 hbd)
    have hc := charMapInSkel_cellCoords S k (charMapInSkel S k x.1 t) hp
    have hcbd := cellCoords_not_mem_bdry S k (charMapInSkel S k x.1 t) hp
    obtain ⟨hx, hteq⟩ := charMapInSkel_injective_on_int S hcbd hnot hc
    apply Subtype.ext; dsimp only; rw [hx]; congr 1; simp [hteq]

private lemma skelHomotopyFun_on_cell (S : SimpSet) (k : ℕ) (s : unitInterval)
    (x : NonDeg S k) (t : StdSimplex k) (ht : t ∈ cellCollar k) :
    skelHomotopyFun S k (s, ⟨charMapInSkel S k x.1 t,
      (charMapInSkel_mem_skelCollar_iff S x t).mpr ht⟩) =
    ⟨charMapInSkel S k x.1 (radialHomotopyVal t ht s),
      (charMapInSkel_mem_skelCollar_iff S x _).mpr (radialHomotopyVal_mem_collar t ht s)⟩ := by
  classical
  unfold skelHomotopyFun
  split_ifs with hp
  · have hbd : t ∈ stdSimplexBdry k := by
      by_contra hnot
      have ht' := (not_mem_stdSimplexBdry_iff t).mp hnot
      have hdim : (normMap S (charMapInSkel S k x.1 t).1).dim = k := by
        change (normMap S (Quot.mk (GeomRealRel S) ⟨⟨k, x.1⟩, t⟩)).dim = k
        rw [normMap_mk_nondeg S x.1 x.2 t ht']
      exact (not_mem_skelSub_iff S k _).mpr hdim hp
    apply Subtype.ext
    dsimp only
    rw [radialHomotopyVal_of_mem_bdry t hbd s]
  · have hnot : t ∉ stdSimplexBdry k := fun hbd => hp (charMapInSkel_mapsTo_bdry S k x.1 hbd)
    have hc := charMapInSkel_cellCoords S k (charMapInSkel S k x.1 t) hp
    have hcbd := cellCoords_not_mem_bdry S k (charMapInSkel S k x.1 t) hp
    obtain ⟨hx, hteq⟩ := charMapInSkel_injective_on_int S hcbd hnot hc
    apply Subtype.ext; dsimp only; rw [hx]; congr 1; simp [hteq]

private lemma isOpen_sigma_fst_eq {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (i : ι) :
    IsOpen { p : Σ j, X j | p.1 = i } := by
  rw [isOpen_sigma_iff]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · have : (Sigma.mk j ⁻¹' { p : Σ k, X k | p.1 = i }) = (∅ : Set (X j)) := by
      ext _; simp [hji]
    rw [this]; exact isOpen_empty

private lemma isQuotientMap_id_prod_unitInterval {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {q : A → B} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨Function.Surjective.prodMap Function.surjective_id hq.surjective, fun W => ⟨?_, ?_⟩⟩
  · intro hW
    exact hW.preimage (continuous_id.prodMap hq.continuous)
  · intro hpre
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨s, b⟩ hsb
    obtain ⟨a, rfl⟩ := hq.surjective b
    have hmem : (s, a) ∈ Prod.map id q ⁻¹' W := hsb
    obtain ⟨U, V, hU, hV, hsU, haV, hUV⟩ := isOpen_prod_iff.mp hpre s a hmem
    obtain ⟨K, hK_comp, hK_int, hKU⟩ := exists_compact_subset hU hsU
    let B0 : Set B := { b' | ∀ t ∈ K, (t, b') ∈ W }
    have hB0_open : IsOpen B0 := by
      rw [← hq.isOpen_preimage]
      rw [isOpen_iff_forall_mem_open]
      intro a' ha'
      have hKsub : K ×ˢ ({a'} : Set A) ⊆ Prod.map id q ⁻¹' W := by
        rintro ⟨t, x⟩ ⟨htK, rfl⟩
        exact ha' t htK
      obtain ⟨U', V', hU', hV', hKU', ha'V', hU'V'⟩ :=
        generalized_tube_lemma hK_comp isCompact_singleton hpre hKsub
      refine ⟨V', ?_, hV', ha'V' rfl⟩
      intro a'' ha'' t htK
      exact hU'V' (Set.mk_mem_prod (hKU' htK) ha'')
    refine ⟨interior K ×ˢ B0, ?_, isOpen_interior.prod hB0_open,
      ⟨hK_int, fun t htK => hUV (Set.mk_mem_prod (hKU htK) haV)⟩⟩
    rintro ⟨t, b'⟩ ⟨ht, hb'⟩
    exact hb' t (interior_subset ht)

private lemma continuous_on_sigma_subtype {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {P : Set (Σ i, X i)} {Y : Type*} [TopologicalSpace Y]
    {f : ↥P → Y}
    (hf : ∀ i : ι, Continuous (fun t : ↥{ x : X i | (⟨i, x⟩ : Σ j, X j) ∈ P } =>
      f ⟨⟨i, t.1⟩, t.2⟩)) :
    Continuous f := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨⟨i, x⟩, hx⟩ hpW
  let U : Set ↥P := { p | p.1.1 = i }
  have hU_open : IsOpen U := (isOpen_sigma_fst_eq i).preimage continuous_subtype_val
  let toSlice : ↥U → ↥{ y : X i | (⟨i, y⟩ : Σ j, X j) ∈ P } :=
    fun ⟨⟨⟨j, y⟩, hy⟩, hji⟩ => by cases hji; exact ⟨y, hy⟩
  have htoSlice_cont : Continuous toSlice := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : Continuous (Sigma.mk i ∘ fun p : ↥U => (toSlice p).1) := by
      have heq : (Sigma.mk i ∘ fun p : ↥U => (toSlice p).1) = fun p : ↥U => p.1.1 := by
        funext ⟨⟨⟨j, y⟩, hy⟩, hji⟩; cases hji; rfl
      rw [heq]; exact continuous_subtype_val.comp continuous_subtype_val
    exact (Topology.IsEmbedding.sigmaMk (i := i)).continuous_iff.mpr hcomp
  have hcontU : Continuous (fun p : ↥U => f p.1) := by
    have heq : (fun p : ↥U => f p.1) = (fun t => f ⟨⟨i, t.1⟩, t.2⟩) ∘ toSlice := by
      funext ⟨⟨⟨j, y⟩, hy⟩, hji⟩; cases hji; rfl
    rw [heq]; exact (hf i).comp htoSlice_cont
  refine ⟨Subtype.val '' ((fun p : ↥U => f p.1) ⁻¹' W), ?_, ?_, ?_⟩
  · rintro _ ⟨q, hqW, rfl⟩; exact hqW
  · exact hU_open.isOpenMap_subtype_val _ (hW.preimage hcontU)
  · exact ⟨⟨⟨⟨i, x⟩, hx⟩, rfl⟩, hpW, rfl⟩

private lemma continuous_on_unitInterval_prod_sigma_subtype {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {P : Set (Σ i, X i)} {Y : Type*} [TopologicalSpace Y]
    {f : unitInterval × ↥P → Y}
    (hf : ∀ i : ι, Continuous (fun q : unitInterval × ↥{ x : X i | (⟨i, x⟩ : Σ j, X j) ∈ P } =>
      f (q.1, ⟨⟨i, q.2.1⟩, q.2.2⟩))) :
    Continuous f := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, ⟨⟨i, x⟩, hx⟩⟩ hqW
  let U : Set (unitInterval × ↥P) := Set.univ ×ˢ { p : ↥P | p.1.1 = i }
  have hU_open : IsOpen U :=
    isOpen_univ.prod ((isOpen_sigma_fst_eq i).preimage continuous_subtype_val)
  let toSlice : ↥U → unitInterval × ↥{ y : X i | (⟨i, y⟩ : Σ j, X j) ∈ P } :=
    fun ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, ⟨_, hji⟩⟩ => by cases hji; exact (t, ⟨y, hy⟩)
  have htoSlice_cont : Continuous toSlice := by
    refine Continuous.prod_mk ?_ (Continuous.subtype_mk ?_ _)
    · have heq : (fun q : ↥U => (toSlice q).1) = fun q : ↥U => q.1.1 := by
        funext ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, ⟨_, hji⟩⟩; cases hji; rfl
      rw [heq]; exact continuous_fst.comp continuous_subtype_val
    · have hcomp : Continuous (Sigma.mk i ∘ fun q : ↥U => (toSlice q).2.1) := by
        have heq : (Sigma.mk i ∘ fun q : ↥U => (toSlice q).2.1) = fun q : ↥U => q.1.2.1 := by
          funext ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, ⟨_, hji⟩⟩; cases hji; rfl
        rw [heq]; exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact (Topology.IsEmbedding.sigmaMk (i := i)).continuous_iff.mpr hcomp
  have hcontU : Continuous (fun q : ↥U => f q.1) := by
    have heq : (fun q : ↥U => f q.1) = (fun q => f (q.1, ⟨⟨i, q.2.1⟩, q.2.2⟩)) ∘ toSlice := by
      funext ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, ⟨_, hji⟩⟩; cases hji; rfl
    rw [heq]; exact (hf i).comp htoSlice_cont
  refine ⟨Subtype.val '' ((fun q : ↥U => f q.1) ⁻¹' W), ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hq
  · exact hU_open.isOpenMap_subtype_val _ (hW.preimage hcontU)
  · exact ⟨⟨(s, ⟨⟨i, x⟩, hx⟩), ⟨trivial, rfl⟩⟩, hqW, rfl⟩

/-- `skelSub S k` is a strong deformation retract of `skelCollar S k`. -/
theorem isDeformRetract_skelCollar (S : SimpSet) (k : ℕ) :
    IsDeformRetract (skelSub S k) (skelCollar S k) := by
  have hqB : Topology.IsQuotientMap
      (fun x : ↥(skelQuotMap S k ⁻¹' skelCollar S k) =>
        (⟨skelQuotMap S k x.1, x.2⟩ : ↥(skelCollar S k))) :=
    isQuotientMap_restrict_closed (isQuotientMap_skelQuotMap S k) (isClosed_skelCollar S k)
  have hr_cont : Continuous (skelRetractFun S k) := by
    rw [hqB.continuous_iff]
    refine continuous_on_sigma_subtype fun ⟨⟨d, hd⟩, z⟩ => ?_
    by_cases hdk : d < k
    · refine (((continuous_skelQuotMap S k).comp
        (continuous_sigmaMk.comp continuous_subtype_val)).subtype_mk
          (fun t => ⟨d, hdk, z, t.1, rfl⟩)).congr fun t => ?_
      dsimp only [Function.comp_apply]
      classical
      unfold skelRetractFun
      rw [dif_pos ⟨d, hdk, z, t.1, rfl⟩]
    · have hdeq : d = k := by omega
      subst hdeq
      by_cases hz : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S z
      · refine (((charMapInSkel S d z).continuous.comp continuous_subtype_val).subtype_mk
          (fun t => mem_skelSub_of_degenerate S z hz t.1)).congr fun t => ?_
        dsimp only [Function.comp_apply]
        classical
        unfold skelRetractFun
        have hmem : skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t.1⟩ ∈ skelSub S d :=
          mem_skelSub_of_degenerate S z hz t.1
        rw [dif_pos hmem]
        rfl
      · have hinc : Continuous (fun t : ↥{ t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollar S d } =>
            (⟨t.1, (charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ t.1).mp t.2⟩ : ↥(cellCollar d))) :=
          continuous_subtype_val.subtype_mk _
        refine (((charMapInSkel S d z).continuous.comp
          ((continuous_radialProjVal d).comp hinc)).subtype_mk
            (fun t => charMapInSkel_mapsTo_bdry S d z
              (radialProjVal_mem_bdry t.1 ((charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ t.1).mp t.2)))).congr
              fun t => ?_
        dsimp only [Function.comp_apply]
        exact (skelRetractFun_on_cell S d ⟨z, hz⟩ t.1
          ((charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ t.1).mp t.2)).symm
  have hH_cont : Continuous (skelHomotopyFun S k) := by
    have hqProd : Topology.IsQuotientMap
        (Prod.map (id : unitInterval → unitInterval)
          (fun x : ↥(skelQuotMap S k ⁻¹' skelCollar S k) =>
            (⟨skelQuotMap S k x.1, x.2⟩ : ↥(skelCollar S k)))) :=
      isQuotientMap_id_prod_unitInterval hqB
    rw [hqProd.continuous_iff]
    refine continuous_on_unitInterval_prod_sigma_subtype fun ⟨⟨d, hd⟩, z⟩ => ?_
    by_cases hdk : d < k
    · refine (((continuous_skelQuotMap S k).comp
        (continuous_sigmaMk.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
          (fun q => q.2.2)).congr fun q => ?_
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
      classical
      unfold skelHomotopyFun
      rw [dif_pos ⟨d, hdk, z, q.2.1, rfl⟩]
    · have hdeq : d = k := by omega
      subst hdeq
      by_cases hz : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit.IsDegenerate S z
      · refine (((continuous_skelQuotMap S d).comp
          (continuous_sigmaMk.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
            (fun q => q.2.2)).congr fun q => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        classical
        unfold skelHomotopyFun
        have hmem : skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, q.2.1⟩ ∈ skelSub S d :=
          mem_skelSub_of_degenerate S z hz q.2.1
        rw [dif_pos hmem]
      · have hinc : Continuous (fun q : unitInterval × ↥{ t : StdSimplex d | skelQuotMap S d ⟨⟨⟨d, hd⟩, z⟩, t⟩ ∈ skelCollar S d } =>
            (q.1, (⟨q.2.1, (charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ q.2.1).mp q.2.2⟩ : ↥(cellCollar d)))) :=
          continuous_fst.prod_mk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
        refine (((charMapInSkel S d z).continuous.comp
          ((continuous_radialHomotopyVal d).comp hinc)).subtype_mk
            (fun q => (charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ _).mpr
              (radialHomotopyVal_mem_collar q.2.1 _ q.1))).congr fun q => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        exact (skelHomotopyFun_on_cell S d q.1 ⟨z, hz⟩ q.2.1
          ((charMapInSkel_mem_skelCollar_iff S ⟨z, hz⟩ q.2.1).mp q.2.2)).symm
  let r : C(↥(skelCollar S k), ↥(skelSub S k)) := ⟨skelRetractFun S k, hr_cont⟩
  refine ⟨skelSub_subset_skelCollar S k, r, ?_, ⟨?_⟩⟩
  · intro x
    classical
    unfold r
    dsimp only [ContinuousMap.coe_mk, subIncl, skelRetractFun]
    rw [dif_pos x.2]
  · exact {
      toFun := skelHomotopyFun S k
      continuous_toFun := hH_cont
      map_zero_left := fun p => by
        classical
        dsimp only [ContinuousMap.comp_apply, subIncl, ContinuousMap.coe_mk, r]
        unfold skelHomotopyFun skelRetractFun
        by_cases hp : p.1 ∈ skelSub S k
        · rw [dif_pos hp, dif_pos hp]
        · rw [dif_neg hp, dif_neg hp]
          apply Subtype.ext; dsimp only; rw [radialHomotopyVal_zero]
      map_one_left := fun p => by
        classical
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.id_apply]
        unfold skelHomotopyFun
        by_cases hp : p.1 ∈ skelSub S k
        · rw [dif_pos hp]
        · rw [dif_neg hp]
          apply Subtype.ext; dsimp only; rw [radialHomotopyVal_one, charMapInSkel_cellCoords]
    }

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc
