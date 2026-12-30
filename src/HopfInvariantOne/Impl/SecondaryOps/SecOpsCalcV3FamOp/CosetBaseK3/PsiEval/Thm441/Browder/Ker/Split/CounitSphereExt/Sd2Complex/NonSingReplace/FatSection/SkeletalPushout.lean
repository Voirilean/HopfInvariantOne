import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.FatRealHEP

/-!
# Simplicial Disjoint Unions and Pushout Preservation

Establishes:
1. Disjoint union `sigmaSimpSet` and homeomorphisms `fatRealSigmaHomeo`, `geomRealSigmaHomeo`.
2. General preservation of levelwise simplicial pushouts (`SimpPushout`) by `FatReal` and `GeomReal`,
   including `descProd` via Whitehead's lemma `continuous_of_id_prod_quot`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact

/-- Disjoint union of a family of simplicial sets. -/
def sigmaSimpSet {I : Type} (F : I → SimpSet) : SimpSet where
  obj n := Σ i : I, (F i).obj n
  map α p := ⟨p.1, (F p.1).map α p.2⟩
  map_id p := Sigma.ext rfl (heq_of_eq ((F p.1).map_id p.2))
  map_comp α β p := Sigma.ext rfl (heq_of_eq ((F p.1).map_comp α β p.2))

/-- Levelwise coproduct of simplicial maps `F i → G i`. -/
def sigmaSimpMap {I : Type} {F G : I → SimpSet} (φ : ∀ i, SimpMap (F i) (G i)) :
    SimpMap (sigmaSimpSet F) (sigmaSimpSet G) where
  toFun n p := ⟨p.1, (φ p.1).toFun n p.2⟩
  naturality α p := Sigma.ext rfl (heq_of_eq ((φ p.1).naturality α p.2))

/-- `FatReal (sigmaSimpSet F) ≃ₜ Σ i, FatReal (F i)`. -/
def fatRealSigmaHomeo {I : Type} (F : I → SimpSet) :
    FatReal (sigmaSimpSet F) ≃ₜ Σ i : I, FatReal (F i) where
  toFun := Quot.lift
    (fun p : (Σ q : (Σ n : ℕ, (sigmaSimpSet F).obj n), StdSimplex q.1) =>
      (⟨p.1.2.1, Quot.mk (FatRealRel (F p.1.2.1)) ⟨⟨p.1.1, p.1.2.2⟩, p.2⟩⟩ : Σ i : I, FatReal (F i)))
    (by
      intro a b hab; cases hab with
      | glue α hα p t =>
        exact Sigma.ext rfl (heq_of_eq (Quot.sound (FatRealRel.glue α hα p.2 t))))
  invFun p := Quot.lift
    (fun q : (Σ s : (Σ n : ℕ, (F p.1).obj n), StdSimplex s.1) =>
      Quot.mk (FatRealRel (sigmaSimpSet F)) ⟨⟨q.1.1, ⟨p.1, q.1.2⟩⟩, q.2⟩)
    (by
      intro a b hab; cases hab with
      | glue α hα x t =>
        exact Quot.sound (FatRealRel.glue (A := sigmaSimpSet F) α hα ⟨p.1, x⟩ t)) p.2
  left_inv z := by obtain ⟨⟨⟨n, ⟨i, x⟩⟩, t⟩, rfl⟩ := Quot.exists_rep z; rfl
  right_inv p := by rcases p with ⟨i, z⟩; obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep z; rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun q => by
    have h1 : Continuous (fun t : StdSimplex q.1 =>
        (Quot.mk (FatRealRel (F q.2.1)) ⟨⟨q.1, q.2.2⟩, t⟩ : FatReal (F q.2.1))) :=
      continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun s : (Σ m : ℕ, (F q.2.1).obj m) => StdSimplex s.1)
          (i := ⟨q.1, q.2.2⟩))
    exact (continuous_sigmaMk (i := q.2.1)).comp h1)
  continuous_invFun := continuous_sigma_iff.mpr fun i => by
    dsimp only
    refine continuous_quot_lift _ (continuous_sigma_iff.mpr fun (s : Σ m : ℕ, (F i).obj m) => ?_)
    exact (continuous_quot_mk (r := FatRealRel (sigmaSimpSet F))).comp
      (continuous_sigmaMk (σ := fun q : (Σ m : ℕ, (sigmaSimpSet F).obj m) => StdSimplex q.1)
        (i := ⟨s.1, ⟨i, s.2⟩⟩))

/-- `GeomReal (sigmaSimpSet F) ≃ₜ Σ i, GeomReal (F i)`. -/
def geomRealSigmaHomeo {I : Type} (F : I → SimpSet) :
    GeomReal (sigmaSimpSet F) ≃ₜ Σ i : I, GeomReal (F i) where
  toFun := Quot.lift
    (fun p : (Σ q : (Σ n : ℕ, (sigmaSimpSet F).obj n), StdSimplex q.1) =>
      (⟨p.1.2.1, Quot.mk (GeomRealRel (F p.1.2.1)) ⟨⟨p.1.1, p.1.2.2⟩, p.2⟩⟩ : Σ i : I, GeomReal (F i)))
    (by
      intro a b hab; cases hab with
      | glue α p t =>
        exact Sigma.ext rfl (heq_of_eq (Quot.sound (GeomRealRel.glue α p.2 t))))
  invFun p := Quot.lift
    (fun q : (Σ s : (Σ n : ℕ, (F p.1).obj n), StdSimplex s.1) =>
      Quot.mk (GeomRealRel (sigmaSimpSet F)) ⟨⟨q.1.1, ⟨p.1, q.1.2⟩⟩, q.2⟩)
    (by
      intro a b hab; cases hab with
      | glue α x t =>
        exact Quot.sound (GeomRealRel.glue (S := sigmaSimpSet F) α ⟨p.1, x⟩ t)) p.2
  left_inv z := by obtain ⟨⟨⟨n, ⟨i, x⟩⟩, t⟩, rfl⟩ := Quot.exists_rep z; rfl
  right_inv p := by rcases p with ⟨i, z⟩; obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep z; rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun q => by
    have h1 : Continuous (fun t : StdSimplex q.1 =>
        (Quot.mk (GeomRealRel (F q.2.1)) ⟨⟨q.1, q.2.2⟩, t⟩ : GeomReal (F q.2.1))) :=
      continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun s : (Σ m : ℕ, (F q.2.1).obj m) => StdSimplex s.1)
          (i := ⟨q.1, q.2.2⟩))
    exact (continuous_sigmaMk (i := q.2.1)).comp h1)
  continuous_invFun := continuous_sigma_iff.mpr fun i => by
    dsimp only
    refine continuous_quot_lift _ (continuous_sigma_iff.mpr fun (s : Σ m : ℕ, (F i).obj m) => ?_)
    exact (continuous_quot_mk (r := GeomRealRel (sigmaSimpSet F))).comp
      (continuous_sigmaMk (σ := fun q : (Σ m : ℕ, (sigmaSimpSet F).obj m) => StdSimplex q.1)
        (i := ⟨s.1, ⟨i, s.2⟩⟩))

lemma fatRealProj_sigma_isHtpyEquiv {I : Type} (F : I → SimpSet)
    (hF : ∀ i, IsHtpyEquiv (fatRealProj (F i))) :
    IsHtpyEquiv (fatRealProj (sigmaSimpSet F)) := by
  let eF : C(FatReal (sigmaSimpSet F), Σ i, FatReal (F i)) := (fatRealSigmaHomeo F : C(_, _))
  let eG : C(Σ i, GeomReal (F i), GeomReal (sigmaSimpSet F)) := ((geomRealSigmaHomeo F).symm : C(_, _))
  have hcomp : fatRealProj (sigmaSimpSet F) =
      eG.comp ((sigmaMap fun i => fatRealProj (F i)).comp eF) := by
    ext z; obtain ⟨⟨⟨n, ⟨i, x⟩⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp [eF, eG, fatRealSigmaHomeo, geomRealSigmaHomeo, sigmaMap, fatRealProj]
  rw [hcomp]
  exact isHtpyEquiv_comp
    (isHtpyEquiv_comp (isHtpyEquiv_of_homeo (fatRealSigmaHomeo F))
      (isHtpyEquiv_sigma (fun i => fatRealProj (F i)) hF))
    (isHtpyEquiv_of_homeo (geomRealSigmaHomeo F).symm)

lemma geomReal_hep_sigma {I : Type} {F G : I → SimpSet} (φ : ∀ i, SimpMap (F i) (G i))
    (hφ : ∀ i, HasHEP (geomRealMap (φ i))) : HasHEP (geomRealMap (sigmaSimpMap φ)) := by
  intro Z _ f H h0
  let eF := geomRealSigmaHomeo F
  let eG := geomRealSigmaHomeo G
  have hcomm : ∀ z, geomRealMap (sigmaSimpMap φ) (eF.symm z) =
      eG.symm (sigmaMap (fun i => geomRealMap (φ i)) z) := by
    rintro ⟨i, z⟩; obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep z
    simp [eF, eG, geomRealSigmaHomeo, sigmaMap, geomRealMap, sigmaSimpMap]
  obtain ⟨H', hH'0, hH's⟩ := hasHEP_sigma (fun i => geomRealMap (φ i)) hφ Z
    (f.comp (eG.symm : C(_, _)))
    (H.comp (ContinuousMap.prodMk ContinuousMap.fst ((eF.symm : C(_, _)).comp ContinuousMap.snd)))
    (fun z => by change H (0, eF.symm z) = f (eG.symm _); rw [h0, hcomm])
  refine ⟨H'.comp (ContinuousMap.prodMk ContinuousMap.fst ((eG : C(_, _)).comp ContinuousMap.snd)),
    fun y => by change H' (0, eG y) = f y; rw [hH'0]; exact congrArg f (eG.symm_apply_apply y),
    fun r a => ?_⟩
  change H' (r, eG (geomRealMap (sigmaSimpMap φ) a)) = H (r, a)
  have ha : eG (geomRealMap (sigmaSimpMap φ) a) =
      sigmaMap (fun i => geomRealMap (φ i)) (eF a) := by
    have := hcomm (eF a); rw [eF.symm_apply_apply] at this
    rw [this, eG.apply_symm_apply]
  rw [ha, hH's]; change H (r, eF.symm (eF a)) = H (r, a); rw [eF.symm_apply_apply]

/-- Levelwise pushout square of simplicial sets. -/
structure SimpPushout {C A B P : SimpSet}
    (i : SimpMap C A) (f : SimpMap C B) (jB : SimpMap B P) (jA : SimpMap A P) : Prop where
  comm : ∀ n c, jA.toFun n (i.toFun n c) = jB.toFun n (f.toFun n c)
  jB_inj : ∀ n, Function.Injective (jB.toFun n)
  cover : ∀ n (p : P.obj n), (∃ b, jB.toFun n b = p) ∨ (∃ a, jA.toFun n a = p)
  disj : ∀ n (a : A.obj n) (b : B.obj n), jA.toFun n a = jB.toFun n b →
    ∃ c, i.toFun n c = a ∧ f.toFun n c = b
  jA_inj_out : ∀ n (a₁ a₂ : A.obj n), jA.toFun n a₁ = jA.toFun n a₂ →
    (∃ c, i.toFun n c = a₁) ∨ a₁ = a₂

/-- `FatReal` preserves `SimpPushout`. -/
noncomputable def SimpPushout.fatRealPushout {C A B P : SimpSet}
    {i : SimpMap C A} {f : SimpMap C B} {jB : SimpMap B P} {jA : SimpMap A P}
    (hp : SimpPushout i f jB jA) :
    PushoutData (fatRealMap f) (fatRealMap i) (fatRealMap jB) (fatRealMap jA) where
  comm c := by
    obtain ⟨⟨⟨n, c'⟩, t⟩, rfl⟩ := Quot.exists_rep c
    simp only [fatRealMap, ContinuousMap.coe_mk]
    exact congrArg (fun u => Quot.mk (FatRealRel P) ⟨⟨n, u⟩, t⟩) (hp.comm n c').symm
  desc := fun {Z} _ gB gA hsq => by
    classical
    let onSimp : ∀ n (p : P.obj n), StdSimplex n → Z := fun n p t =>
      if hb : ∃ b, jB.toFun n b = p then gB (Quot.mk (FatRealRel B) ⟨⟨n, Classical.choose hb⟩, t⟩)
      else gA (Quot.mk (FatRealRel A) ⟨⟨n, Classical.choose ((hp.cover n p).resolve_left hb)⟩, t⟩)
    have honB : ∀ n (b : B.obj n) t, onSimp n (jB.toFun n b) t = gB (Quot.mk (FatRealRel B) ⟨⟨n, b⟩, t⟩) := by
      intro n b t; have hb : ∃ b', jB.toFun n b' = jB.toFun n b := ⟨b, rfl⟩
      simp only [onSimp, dif_pos hb]; rw [hp.jB_inj n (Classical.choose_spec hb)]
    have honA : ∀ n (a : A.obj n) t, onSimp n (jA.toFun n a) t = gA (Quot.mk (FatRealRel A) ⟨⟨n, a⟩, t⟩) := by
      intro n a t; by_cases hb : ∃ b, jB.toFun n b = jA.toFun n a
      · obtain ⟨b, hba⟩ := hb; rw [← hba, honB]
        obtain ⟨c, hca, hcb⟩ := hp.disj n a b hba.symm
        have h := hsq (Quot.mk (FatRealRel C) ⟨⟨n, c⟩, t⟩)
        simp only [fatRealMap, ContinuousMap.coe_mk] at h
        rw [hca, hcb] at h; exact h
      · simp only [onSimp, dif_neg hb]
        have ha' := Classical.choose_spec ((hp.cover n (jA.toFun n a)).resolve_left hb)
        rcases hp.jA_inj_out n _ a ha' with ⟨c, hc⟩ | heq
        · exfalso; exact hb ⟨f.toFun n c, by rw [← hp.comm n c, hc, ha']⟩
        · rw [heq]
    let h_fun : FatReal P → Z := Quot.lift (fun q => onSimp q.1.1 q.1.2 q.2) (by
      intro x y hxy; cases hxy with
      | glue α hα p t =>
        dsimp only; rcases hp.cover _ p with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · rw [← jB.naturality α b, honB, honB]; exact congrArg gB (Quot.sound (FatRealRel.glue α hα b t))
        · rw [← jA.naturality α a, honA, honA]; exact congrArg gA (Quot.sound (FatRealRel.glue α hα a t)))
    have h_cont : Continuous h_fun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun s => by
      rcases hp.cover s.1 s.2 with ⟨b, hb⟩ | ⟨a, ha⟩
      · have heq : (fun t => onSimp s.1 s.2 t) = fun t => gB (Quot.mk (FatRealRel B) ⟨⟨s.1, b⟩, t⟩) :=
          funext fun t => by rw [← hb, honB]
        rw [heq]; exact gB.continuous.comp (continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun q : (Σ m : ℕ, B.obj m) => StdSimplex q.1) (i := ⟨s.1, b⟩)))
      · have heq : (fun t => onSimp s.1 s.2 t) = fun t => gA (Quot.mk (FatRealRel A) ⟨⟨s.1, a⟩, t⟩) :=
          funext fun t => by rw [← ha, honA]
        rw [heq]; exact gA.continuous.comp (continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun q : (Σ m : ℕ, A.obj m) => StdSimplex q.1) (i := ⟨s.1, a⟩))))
    refine ⟨⟨h_fun, h_cont⟩, fun b => ?_, fun a => ?_⟩
    · obtain ⟨⟨⟨n, b'⟩, t⟩, rfl⟩ := Quot.exists_rep b
      simp only [fatRealMap, ContinuousMap.coe_mk]; exact honB n b' t
    · obtain ⟨⟨⟨n, a'⟩, t⟩, rfl⟩ := Quot.exists_rep a
      simp only [fatRealMap, ContinuousMap.coe_mk]; exact honA n a' t
  descProd := fun {Z} _ hB hA hsq => by
    classical
    let onSimp : unitInterval → ∀ n (p : P.obj n), StdSimplex n → Z := fun r n p t =>
      if hb : ∃ b, jB.toFun n b = p then hB (r, Quot.mk (FatRealRel B) ⟨⟨n, Classical.choose hb⟩, t⟩)
      else hA (r, Quot.mk (FatRealRel A) ⟨⟨n, Classical.choose ((hp.cover n p).resolve_left hb)⟩, t⟩)
    have honB : ∀ r n (b : B.obj n) t,
        onSimp r n (jB.toFun n b) t = hB (r, Quot.mk (FatRealRel B) ⟨⟨n, b⟩, t⟩) := by
      intro r n b t; have hb : ∃ b', jB.toFun n b' = jB.toFun n b := ⟨b, rfl⟩
      simp only [onSimp, dif_pos hb]; rw [hp.jB_inj n (Classical.choose_spec hb)]
    have honA : ∀ r n (a : A.obj n) t,
        onSimp r n (jA.toFun n a) t = hA (r, Quot.mk (FatRealRel A) ⟨⟨n, a⟩, t⟩) := by
      intro r n a t; by_cases hb : ∃ b, jB.toFun n b = jA.toFun n a
      · obtain ⟨b, hba⟩ := hb; rw [← hba, honB]
        obtain ⟨c, hca, hcb⟩ := hp.disj n a b hba.symm
        have h := hsq r (Quot.mk (FatRealRel C) ⟨⟨n, c⟩, t⟩)
        simp only [fatRealMap, ContinuousMap.coe_mk] at h
        rw [hca, hcb] at h; exact h
      · simp only [onSimp, dif_neg hb]
        have ha' := Classical.choose_spec ((hp.cover n (jA.toFun n a)).resolve_left hb)
        rcases hp.jA_inj_out n _ a ha' with ⟨c, hc⟩ | heq
        · exfalso; exact hb ⟨f.toFun n c, by rw [← hp.comm n c, hc, ha']⟩
        · rw [heq]
    let H_fun : unitInterval × FatReal P → Z := fun q =>
      Quot.lift (fun s => onSimp q.1 s.1.1 s.1.2 s.2) (by
        intro x y hxy; cases hxy with
        | glue α hα p t =>
          dsimp only; rcases hp.cover _ p with ⟨b, rfl⟩ | ⟨a, rfl⟩
          · rw [← jB.naturality α b, honB, honB]
            exact congrArg (fun z => hB (q.1, z)) (Quot.sound (FatRealRel.glue α hα b t))
          · rw [← jA.naturality α a, honA, honA]
            exact congrArg (fun z => hA (q.1, z)) (Quot.sound (FatRealRel.glue α hα a t))) q.2
    have hH_cont : Continuous H_fun := by
      apply continuous_of_id_prod_quot
      let e := (Homeomorph.prodComm unitInterval
        (Σ s : (Σ n : ℕ, P.obj n), StdSimplex s.1)).trans Homeomorph.sigmaProdDistrib
      let g : (Σ s : (Σ n : ℕ, P.obj n), StdSimplex s.1 × unitInterval) → Z :=
        fun q => onSimp q.2.2 q.1.1 q.1.2 q.2.1
      have hg : Continuous g := continuous_sigma_iff.mpr fun s => by
        rcases hp.cover s.1 s.2 with ⟨b, hb⟩ | ⟨a, ha⟩
        · have heq : (fun p : StdSimplex s.1 × unitInterval => onSimp p.2 s.1 s.2 p.1) =
              fun p => hB (p.2, Quot.mk (FatRealRel B) ⟨⟨s.1, b⟩, p.1⟩) :=
            funext fun p => by rw [← hb, honB]
          rw [heq]; exact hB.continuous.comp (continuous_snd.prod_mk (continuous_quot_mk.comp
            ((continuous_sigmaMk (σ := fun q : (Σ m : ℕ, B.obj m) => StdSimplex q.1) (i := ⟨s.1, b⟩)).comp
              continuous_fst)))
        · have heq : (fun p : StdSimplex s.1 × unitInterval => onSimp p.2 s.1 s.2 p.1) =
              fun p => hA (p.2, Quot.mk (FatRealRel A) ⟨⟨s.1, a⟩, p.1⟩) :=
            funext fun p => by rw [← ha, honA]
          rw [heq]; exact hA.continuous.comp (continuous_snd.prod_mk (continuous_quot_mk.comp
            ((continuous_sigmaMk (σ := fun q : (Σ m : ℕ, A.obj m) => StdSimplex q.1) (i := ⟨s.1, a⟩)).comp
              continuous_fst)))
      have heq : (fun p : unitInterval × (Σ s : (Σ n : ℕ, P.obj n), StdSimplex s.1) =>
          H_fun (p.1, Quot.mk (FatRealRel P) p.2)) = g ∘ e := by ext ⟨r, ⟨s, t⟩⟩; rfl
      rw [heq]; exact hg.comp e.continuous
    refine ⟨⟨H_fun, hH_cont⟩, fun r b => ?_, fun r a => ?_⟩
    · obtain ⟨⟨⟨n, b'⟩, t⟩, rfl⟩ := Quot.exists_rep b
      simp only [fatRealMap, ContinuousMap.coe_mk]; exact honB r n b' t
    · obtain ⟨⟨⟨n, a'⟩, t⟩, rfl⟩ := Quot.exists_rep a
      simp only [fatRealMap, ContinuousMap.coe_mk]; exact honA r n a' t
  uniq := fun {Z} h₁ h₂ hB hA z => by
    obtain ⟨⟨⟨n, p⟩, t⟩, rfl⟩ := Quot.exists_rep z
    rcases hp.cover n p with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact hB (Quot.mk (FatRealRel B) ⟨⟨n, b⟩, t⟩)
    · exact hA (Quot.mk (FatRealRel A) ⟨⟨n, a⟩, t⟩)

/-- `GeomReal` preserves `SimpPushout`. -/
noncomputable def SimpPushout.geomRealPushout {C A B P : SimpSet}
    {i : SimpMap C A} {f : SimpMap C B} {jB : SimpMap B P} {jA : SimpMap A P}
    (hp : SimpPushout i f jB jA) :
    PushoutData (geomRealMap f) (geomRealMap i) (geomRealMap jB) (geomRealMap jA) where
  comm c := by
    obtain ⟨⟨⟨n, c'⟩, t⟩, rfl⟩ := Quot.exists_rep c
    simp only [geomRealMap, ContinuousMap.coe_mk]
    exact congrArg (fun u => Quot.mk (GeomRealRel P) ⟨⟨n, u⟩, t⟩) (hp.comm n c').symm
  desc := fun {Z} _ gB gA hsq => by
    classical
    let onSimp : ∀ n (p : P.obj n), StdSimplex n → Z := fun n p t =>
      if hb : ∃ b, jB.toFun n b = p then gB (Quot.mk (GeomRealRel B) ⟨⟨n, Classical.choose hb⟩, t⟩)
      else gA (Quot.mk (GeomRealRel A) ⟨⟨n, Classical.choose ((hp.cover n p).resolve_left hb)⟩, t⟩)
    have honB : ∀ n (b : B.obj n) t, onSimp n (jB.toFun n b) t = gB (Quot.mk (GeomRealRel B) ⟨⟨n, b⟩, t⟩) := by
      intro n b t; have hb : ∃ b', jB.toFun n b' = jB.toFun n b := ⟨b, rfl⟩
      simp only [onSimp, dif_pos hb]; rw [hp.jB_inj n (Classical.choose_spec hb)]
    have honA : ∀ n (a : A.obj n) t, onSimp n (jA.toFun n a) t = gA (Quot.mk (GeomRealRel A) ⟨⟨n, a⟩, t⟩) := by
      intro n a t; by_cases hb : ∃ b, jB.toFun n b = jA.toFun n a
      · obtain ⟨b, hba⟩ := hb; rw [← hba, honB]
        obtain ⟨c, hca, hcb⟩ := hp.disj n a b hba.symm
        have h := hsq (Quot.mk (GeomRealRel C) ⟨⟨n, c⟩, t⟩)
        simp only [geomRealMap, ContinuousMap.coe_mk] at h
        rw [hca, hcb] at h; exact h
      · simp only [onSimp, dif_neg hb]
        have ha' := Classical.choose_spec ((hp.cover n (jA.toFun n a)).resolve_left hb)
        rcases hp.jA_inj_out n _ a ha' with ⟨c, hc⟩ | heq
        · exfalso; exact hb ⟨f.toFun n c, by rw [← hp.comm n c, hc, ha']⟩
        · rw [heq]
    let h_fun : GeomReal P → Z := Quot.lift (fun q => onSimp q.1.1 q.1.2 q.2) (by
      intro x y hxy; cases hxy with
      | glue α p t =>
        dsimp only; rcases hp.cover _ p with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · rw [← jB.naturality α b, honB, honB]; exact congrArg gB (Quot.sound (GeomRealRel.glue α b t))
        · rw [← jA.naturality α a, honA, honA]; exact congrArg gA (Quot.sound (GeomRealRel.glue α a t)))
    have h_cont : Continuous h_fun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun s => by
      rcases hp.cover s.1 s.2 with ⟨b, hb⟩ | ⟨a, ha⟩
      · have heq : (fun t => onSimp s.1 s.2 t) = fun t => gB (Quot.mk (GeomRealRel B) ⟨⟨s.1, b⟩, t⟩) :=
          funext fun t => by rw [← hb, honB]
        rw [heq]; exact gB.continuous.comp (continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun q : (Σ m : ℕ, B.obj m) => StdSimplex q.1) (i := ⟨s.1, b⟩)))
      · have heq : (fun t => onSimp s.1 s.2 t) = fun t => gA (Quot.mk (GeomRealRel A) ⟨⟨s.1, a⟩, t⟩) :=
          funext fun t => by rw [← ha, honA]
        rw [heq]; exact gA.continuous.comp (continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun q : (Σ m : ℕ, A.obj m) => StdSimplex q.1) (i := ⟨s.1, a⟩))))
    refine ⟨⟨h_fun, h_cont⟩, fun b => ?_, fun a => ?_⟩
    · obtain ⟨⟨⟨n, b'⟩, t⟩, rfl⟩ := Quot.exists_rep b
      simp only [geomRealMap, ContinuousMap.coe_mk]; exact honB n b' t
    · obtain ⟨⟨⟨n, a'⟩, t⟩, rfl⟩ := Quot.exists_rep a
      simp only [geomRealMap, ContinuousMap.coe_mk]; exact honA n a' t
  descProd := fun {Z} _ hB hA hsq => by
    classical
    let onSimp : unitInterval → ∀ n (p : P.obj n), StdSimplex n → Z := fun r n p t =>
      if hb : ∃ b, jB.toFun n b = p then hB (r, Quot.mk (GeomRealRel B) ⟨⟨n, Classical.choose hb⟩, t⟩)
      else hA (r, Quot.mk (GeomRealRel A) ⟨⟨n, Classical.choose ((hp.cover n p).resolve_left hb)⟩, t⟩)
    have honB : ∀ r n (b : B.obj n) t,
        onSimp r n (jB.toFun n b) t = hB (r, Quot.mk (GeomRealRel B) ⟨⟨n, b⟩, t⟩) := by
      intro r n b t; have hb : ∃ b', jB.toFun n b' = jB.toFun n b := ⟨b, rfl⟩
      simp only [onSimp, dif_pos hb]; rw [hp.jB_inj n (Classical.choose_spec hb)]
    have honA : ∀ r n (a : A.obj n) t,
        onSimp r n (jA.toFun n a) t = hA (r, Quot.mk (GeomRealRel A) ⟨⟨n, a⟩, t⟩) := by
      intro r n a t; by_cases hb : ∃ b, jB.toFun n b = jA.toFun n a
      · obtain ⟨b, hba⟩ := hb; rw [← hba, honB]
        obtain ⟨c, hca, hcb⟩ := hp.disj n a b hba.symm
        have h := hsq r (Quot.mk (GeomRealRel C) ⟨⟨n, c⟩, t⟩)
        simp only [geomRealMap, ContinuousMap.coe_mk] at h
        rw [hca, hcb] at h; exact h
      · simp only [onSimp, dif_neg hb]
        have ha' := Classical.choose_spec ((hp.cover n (jA.toFun n a)).resolve_left hb)
        rcases hp.jA_inj_out n _ a ha' with ⟨c, hc⟩ | heq
        · exfalso; exact hb ⟨f.toFun n c, by rw [← hp.comm n c, hc, ha']⟩
        · rw [heq]
    let H_fun : unitInterval × GeomReal P → Z := fun q =>
      Quot.lift (fun s => onSimp q.1 s.1.1 s.1.2 s.2) (by
        intro x y hxy; cases hxy with
        | glue α p t =>
          dsimp only; rcases hp.cover _ p with ⟨b, rfl⟩ | ⟨a, rfl⟩
          · rw [← jB.naturality α b, honB, honB]
            exact congrArg (fun z => hB (q.1, z)) (Quot.sound (GeomRealRel.glue α b t))
          · rw [← jA.naturality α a, honA, honA]
            exact congrArg (fun z => hA (q.1, z)) (Quot.sound (GeomRealRel.glue α a t))) q.2
    have hH_cont : Continuous H_fun := by
      apply continuous_of_id_prod_quot
      let e := (Homeomorph.prodComm unitInterval
        (Σ s : (Σ n : ℕ, P.obj n), StdSimplex s.1)).trans Homeomorph.sigmaProdDistrib
      let g : (Σ s : (Σ n : ℕ, P.obj n), StdSimplex s.1 × unitInterval) → Z :=
        fun q => onSimp q.2.2 q.1.1 q.1.2 q.2.1
      have hg : Continuous g := continuous_sigma_iff.mpr fun s => by
        rcases hp.cover s.1 s.2 with ⟨b, hb⟩ | ⟨a, ha⟩
        · have heq : (fun p : StdSimplex s.1 × unitInterval => onSimp p.2 s.1 s.2 p.1) =
              fun p => hB (p.2, Quot.mk (GeomRealRel B) ⟨⟨s.1, b⟩, p.1⟩) :=
            funext fun p => by rw [← hb, honB]
          rw [heq]; exact hB.continuous.comp (continuous_snd.prod_mk (continuous_quot_mk.comp
            ((continuous_sigmaMk (σ := fun q : (Σ m : ℕ, B.obj m) => StdSimplex q.1) (i := ⟨s.1, b⟩)).comp
              continuous_fst)))
        · have heq : (fun p : StdSimplex s.1 × unitInterval => onSimp p.2 s.1 s.2 p.1) =
              fun p => hA (p.2, Quot.mk (GeomRealRel A) ⟨⟨s.1, a⟩, p.1⟩) :=
            funext fun p => by rw [← ha, honA]
          rw [heq]; exact hA.continuous.comp (continuous_snd.prod_mk (continuous_quot_mk.comp
            ((continuous_sigmaMk (σ := fun q : (Σ m : ℕ, A.obj m) => StdSimplex q.1) (i := ⟨s.1, a⟩)).comp
              continuous_fst)))
      have heq : (fun p : unitInterval × (Σ s : (Σ n : ℕ, P.obj n), StdSimplex s.1) =>
          H_fun (p.1, Quot.mk (GeomRealRel P) p.2)) = g ∘ e := by ext ⟨r, ⟨s, t⟩⟩; rfl
      rw [heq]; exact hg.comp e.continuous
    refine ⟨⟨H_fun, hH_cont⟩, fun r b => ?_, fun r a => ?_⟩
    · obtain ⟨⟨⟨n, b'⟩, t⟩, rfl⟩ := Quot.exists_rep b
      simp only [geomRealMap, ContinuousMap.coe_mk]; exact honB r n b' t
    · obtain ⟨⟨⟨n, a'⟩, t⟩, rfl⟩ := Quot.exists_rep a
      simp only [geomRealMap, ContinuousMap.coe_mk]; exact honA r n a' t
  uniq := fun {Z} h₁ h₂ hB hA z => by
    obtain ⟨⟨⟨n, p⟩, t⟩, rfl⟩ := Quot.exists_rep z
    rcases hp.cover n p with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact hB (Quot.mk (GeomRealRel B) ⟨⟨n, b⟩, t⟩)
    · exact hA (Quot.mk (GeomRealRel A) ⟨⟨n, a⟩, t⟩)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection
