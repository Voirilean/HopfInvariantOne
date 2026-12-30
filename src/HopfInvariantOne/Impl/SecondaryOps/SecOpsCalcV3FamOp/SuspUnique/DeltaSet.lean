import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.KSpace

/-!
# Generic Δ-sets, Δ-cohomology, and geometric realization

Unifies `DeltaReal X` and `KSpace n` under a common `DeltaSet` interface so that the
simplicial-to-singular cohomology isomorphism `retractCohom_bijective` applies uniformly
to both, with naturality under Δ-set morphisms (`classifyDeltaHom`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology

/-- A Δ-set (semi-simplicial set): sets of `q`-simplices with face maps satisfying the
simplicial identity `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j`. -/
structure DeltaSet where
  simplex : ℕ → Type
  face : ∀ {q : ℕ}, Fin (q + 2) → simplex (q + 1) → simplex q
  face_comp : ∀ {q : ℕ} {i j : Fin (q + 2)}, i ≤ j → ∀ s : simplex (q + 2),
    face i (face j.succ s) = face j (face i.castSucc s)

/-- A morphism of Δ-sets. -/
structure DeltaSetHom (D₁ D₂ : DeltaSet) where
  map : ∀ (q : ℕ), D₁.simplex q → D₂.simplex q
  map_face : ∀ {q : ℕ} (i : Fin (q + 2)) (s : D₁.simplex (q + 1)),
    map q (D₁.face i s) = D₂.face i (map (q + 1) s)

/-! ### Δ-cochains and Δ-cohomology over `ZMod 2` -/

/-- Mod 2 Δ-cochains on a Δ-set `D`. -/
abbrev DeltaCochain (D : DeltaSet) (q : ℕ) : Type :=
  D.simplex q → ZMod 2

/-- Coboundary operator `δ^q : C^q_Δ(D; ℤ₂) → C^{q+1}_Δ(D; ℤ₂)`. -/
def deltaCoboundary (D : DeltaSet) (q : ℕ) :
    DeltaCochain D q →ₗ[ZMod 2] DeltaCochain D (q + 1) where
  toFun φ s := ∑ i : Fin (q + 2), φ (D.face i s)
  map_add' _ _ := by ext s; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext s; simp [Finset.mul_sum]

/-- Pullback of Δ-cochains along a Δ-set morphism. -/
def deltaCochainPullback {D₁ D₂ : DeltaSet} (F : DeltaSetHom D₁ D₂) (q : ℕ) :
    DeltaCochain D₂ q →ₗ[ZMod 2] DeltaCochain D₁ q where
  toFun φ s := φ (F.map q s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma deltaCoboundary_pullback {D₁ D₂ : DeltaSet} (F : DeltaSetHom D₁ D₂) (q : ℕ)
    (φ : DeltaCochain D₂ q) :
    deltaCoboundary D₁ q (deltaCochainPullback F q φ) =
      deltaCochainPullback F (q + 1) (deltaCoboundary D₂ q φ) := by
  ext s
  simp only [deltaCoboundary, deltaCochainPullback, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [F.map_face]

/-- Fundamental identity `δ^{q+1} ∘ δ^q = 0` for Δ-cochains. -/
theorem deltaCoboundary_comp (D : DeltaSet) (q : ℕ) :
    (deltaCoboundary D (q + 1)).comp (deltaCoboundary D q) = 0 := by
  ext φ s
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, deltaCoboundary,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit :
      (∑ j : Fin (q + 3), ∑ i : Fin (q + 2), φ (D.face i (D.face j s))) =
      ∑ p : Fin (q + 3) × Fin (q + 2), φ (D.face p.2 (D.face p.1 s)) := by
    rw [Fintype.sum_prod_type]
  rw [hsplit]
  let S₁ := Finset.univ.filter (fun p : Fin (q + 3) × Fin (q + 2) => p.2.1 < p.1.1)
  let S₂ := Finset.univ.filter (fun p : Fin (q + 3) × Fin (q + 2) => ¬ p.2.1 < p.1.1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (q + 3) × Fin (q + 2) => p.2.1 < p.1.1)]
  have heq :
      (∑ p ∈ S₁, φ (D.face p.2 (D.face p.1 s))) =
      (∑ p ∈ S₂, φ (D.face p.2 (D.face p.1 s))) := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (by
        intro h0; have hlt := (Finset.mem_filter.mp hp).2; rw [h0] at hlt; simp at hlt)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.coe_castSucc, Fin.coe_pred]; omega
    · intro p₁ hp₁ p₂ hp₂ heq_pair
      have h1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
      rcases Prod.mk.inj heq_pair with ⟨ha, hb⟩
      ext
      · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · simpa [Fin.coe_castSucc] using congrArg Fin.val ha
    · intro p hp
      have hge : p.1.1 ≤ p.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hp).2
      refine ⟨(p.2.succ, ⟨p.1.1, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_succ]; omega
      · ext <;> simp
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
      let j : Fin (q + 2) := p.1.pred hpne
      have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
      have hij : p.2 ≤ j := by show p.2.1 ≤ p.1.1 - 1; omega
      have hface := D.face_comp hij s
      rw [hj] at hface
      rw [hface]
  rw [heq]
  exact CharTwo.add_self_eq_zero _

/-- Coboundary into the cocycle kernel. -/
def deltaCoboundaryToKer (D : DeltaSet) (q : ℕ) :
    DeltaCochain D q →ₗ[ZMod 2] LinearMap.ker (deltaCoboundary D (q + 1)) where
  toFun φ := ⟨deltaCoboundary D q φ, by
    change ((deltaCoboundary D (q + 1)).comp (deltaCoboundary D q)) φ = 0
    rw [deltaCoboundary_comp]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- Mod 2 Δ-cohomology `H^n_Δ(D; ℤ₂)`. -/
def DeltaCohomology (D : DeltaSet) : ℕ → Type
  | 0 => LinearMap.ker (deltaCoboundary D 0)
  | n + 1 => LinearMap.ker (deltaCoboundary D (n + 1)) ⧸
      LinearMap.range (deltaCoboundaryToKer D n)

instance instAddCommGroupDeltaCohomology (D : DeltaSet) :
    ∀ n : ℕ, AddCommGroup (DeltaCohomology D n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (deltaCoboundary D 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (deltaCoboundary D (n + 1)) ⧸ LinearMap.range (deltaCoboundaryToKer D n)))

instance instModuleDeltaCohomology (D : DeltaSet) :
    ∀ n : ℕ, Module (ZMod 2) (DeltaCohomology D n)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (deltaCoboundary D 0)))
  | n + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (deltaCoboundary D (n + 1)) ⧸ LinearMap.range (deltaCoboundaryToKer D n)))

/-- Quotient projection sending a Δ-cocycle to its Δ-cohomology class. -/
def toDeltaCohomology (D : DeltaSet) :
    ∀ n : ℕ, LinearMap.ker (deltaCoboundary D n) →ₗ[ZMod 2] DeltaCohomology D n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (deltaCoboundaryToKer D n))

/-- Induced map `F* : H^n_Δ(D₂; ℤ₂) → H^n_Δ(D₁; ℤ₂)` for a Δ-set morphism `F`. -/
def deltaCohomMap {D₁ D₂ : DeltaSet} (F : DeltaSetHom D₁ D₂) :
    ∀ n : ℕ, DeltaCohomology D₂ n →ₗ[ZMod 2] DeltaCohomology D₁ n
  | 0 =>
      { toFun := fun φ => ⟨deltaCochainPullback F 0 φ.1, by
          change deltaCoboundary D₁ 0 (deltaCochainPullback F 0 φ.1) = 0
          rw [deltaCoboundary_pullback, φ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (deltaCoboundaryToKer D₂ n))
        ((toDeltaCohomology D₁ (n + 1)).comp
          ({ toFun := fun φ => ⟨deltaCochainPullback F (n + 1) φ.1, by
              change deltaCoboundary D₁ (n + 1) (deltaCochainPullback F (n + 1) φ.1) = 0
              rw [deltaCoboundary_pullback, φ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; rfl } :
            LinearMap.ker (deltaCoboundary D₂ (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (deltaCoboundary D₁ (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨deltaCochainPullback F n ψ, ?_⟩
          apply Subtype.ext
          exact deltaCoboundary_pullback F n ψ)

/-! ### Geometric realization of a Δ-set and natural cohomology restriction -/

abbrev DeltaSetPre (D : DeltaSet) : Type :=
  Σ (q : ℕ), DiscreteIdx (D.simplex q) × StdSimplex q

inductive DeltaSetRel (D : DeltaSet) : DeltaSetPre D → DeltaSetPre D → Prop
  | face (q : ℕ) (s : D.simplex (q + 1)) (i : Fin (q + 2)) (t : StdSimplex q) :
      DeltaSetRel D ⟨q, ⟨D.face i s⟩, t⟩ ⟨q + 1, ⟨s⟩, faceMap i t⟩

/-- Geometric realization `|D|` of a Δ-set `D`. -/
def DeltaSetReal (D : DeltaSet) : Type :=
  Quot (DeltaSetRel D)

instance instTopologicalSpaceDeltaSetReal (D : DeltaSet) :
    TopologicalSpace (DeltaSetReal D) :=
  inferInstanceAs (TopologicalSpace (Quot (DeltaSetRel D)))

/-- Canonical `q`-simplex `Δ^q → |D|` for `s : D.simplex q`. -/
noncomputable def deltaSetLift (D : DeltaSet) (q : ℕ) (s : D.simplex q) :
    SingSimplex (DeltaSetReal D) q where
  toFun t := Quot.mk (DeltaSetRel D) ⟨q, ⟨s⟩, t⟩
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prod_mk continuous_id))

lemma deltaSetLift_comp_faceMap (D : DeltaSet) (q : ℕ)
    (s : D.simplex (q + 1)) (i : Fin (q + 2)) :
    (deltaSetLift D (q + 1) s).comp (faceMap i) = deltaSetLift D q (D.face i s) := by
  ext t
  exact (Quot.sound (DeltaSetRel.face q s i t)).symm

/-- Continuous map `|D₁| → |D₂|` induced by a Δ-set morphism `F : D₁ → D₂`. -/
noncomputable def deltaSetRealMap {D₁ D₂ : DeltaSet} (F : DeltaSetHom D₁ D₂) :
    C(DeltaSetReal D₁, DeltaSetReal D₂) where
  toFun := Quot.lift
    (fun p : DeltaSetPre D₁ => Quot.mk (DeltaSetRel D₂) ⟨p.1, ⟨F.map p.1 p.2.1.val⟩, p.2.2⟩)
    (by
      intro a b h
      cases h with
      | face q s i t =>
        dsimp only
        rw [F.map_face]
        exact Quot.sound (DeltaSetRel.face q (F.map (q + 1) s) i t))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine continuous_sigma (fun q => ?_)
    refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
    have h1 : Continuous (fun d : DiscreteIdx (D₁.simplex q) =>
        DiscreteIdx.mk (F.map q d.val)) := continuous_of_discreteTopology
    exact (h1.comp continuous_fst).prod_mk continuous_snd

/-- Cochain restriction `C^n(|D|; ℤ₂) → C^n_Δ(D; ℤ₂)`. -/
noncomputable def deltaSetRetractCochain (D : DeltaSet) (n : ℕ) :
    SingCochain (DeltaSetReal D) n →ₗ[ZMod 2] DeltaCochain D n where
  toFun φ s := φ (deltaSetLift D n s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma deltaSetRetractCochain_coboundary (D : DeltaSet) (n : ℕ)
    (φ : SingCochain (DeltaSetReal D) n) :
    deltaCoboundary D n (deltaSetRetractCochain D n φ) =
      deltaSetRetractCochain D (n + 1) (coboundary (DeltaSetReal D) n φ) := by
  ext s
  simp only [deltaCoboundary, coboundary, deltaSetRetractCochain,
    LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [deltaSetLift_comp_faceMap]

/-- Cohomology restriction `H^n(|D|; ℤ₂) → H^n_Δ(D; ℤ₂)`. -/
noncomputable def deltaSetRetractCohom (D : DeltaSet) :
    ∀ n : ℕ, SingCohomology (DeltaSetReal D) n →ₗ[ZMod 2] DeltaCohomology D n
  | 0 =>
      { toFun := fun φ => ⟨deltaSetRetractCochain D 0 φ.1, by
          change deltaCoboundary D 0 (deltaSetRetractCochain D 0 φ.1) = 0
          rw [deltaSetRetractCochain_coboundary, φ.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer (DeltaSetReal D) n))
        ((toDeltaCohomology D (n + 1)).comp
          ({ toFun := fun φ => ⟨deltaSetRetractCochain D (n + 1) φ.1, by
              change deltaCoboundary D (n + 1) (deltaSetRetractCochain D (n + 1) φ.1) = 0
              rw [deltaSetRetractCochain_coboundary, φ.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; rfl } :
            LinearMap.ker (coboundary (DeltaSetReal D) (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (deltaCoboundary D (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨deltaSetRetractCochain D n ψ, ?_⟩
          apply Subtype.ext
          exact deltaSetRetractCochain_coboundary D n ψ)

/-- Naturality of `deltaSetRetractCohom` under Δ-set morphisms. -/
theorem deltaSetRetractCohom_natural {D₁ D₂ : DeltaSet} (F : DeltaSetHom D₁ D₂)
    (n : ℕ) (x : SingCohomology (DeltaSetReal D₂) n) :
    deltaSetRetractCohom D₁ n (cohomologyMap (deltaSetRealMap F) n x) =
      deltaCohomMap F n (deltaSetRetractCohom D₂ n x) := by
  cases n with
  | zero =>
    apply Subtype.ext; ext s; rfl
  | succ n =>
    induction x using Submodule.Quotient.induction_on with
    | H φ =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
