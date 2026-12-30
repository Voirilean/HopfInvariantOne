import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE_EM_EXIST`

Constructs the concrete simplicial Eilenberg–MacLane model `emSimpSet n` (`K(ℤ₂, n)` as normalized
mod 2 `n`-cocycles on standard simplices) and its geometric realization `emSpace n = |emSimpSet n|`,
together with four independent proof obligations assembling into `Nonempty EMSpaceFamily`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux

/-- A simplicial set in `Type 0`. -/
structure SimpSet : Type 1 where
  obj : ℕ → Type
  map : ∀ {m n : ℕ}, (SimplexCategory.mk m ⟶ SimplexCategory.mk n) → obj n → obj m
  map_id : ∀ {n : ℕ} (x : obj n), map (𝟙 (SimplexCategory.mk n)) x = x
  map_comp : ∀ {k m n : ℕ} (f : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : obj n),
    map (f ≫ g) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SimpMap (S T : SimpSet) : Type where
  toFun : ∀ n : ℕ, S.obj n → T.obj n
  naturality : ∀ {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : S.obj n),
    toFun m (S.map α x) = T.map α (toFun n x)

/-- The singular simplicial set `Sing(X)` of a topological space `X`. -/
noncomputable def singSimpSet (X : Type) [TopologicalSpace X] : SimpSet where
  obj n := SingSimplex X n
  map α σ := σ.comp (SimplexCategory.toTop.map α)
  map_id σ := by
    ext t
    change σ ((SimplexCategory.toTop.map (𝟙 _)) t) = σ t
    rw [SimplexCategory.toTop.map_id]; rfl
  map_comp f g σ := by
    ext t
    change σ ((SimplexCategory.toTop.map (f ≫ g)) t) =
      σ ((SimplexCategory.toTop.map g) ((SimplexCategory.toTop.map f) t))
    rw [SimplexCategory.toTop.map_comp]; rfl

/-- Gluing relation for the geometric realization `|S|`. -/
inductive GeomRealRel (S : SimpSet) :
    (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) →
    (Σ p : (Σ n : ℕ, S.obj n), StdSimplex p.1) → Prop
  | glue {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
      (x : S.obj n) (t : StdSimplex m) :
      GeomRealRel S ⟨⟨m, S.map α x⟩, t⟩ ⟨⟨n, x⟩, SimplexCategory.toTop.map α t⟩

/-- The geometric realization `|S|` of a simplicial set `S`. -/
def GeomReal (S : SimpSet) : Type := Quot (GeomRealRel S)

instance instTopologicalSpaceGeomReal (S : SimpSet) : TopologicalSpace (GeomReal S) :=
  inferInstanceAs (TopologicalSpace (Quot (GeomRealRel S)))

/-- Functoriality of geometric realization on simplicial maps. -/
def geomRealMap {S T : SimpSet} (φ : SimpMap S T) : C(GeomReal S, GeomReal T) where
  toFun := Quot.lift (fun p => Quot.mk (GeomRealRel T) ⟨⟨p.1.1, φ.toFun p.1.1 p.1.2⟩, p.2⟩)
    (by
      intro a b hab
      cases hab with
      | glue α x t =>
        dsimp only
        rw [φ.naturality α x]
        exact Quot.sound (GeomRealRel.glue α (φ.toFun _ x) t))
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    intro p
    exact continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun q : (Σ n : ℕ, T.obj n) => StdSimplex q.1)
        (i := ⟨p.1, φ.toFun p.1 p.2⟩))

/-- The canonical counit `p : |Sing(X)| → X` (CW-approximation map). -/
noncomputable def geomRealCounit (X : Type) [TopologicalSpace X] :
    C(GeomReal (singSimpSet X), X) where
  toFun := Quot.lift (fun p => let σ : SingSimplex X p.1.1 := p.1.2; σ p.2)
    (by
      intro a b hab
      cases hab with
      | glue α σ t => rfl)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    intro p
    exact (p.2 : SingSimplex X p.1).continuous

/-- The canonical unit `η : S → Sing(|S|)`. -/
noncomputable def geomRealUnit (S : SimpSet) : SimpMap S (singSimpSet (GeomReal S)) where
  toFun n x :=
    { toFun := fun t => Quot.mk (GeomRealRel S) ⟨⟨n, x⟩, t⟩
      continuous_toFun := continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun q : (Σ k : ℕ, S.obj k) => StdSimplex q.1)) }
  naturality α x := by
    apply ContinuousMap.ext
    intro t
    exact Quot.sound (GeomRealRel.glue α x t)

/-- Mod 2 simplicial `n`-cochains on `S`. -/
abbrev SimpCochain (S : SimpSet) (n : ℕ) : Type := S.obj n → ZMod 2

/-- Pullback of simplicial cochains along a simplicial map. -/
def simpCochainPullback {S T : SimpSet} (φ : SimpMap S T) (n : ℕ) :
    SimpCochain T n →ₗ[ZMod 2] SimpCochain S n where
  toFun c x := c (φ.toFun n x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The mod 2 simplicial coboundary operator `δ^n : C^n(S; ℤ₂) → C^{n+1}(S; ℤ₂)`. -/
def simpCoboundary (S : SimpSet) (n : ℕ) :
    SimpCochain S n →ₗ[ZMod 2] SimpCochain S (n + 1) where
  toFun c x := ∑ i : Fin (n + 2), c (S.map (SimplexCategory.δ i) x)
  map_add' c₁ c₂ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' r c := by ext x; simp [Finset.mul_sum]

theorem simpCoboundary_pullback {S T : SimpSet} (φ : SimpMap S T) (n : ℕ)
    (c : SimpCochain T n) :
    simpCoboundary S n (simpCochainPullback φ n c) =
      simpCochainPullback φ (n + 1) (simpCoboundary T n c) := by
  ext x
  simp only [simpCoboundary, simpCochainPullback, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [φ.naturality]

theorem simpCoboundary_comp_simpCoboundary (S : SimpSet) (n : ℕ) :
    (simpCoboundary S (n + 1)).comp (simpCoboundary S n) = 0 := by
  ext c x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, simpCoboundary,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
        c (S.map (SimplexCategory.δ i) (S.map (SimplexCategory.δ j) x))) =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        c (S.map (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [S.map_comp]
  rw [hsplit]
  let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => ¬ p.2.1 < p.1.1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)]
  have heq :
      (∑ p ∈ S₁, c (S.map (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) x)) =
      (∑ p ∈ S₂, c (S.map (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1) x)) := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (by
        intro h0
        have hlt := (Finset.mem_filter.mp hp).2
        rw [h0] at hlt; simp at hlt)))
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
    · intro q hq
      have hge : q.1.1 ≤ q.2.1 := Nat.not_lt.mp (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_succ]; omega
      · ext <;> simp
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
      let j : Fin (n + 2) := p.1.pred hpne
      have hj : j.succ = p.1 := Fin.succ_pred p.1 hpne
      have hij : p.2 ≤ j := by show p.2.1 ≤ p.1.1 - 1; omega
      have hδ := SimplexCategory.δ_comp_δ hij
      rw [hj] at hδ; rw [hδ]
  rw [heq]; exact CharTwo.add_self_eq_zero _

/-- Simplicial coboundary restricted to `(n+1)`-cocycles. -/
def simpCoboundaryToKer (S : SimpSet) (n : ℕ) :
    SimpCochain S n →ₗ[ZMod 2] LinearMap.ker (simpCoboundary S (n + 1)) where
  toFun c := ⟨simpCoboundary S n c, by
    change ((simpCoboundary S (n + 1)).comp (simpCoboundary S n)) c = 0
    rw [simpCoboundary_comp_simpCoboundary]; rfl⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- The `n`-th mod 2 simplicial cohomology group `H^n_simp(S; ℤ₂)`. -/
def SimpCohomology (S : SimpSet) : ℕ → Type
  | 0 => LinearMap.ker (simpCoboundary S 0)
  | n + 1 => LinearMap.ker (simpCoboundary S (n + 1)) ⧸ LinearMap.range (simpCoboundaryToKer S n)

instance instAddCommGroupSimpCohomology (S : SimpSet) :
    ∀ n : ℕ, AddCommGroup (SimpCohomology S n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (simpCoboundary S 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (simpCoboundary S (n + 1)) ⧸ LinearMap.range (simpCoboundaryToKer S n)))

instance instModuleSimpCohomology (S : SimpSet) :
    ∀ n : ℕ, Module (ZMod 2) (SimpCohomology S n)
  | 0 => inferInstanceAs (Module (ZMod 2) (LinearMap.ker (simpCoboundary S 0)))
  | n + 1 => inferInstanceAs (Module (ZMod 2)
      (LinearMap.ker (simpCoboundary S (n + 1)) ⧸ LinearMap.range (simpCoboundaryToKer S n)))

/-- Quotient projection sending a simplicial cocycle to its cohomology class. -/
def simpToCohomologyClass (S : SimpSet) :
    ∀ n : ℕ, LinearMap.ker (simpCoboundary S n) →ₗ[ZMod 2] SimpCohomology S n
  | 0 => LinearMap.id
  | n + 1 => Submodule.mkQ (LinearMap.range (simpCoboundaryToKer S n))

/-- Induced homomorphism `φ* : H^n_simp(T; ℤ₂) → H^n_simp(S; ℤ₂)` on simplicial cohomology. -/
def simpCohomologyMap {S T : SimpSet} (φ : SimpMap S T) :
    ∀ n : ℕ, SimpCohomology T n →ₗ[ZMod 2] SimpCohomology S n
  | 0 =>
      { toFun := fun c => ⟨simpCochainPullback φ 0 c.1, by
          change simpCoboundary S 0 (simpCochainPullback φ 0 c.1) = 0
          rw [simpCoboundary_pullback, c.2, map_zero]⟩
        map_add' := fun _ _ => by apply Subtype.ext; ext x; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext x; rfl }
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (simpCoboundaryToKer T n))
        ((simpToCohomologyClass S (n + 1)).comp
          ({ toFun := fun c => ⟨simpCochainPullback φ (n + 1) c.1, by
              change simpCoboundary S (n + 1) (simpCochainPullback φ (n + 1) c.1) = 0
              rw [simpCoboundary_pullback, c.2, map_zero]⟩
             map_add' := fun _ _ => by apply Subtype.ext; ext x; rfl
             map_smul' := fun _ _ => by apply Subtype.ext; ext x; rfl } :
            LinearMap.ker (simpCoboundary T (n + 1)) →ₗ[ZMod 2]
              LinearMap.ker (simpCoboundary S (n + 1))))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨simpCochainPullback φ n ψ, ?_⟩
          apply Subtype.ext; ext s
          exact congrFun (simpCoboundary_pullback φ n ψ) s)

/-- The canonical comparison map `η_S^* : H^q(|S|; ℤ₂) → H^q_simp(S; ℤ₂)`. -/
noncomputable def geomRealUnitCohom (S : SimpSet) (q : ℕ) :
    SingCohomology (GeomReal S) q →ₗ[ZMod 2] SimpCohomology S q :=
  simpCohomologyMap (geomRealUnit S) q

theorem geomRealUnitCohom_natural {S T : SimpSet} (φ : SimpMap S T) (q : ℕ)
    (x : SingCohomology (GeomReal T) q) :
    geomRealUnitCohom S q (cohomologyMap (geomRealMap φ) q x) =
      simpCohomologyMap φ q (geomRealUnitCohom T q x) := by
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q => refine Submodule.Quotient.induction_on _ x fun c => rfl

theorem geomRealUnitCohom_counit (X : Type) [TopologicalSpace X] (q : ℕ)
    (x : SingCohomology X q) :
    geomRealUnitCohom (singSimpSet X) q (cohomologyMap (geomRealCounit X) q x) = x := by
  cases q with
  | zero =>
    apply Subtype.ext; ext σ
    exact congrArg x.1 (ContinuousMap.ext fun _ => rfl)
  | succ q =>
    refine Submodule.Quotient.induction_on _ x fun c => ?_
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext; ext σ
    exact congrArg c.1 (ContinuousMap.ext fun _ => rfl)

/-- A normalized mod 2 `n`-cocycle on the standard `m`-simplex `Δ^m`. -/
def EMCocycle (n m : ℕ) : Type :=
  { c : (SimplexCategory.mk n ⟶ SimplexCategory.mk m) → ZMod 2 //
    (∀ α : SimplexCategory.mk n ⟶ SimplexCategory.mk m,
      ¬ Function.Injective α.toOrderHom → c α = 0) ∧
    (∀ γ : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk m,
      ∑ i : Fin (n + 2), c (SimplexCategory.δ i ≫ γ) = 0) }

/-- The simplicial Eilenberg–MacLane space `K(ℤ₂, n)_•` of normalized `n`-cocycles. -/
def emSimpSet (n : ℕ) : SimpSet where
  obj m := EMCocycle n m
  map f c :=
    ⟨fun α => c.1 (α ≫ f),
     fun α hα => c.2.1 (α ≫ f) (fun hinj => hα (Function.Injective.of_comp hinj)),
     fun γ => by simpa only [Category.assoc] using c.2.2 (γ ≫ f)⟩
  map_id c := Subtype.ext (funext fun α => by simp)
  map_comp f g c := Subtype.ext (funext fun α => by simp [Category.assoc])

/-- The topological Eilenberg–MacLane space `K(ℤ₂, n) = |emSimpSet n|`. -/
abbrev emSpace (n : ℕ) : Type := GeomReal (emSimpSet n)

/-- The tautological simplicial `n`-cocycle `τ_n` on `emSimpSet n`. -/
def emFundSimpCocycle (n : ℕ) : LinearMap.ker (simpCoboundary (emSimpSet n) n) :=
  ⟨fun c => c.1 (𝟙 (SimplexCategory.mk n)), by
    ext c
    change ∑ i : Fin (n + 2), c.1 (𝟙 _ ≫ SimplexCategory.δ i) = 0
    simpa only [Category.id_comp, Category.comp_id] using c.2.2 (𝟙 (SimplexCategory.mk (n + 1)))⟩

/-- The fundamental simplicial cohomology class `[τ_n] ∈ H^n_simp(emSimpSet n; ℤ₂)`. -/
def emFundSimpClass (n : ℕ) : SimpCohomology (emSimpSet n) n :=
  simpToCohomologyClass (emSimpSet n) n (emFundSimpCocycle n)

/-- Obligation 1: simplicial-to-singular cohomology comparison is bijective on `|S|`. -/
def GeomRealCohomIsoStatement : Prop :=
  ∀ (S : SimpSet) (q : ℕ), Function.Bijective (geomRealUnitCohom S q)

/-- Obligation 2: `H^n_simp(emSimpSet n; ℤ₂) = {0, τ_n}` and every singular cohomology class
is pulled back from `τ_n` along a simplicial map `Sing(X) → emSimpSet n`. -/
def EMSimpCohoAndNormStatement : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    emFundSimpClass n ≠ 0 ∧
    ∀ x : SimpCohomology (emSimpSet n) n, x = 0 ∨ x = emFundSimpClass n) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ {X : Type} [TopologicalSpace X] (x : SingCohomology X n),
    ∃ φ : SimpMap (singSimpSet X) (emSimpSet n),
      simpCohomologyMap φ n (emFundSimpClass n) = x)

/-- Obligation 3: path-connectedness and homotopy-group characterization of `emSpace n`. -/
def EMSpaceHomotopyStatement : Prop :=
  (∀ n : ℕ, 1 ≤ n → PathConnectedSpace (emSpace n)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ≠ n →
    ∀ (f g : C(Sphere m, emSpace n)), ContinuousMap.Homotopic f g) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ (ι : SingCohomology (emSpace n) n),
    geomRealUnitCohom (emSimpSet n) n ι = emFundSimpClass n →
    ∀ (f g : C(Sphere n, emSpace n)),
      cohomologyMap f n ι = cohomologyMap g n ι →
      ContinuousMap.Homotopic f g)

/-- Obligation 4: existence of a nontrivial suspension-adjoint map `Σ (emSpace n) → emSpace (n+1)`. -/
def EMSpaceSuspMapStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (ι_next : SingCohomology (emSpace (n + 1)) (n + 1)),
      geomRealUnitCohom (emSimpSet (n + 1)) (n + 1) ι_next = emFundSimpClass (n + 1) →
      ∃ ε : C(Suspension (emSpace n), emSpace (n + 1)),
        cohomologyMap ε (n + 1) ι_next ≠ 0

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
