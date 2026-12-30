import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA

/-- Base-edge cocycle map from normalized cocycles on `emSimpSet (n + 1)` to `filtZ (emPathDGA n) 2 p 0`. -/
def e2EdgeBaseNormZ (n p : ℕ) :
    LinearMap.ker (normSimpCoboundary (emSimpSet (n + 1)) p) →ₗ[ZMod 2]
      filtZ (emPathDGA n) 2 p 0 where
  toFun b :=
    ⟨simpCochainPullback (emPathProj n) p b.1.1,
     by
       cases p with
       | zero => trivial
       | succ p =>
         intro σ ⟨k, α, τ', hk, hmap⟩
         change b.1.1 ((emPathProj n).toFun (p + 1) σ) = 0
         exact b.1.2 _ ⟨k, α, τ', by omega, hmap⟩,
     by
       change simpCoboundary (emPathSimpSet n) p (simpCochainPullback (emPathProj n) p b.1.1) ∈ _
       rw [simpCoboundary_pullback]
       have hb0 : simpCoboundary (emSimpSet (n + 1)) p b.1.1 = 0 := congrArg Subtype.val b.2
       rw [hb0, map_zero]; exact (skelFilt (emPathProj n) (p + 2) (p + 1)).zero_mem⟩
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

/-- Base-edge cohomology map `H^p_norm(K(ℤ₂, n+1); ℤ₂) → E_2^{p, 0}`. -/
def e2EdgeBaseNorm (n : ℕ) :
    ∀ p : ℕ, NormSimpCohomology (emSimpSet (n + 1)) p →ₗ[ZMod 2] filtPage (emPathDGA n) 2 p 0
  | 0 => (mkFiltPage (emPathDGA n) 2 0 0).comp (e2EdgeBaseNormZ n 0)
  | p + 1 =>
      Submodule.liftQ (LinearMap.range (normSimpCoboundaryToKer (emSimpSet (n + 1)) p))
        ((mkFiltPage (emPathDGA n) 2 (p + 1) 0).comp (e2EdgeBaseNormZ n (p + 1)))
        (by
          rintro x ⟨b, rfl⟩
          change Submodule.Quotient.mk (e2EdgeBaseNormZ n (p + 1) _) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          apply Submodule.mem_sup_right
          refine ⟨(e2EdgeBaseNormZ n (p + 1) (normSimpCoboundaryToKer (emSimpSet (n + 1)) p b)).2.1,
            fun h0 => by omega, fun m hm => ?_⟩
          have hmp : m = p := by omega
          subst hmp
          refine ⟨simpCochainPullback (emPathProj n) m b.1, ?_, ?_⟩
          · cases m with
            | zero => trivial
            | succ m =>
              intro σ ⟨k, α, τ', hk, hmap⟩
              change b.1 ((emPathProj n).toFun (m + 1) σ) = 0
              exact b.2 _ ⟨k, α, τ', by omega, hmap⟩
          · change simpCoboundary (emPathSimpSet n) m (simpCochainPullback (emPathProj n) m b.1) = _
            rw [simpCoboundary_pullback]; rfl)

lemma emPathProj_fiberIncl (n m : ℕ) (x : (emSimpSet n).obj m) :
    InSkel (emSimpSet (n + 1)) 0 ((emPathProj n).toFun m ((emPathFiberIncl n).toFun m x)) := by
  refine ⟨0, SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩,
    ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩, le_rfl, ?_⟩
  apply Subtype.ext; funext γ
  exact (x.2.2 γ).symm

/-- Fiber restriction on `Z_2^{0, q}` cocycles. -/
def e2FiberRestrZ (n q : ℕ) :
    filtZ (emPathDGA n) 2 0 q →ₗ[ZMod 2] LinearMap.ker (simpCoboundary (emSimpSet n) q) where
  toFun φ :=
    ⟨simpCochainPullback (emPathFiberIncl n) q (cochainCastDGA (emPathDGA n) (Nat.zero_add q) φ.1),
     by
       ext x
       change simpCoboundary (emSimpSet n) q _ x = 0
       rw [simpCoboundary_pullback]
       change simpCoboundary (emPathSimpSet n) q (cochainCastDGA (emPathDGA n) (Nat.zero_add q) φ.1)
         ((emPathFiberIncl n).toFun (q + 1) x) = 0
       have hmem : (emPathDGA n).d q (cochainCastDGA (emPathDGA n) (Nat.zero_add q) φ.1) ∈
           skelFilt (emPathProj n) 2 (q + 1) := by
         rw [d_cochainCastDGA]
         exact cochainCastDGA_mem_filt (emPathDGA n) _ φ.2.2
       apply hmem
       rcases emPathProj_fiberIncl n (q + 1) x with ⟨k, α, τ', hk, hmap⟩
       exact ⟨k, α, τ', Nat.le_succ_of_le hk, hmap⟩⟩
  map_add' _ _ := by apply Subtype.ext; simp [map_add]
  map_smul' _ _ := by apply Subtype.ext; simp [map_smul]

lemma cochainCastDGA_symm_cancel (A : BoundedFilteredMod2DGA) {m₁ m₂ : ℕ}
    (h1 : m₁ = m₂) (h2 : m₂ = m₁) (u : A.cochain m₁) :
    cochainCastDGA A h2 (cochainCastDGA A h1 u) = u := by
  subst h1; rfl

/-- Fiber restriction homomorphism `E_2^{0, q} → H^q_simp(K(ℤ₂, n); ℤ₂)`. -/
def e2FiberRestr (n q : ℕ) :
    filtPage (emPathDGA n) 2 0 q →ₗ[ZMod 2] SimpCohomology (emSimpSet n) q :=
  Submodule.liftQ (filtDenom (emPathDGA n) 2 0 q)
    ((simpToCohomologyClass (emSimpSet n) q).comp (e2FiberRestrZ n q))
    (by
      intro φ hφ
      rcases Submodule.mem_sup.mp hφ with ⟨u, hu, v, hv, huv⟩
      change u + v = φ.1 at huv
      have hu_pull : simpCochainPullback (emPathFiberIncl n) q
          (cochainCastDGA (emPathDGA n) (Nat.zero_add q) u) = 0 := by
        ext x
        have hu' : cochainCastDGA (emPathDGA n) (Nat.zero_add q) u ∈
            skelFilt (emPathProj n) 1 q :=
          cochainCastDGA_mem_filt (emPathDGA n) (Nat.zero_add q) hu
        exact hu' _ (emPathProj_fiberIncl n q x)
      cases q with
      | zero =>
        apply Subtype.ext
        change simpCochainPullback (emPathFiberIncl n) 0
          (cochainCastDGA (emPathDGA n) (Nat.zero_add 0) φ.1) = 0
        rw [← huv, map_add, map_add, hu_pull, zero_add, hv.2.1 rfl, map_zero, map_zero]
      | succ q =>
        change Submodule.Quotient.mk (e2FiberRestrZ n (q + 1) φ) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨z, _, hdz⟩ := hv.2.2 q (by omega)
        refine ⟨simpCochainPullback (emPathFiberIncl n) q z, ?_⟩
        apply Subtype.ext
        change simpCoboundary (emSimpSet n) q (simpCochainPullback (emPathFiberIncl n) q z) =
          simpCochainPullback (emPathFiberIncl n) (q + 1)
            (cochainCastDGA (emPathDGA n) (Nat.zero_add (q + 1)) φ.1)
        rw [simpCoboundary_pullback, ← huv, map_add, map_add, hu_pull, zero_add, ← hdz]
        congr 1
        exact (cochainCastDGA_symm_cancel (emPathDGA n) (by omega) (Nat.zero_add (q + 1))
          ((emPathDGA n).d q z)).symm)

/-- The `d_1 : E_1^{p, q} → E_1^{p + 1, q}` differential of a `BoundedFilteredMod2DGA`. -/
def filtD1 (A : BoundedFilteredMod2DGA) (p q : ℕ) :
    filtPage A 1 p q →ₗ[ZMod 2] filtPage A 1 (p + 1) q :=
  let liftD : filtZ A 1 p q →ₗ[ZMod 2] filtZ A 1 (p + 1) q :=
    { toFun := fun x =>
        ⟨cochainCastDGA A (by omega : p + q + 1 = (p + 1) + q) (A.d (p + q) x.1),
         cochainCastDGA_mem_filt A _ x.2.2,
         by rw [d_cochainCastDGA, A.d_sq, map_zero]; exact (A.filt _ _).zero_mem⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp [map_add]
      map_smul' := fun _ _ => by apply Subtype.ext; simp [map_smul] }
  Submodule.liftQ (filtDenom A 1 p q)
    ((mkFiltPage A 1 (p + 1) q).comp liftD)
    (by
      intro x hx
      change Submodule.Quotient.mk (liftD x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      change u + v = x.1 at huv
      have hdv : A.d (p + q) v = 0 := by
        rcases eq_or_ne (p + q) 0 with h0 | hne
        · rw [hv.2.1 h0, map_zero]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
          obtain ⟨z, _, hdz⟩ := hv.2.2 m hm.symm
          rw [← hdz, d_cochainCastDGA, A.d_sq, map_zero]
      have hdx : (liftD x).1 =
          cochainCastDGA A (by omega : p + q + 1 = (p + 1) + q) (A.d (p + q) u) := by
        change cochainCastDGA A _ (A.d (p + q) x.1) = _
        rw [← huv, map_add, hdv, add_zero]
      apply Submodule.mem_sup_right
      refine ⟨?_, fun h0 => by omega, fun m hm => ?_⟩
      · change (liftD x).1 ∈ A.filt (p + 1) ((p + 1) + q)
        rw [hdx]; exact cochainCastDGA_mem_filt A _ (A.d_filt (p + 1) (p + q) u hu)
      · have hmeq : p + q = m := by omega
        subst hmeq
        refine ⟨u, by simpa using hu, hdx.symm⟩)

/-- Inclusion `Z_2^{p, q} → Z_1^{p, q}`. -/
def filtZ2ToZ1 (A : BoundedFilteredMod2DGA) (p q : ℕ) :
    filtZ A 2 p q →ₗ[ZMod 2] filtZ A 1 p q where
  toFun x := ⟨x.1, x.2.1, filt_mono A (by omega) _ x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Normalized simplicial `p`-cochains on `S` with coefficients in a `ℤ₂`-module `V`. -/
def NormSimpCochainV (S : SimpSet) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (p : ℕ) :
    Submodule (ZMod 2) (S.obj p → V) where
  carrier := { c | ∀ x : S.obj p, IsDegenerate S x → c x = 0 }
  add_mem' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' r _ h x hx := by simp [h x hx]

/-- Scalar-times-vector product `NormSimpCochain S p × V → NormSimpCochainV S V p`. -/
def normCochainSmulV {S : SimpSet} {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {p : ℕ}
    (b : NormSimpCochain S p) (v : V) : NormSimpCochainV S V p :=
  ⟨fun x => b.1 x • v, fun x hx => by dsimp only; rw [b.2 x hx, zero_smul]⟩

/-- Untwisted coboundary on `NormSimpCochainV S V p`. -/
def normCoboundaryV (S : SimpSet) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (p : ℕ) :
    NormSimpCochainV S V p →ₗ[ZMod 2] (S.obj (p + 1) → V) where
  toFun c x := ∑ i : Fin (p + 2), c.1 (S.map (SimplexCategory.δ i) x)
  map_add' c₁ c₂ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' r c := by ext x; simp [Finset.smul_sum]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1
