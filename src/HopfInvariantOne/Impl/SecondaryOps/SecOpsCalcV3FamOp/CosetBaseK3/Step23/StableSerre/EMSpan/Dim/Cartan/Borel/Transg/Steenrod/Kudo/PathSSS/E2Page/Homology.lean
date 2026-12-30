import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Kunneth

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Homology

open scoped Classical TensorProduct
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Kunneth

/-- The unique `0`-simplex of `emSimpSet (n + 1)`. -/
def emZeroSimplex (n : ℕ) : (emSimpSet (n + 1)).obj 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

lemma emSimpSet_obj_zero_eq (n : ℕ) (x : (emSimpSet (n + 1)).obj 0) :
    x = emZeroSimplex n := by
  apply Subtype.ext; funext γ
  apply x.2.1
  intro hinj
  let i0 : Fin ((SimplexCategory.mk (n + 1)).len + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let i1 : Fin ((SimplexCategory.mk (n + 1)).len + 1) := ⟨1, by change 1 < n + 2; omega⟩
  have h1 : (γ.toOrderHom i0).1 < 1 := (γ.toOrderHom i0).2
  have h2 : (γ.toOrderHom i1).1 < 1 := (γ.toOrderHom i1).2
  have h01 : i0 = i1 := hinj (Fin.ext (by omega))
  have hval := congrArg Fin.val h01
  dsimp only [i0, i1] at hval
  omega

lemma emSimpSet_obj_finite (k p : ℕ) : Finite ((emSimpSet k).obj p) := by
  haveI : Finite (SimplexCategory.mk k ⟶ SimplexCategory.mk p) :=
    Finite.of_injective (fun γ => (γ.toOrderHom : Fin (k + 1) → Fin (p + 1)))
      (fun _ _ h => by ext t; exact congrArg Fin.val (congrFun h t))
  exact Subtype.finite

/-- Interface for the `E_1`-page identification of `emPathDGA n`. -/
structure EMPathE1IdentWitness (n : ℕ) where
  e1Equiv : ∀ p q,
    filtPage (emPathDGA n) 1 p q ≃ₗ[ZMod 2]
      NormSimpCochainV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p
  e1Equiv_d1 : ∀ p q (x : filtPage (emPathDGA n) 1 p q),
    (e1Equiv (p + 1) q (filtD1 (emPathDGA n) p q x)).1 =
      normCoboundaryV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) p (e1Equiv p q x)
  e1Equiv_zero : ∀ q (x : filtZ (emPathDGA n) 2 0 q),
    (e1Equiv 0 q (mkFiltPage (emPathDGA n) 1 0 q (filtZ2ToZ1 (emPathDGA n) 0 q x))).1
      (emZeroSimplex n) =
      simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x)
  e1Equiv_mul_base : ∀ p q
    (b : LinearMap.ker (normSimpCoboundary (emSimpSet (n + 1)) p))
    (x : filtZ (emPathDGA n) 2 0 q),
    e1Equiv p q
      (mkFiltPage (emPathDGA n) 1 p q
        (filtZ2ToZ1 (emPathDGA n) p q
          ⟨cochainCastDGA (emPathDGA n) (by omega)
             (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).1,
           cochainCastDGA_mem_filt (emPathDGA n) _
             (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).2.1),
           by
             rw [d_cochainCastDGA]
             exact cochainCastDGA_mem_filt (emPathDGA n) _
               (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNormZ n p b) x).2.2)⟩)) =
      normCochainSmulV b.1 (simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x))

/-! ## Section 1: `E_2 ≅ H(E_1, d_1)` for any `BoundedFilteredMod2DGA` -/

/-- Canonical map `E_2^{0, q} → ker(d_1^{0, q})`. -/
def filtE2ZeroToKerD1 (A : BoundedFilteredMod2DGA) (q : ℕ) :
    filtPage A 2 0 q →ₗ[ZMod 2] LinearMap.ker (filtD1 A 0 q) :=
  Submodule.liftQ (filtDenom A 2 0 q)
    { toFun := fun x =>
        ⟨mkFiltPage A 1 0 q (filtZ2ToZ1 A 0 q x),
         by
           change Submodule.Quotient.mk (p := filtDenom A 1 1 q) _ = 0
           rw [Submodule.Quotient.mk_eq_zero]
           apply Submodule.mem_sup_left
           exact cochainCastDGA_mem_filt A _ x.2.2⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp [map_add]
      map_smul' := fun _ _ => by apply Subtype.ext; simp [map_smul] }
    (by
      intro x hx
      apply Subtype.ext
      change Submodule.Quotient.mk (p := filtDenom A 1 0 q) (filtZ2ToZ1 A 0 q x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hx)

lemma filtE2ZeroToKerD1_bijective (A : BoundedFilteredMod2DGA) (q : ℕ) :
    Function.Bijective (filtE2ZeroToKerD1 A q) := by
  constructor
  · intro x y hxy
    refine Submodule.Quotient.induction_on _ x (fun a => ?_) hxy
    refine Submodule.Quotient.induction_on _ y (fun b => ?_)
    intro h
    have h1 : mkFiltPage A 1 0 q (filtZ2ToZ1 A 0 q a) =
        mkFiltPage A 1 0 q (filtZ2ToZ1 A 0 q b) := congrArg Subtype.val h
    change Submodule.Quotient.mk (p := filtDenom A 1 0 q) (filtZ2ToZ1 A 0 q a) =
      Submodule.Quotient.mk (p := filtDenom A 1 0 q) (filtZ2ToZ1 A 0 q b) at h1
    rw [Submodule.Quotient.eq] at h1
    change Submodule.Quotient.mk (p := filtDenom A 2 0 q) a =
      Submodule.Quotient.mk (p := filtDenom A 2 0 q) b
    rw [Submodule.Quotient.eq]
    exact h1
  · rintro ⟨y, hy⟩
    refine Submodule.Quotient.induction_on _ y (fun a ha => ?_) hy
    change Submodule.Quotient.mk (p := filtDenom A 1 1 q) _ = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero] at ha
    rcases Submodule.mem_sup.mp ha with ⟨u, hu, v, hv, huv⟩
    change u + v = cochainCastDGA A (by omega : 0 + q + 1 = 1 + q) (A.d (0 + q) a.1) at huv
    obtain ⟨z, hz, hdz⟩ := hv.2.2 (0 + q) (by omega)
    have hza : A.d (0 + q) (a.1 - z) ∈ A.filt 2 (0 + q + 1) := by
      have h1 : cochainCastDGA A (by omega : 0 + q + 1 = 1 + q) (A.d (0 + q) (a.1 - z)) = u := by
        rw [map_sub, map_sub, ← huv, hdz]; abel
      have h2 := cochainCastDGA_mem_filt A (by omega : 1 + q = 0 + q + 1) (h1 ▸ hu)
      simpa [cochainCastDGA_symm_cancel] using h2
    let a' : filtZ A 2 0 q := ⟨a.1 - z, by rw [A.filt_zero]; trivial, hza⟩
    refine ⟨mkFiltPage A 2 0 q a', Subtype.ext ?_⟩
    change Submodule.Quotient.mk (p := filtDenom A 1 0 q) (filtZ2ToZ1 A 0 q a') =
      Submodule.Quotient.mk (p := filtDenom A 1 0 q) a
    rw [Submodule.Quotient.eq]
    apply Submodule.mem_sup_left
    change a.1 - z - a.1 ∈ A.filt 1 (0 + q)
    have : a.1 - z - a.1 = -z := by abel
    rw [this]
    exact (A.filt 1 (0 + q)).neg_mem hz

/-- Canonical map `E_2^{p+1, q} → ker(d_1^{p+1, q}) / range(d_1^{p, q})`. -/
def filtE2SuccToHomD1 (A : BoundedFilteredMod2DGA) (p q : ℕ) :
    filtPage A 2 (p + 1) q →ₗ[ZMod 2]
      (LinearMap.ker (filtD1 A (p + 1) q) ⧸
        (LinearMap.range (filtD1 A p q)).comap (LinearMap.ker (filtD1 A (p + 1) q)).subtype) :=
  let toKer : filtZ A 2 (p + 1) q →ₗ[ZMod 2] LinearMap.ker (filtD1 A (p + 1) q) :=
    { toFun := fun x =>
        ⟨mkFiltPage A 1 (p + 1) q (filtZ2ToZ1 A (p + 1) q x),
         by
           change Submodule.Quotient.mk (p := filtDenom A 1 (p + 2) q) _ = 0
           rw [Submodule.Quotient.mk_eq_zero]
           apply Submodule.mem_sup_left
           exact cochainCastDGA_mem_filt A _ x.2.2⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp [map_add]
      map_smul' := fun _ _ => by apply Subtype.ext; simp [map_smul] }
  Submodule.liftQ (filtDenom A 2 (p + 1) q)
    ((Submodule.mkQ _).comp toKer)
    (by
      intro x hx
      change Submodule.Quotient.mk (toKer x) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      change u + v = x.1 at huv
      obtain ⟨z, hz, hdz⟩ := hv.2.2 (p + q) (by omega)
      have hzZ : z ∈ filtZ A 1 p q :=
        ⟨by simpa using hz, by
          have hv' : cochainCastDGA A (by omega : (p + 1) + q = p + q + 1) v ∈
              A.filt (p + 1) (p + q + 1) := cochainCastDGA_mem_filt A _ hv.1
          rw [← hdz, cochainCastDGA_symm_cancel] at hv'
          exact hv'⟩
      refine ⟨mkFiltPage A 1 p q ⟨z, hzZ⟩, ?_⟩
      change Submodule.Quotient.mk (p := filtDenom A 1 (p + 1) q) _ =
        Submodule.Quotient.mk (p := filtDenom A 1 (p + 1) q) (filtZ2ToZ1 A (p + 1) q x)
      rw [Submodule.Quotient.eq]
      apply Submodule.mem_sup_left
      change cochainCastDGA A (by omega) (A.d (p + q) z) - x.1 ∈ A.filt (p + 2) ((p + 1) + q)
      rw [hdz, ← huv]
      have : v - (u + v) = -u := by abel
      rw [this]; exact (A.filt (p + 2) _).neg_mem hu)

lemma filtE2SuccToHomD1_bijective (A : BoundedFilteredMod2DGA) (p q : ℕ) :
    Function.Bijective (filtE2SuccToHomD1 A p q) := by
  constructor
  · intro x y hxy
    refine Submodule.Quotient.induction_on _ x (fun a => ?_) hxy
    refine Submodule.Quotient.induction_on _ y (fun b => ?_)
    intro h
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at h
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at h
    rcases h with ⟨w, hw⟩
    refine Submodule.Quotient.induction_on _ w (fun c hc => ?_) hw
    change Submodule.Quotient.mk (p := filtDenom A 1 (p + 1) q) _ =
      Submodule.Quotient.mk (p := filtDenom A 1 (p + 1) q)
        (filtZ2ToZ1 A (p + 1) q a - filtZ2ToZ1 A (p + 1) q b) at hc
    rw [Submodule.Quotient.eq] at hc
    rcases Submodule.mem_sup.mp hc with ⟨u, hu, v, hv, huv⟩
    change u + v = cochainCastDGA A (by omega) (A.d (p + q) c.1) - (a.1 - b.1) at huv
    obtain ⟨z, hz, hdz⟩ := hv.2.2 (p + q) (by omega)
    change Submodule.Quotient.mk (p := filtDenom A 2 (p + 1) q) a =
      Submodule.Quotient.mk (p := filtDenom A 2 (p + 1) q) b
    rw [Submodule.Quotient.eq]
    rw [filtDenom, Submodule.mem_comap, Submodule.mem_sup]
    have hsplit : -u + cochainCastDGA A (by omega) (A.d (p + q) (c.1 - z)) = a.1 - b.1 := by
      rw [map_sub, map_sub, hdz]
      have : a.1 - b.1 = cochainCastDGA A (by omega) (A.d (p + q) c.1) - (u + v) := by
        rw [huv]; abel
      rw [this]; abel
    have hcz_filt : c.1 - z ∈ A.filt p (p + q) :=
      Submodule.sub_mem _ c.2.1 (filt_mono A (Nat.le_succ p) _ (by simpa using hz))
    have hdcz_filt : cochainCastDGA A (by omega : p + q + 1 = (p + 1) + q)
        (A.d (p + q) (c.1 - z)) ∈ A.filt (p + 1) ((p + 1) + q) := by
      rw [map_sub, map_sub, hdz]
      exact Submodule.sub_mem _ (cochainCastDGA_mem_filt A _ c.2.2) hv.1
    refine ⟨-u, (A.filt (p + 2) _).neg_mem hu,
      cochainCastDGA A (by omega) (A.d (p + q) (c.1 - z)),
      ⟨hdcz_filt, fun h0 => by omega, fun m hm => ?_⟩, hsplit⟩
    have hmeq : m = p + q := by omega
    subst hmeq
    exact ⟨c.1 - z, by simpa using hcz_filt, rfl⟩
  · intro y
    refine Submodule.Quotient.induction_on _ y fun ⟨k, hk⟩ => ?_
    refine Submodule.Quotient.induction_on _ k (fun a ha => ?_) hk
    change Submodule.Quotient.mk (p := filtDenom A 1 (p + 2) q) _ = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero] at ha
    rcases Submodule.mem_sup.mp ha with ⟨u, hu, v, hv, huv⟩
    change u + v = cochainCastDGA A (by omega : (p + 1) + q + 1 = (p + 2) + q)
      (A.d ((p + 1) + q) a.1) at huv
    obtain ⟨z, hz, hdz⟩ := hv.2.2 ((p + 1) + q) (by omega)
    have hza : A.d ((p + 1) + q) (a.1 - z) ∈ A.filt (p + 3) ((p + 1) + q + 1) := by
      have h1 : cochainCastDGA A (by omega : (p + 1) + q + 1 = (p + 2) + q)
          (A.d ((p + 1) + q) (a.1 - z)) = u := by
        rw [map_sub, map_sub, ← huv, hdz]; abel
      have h2 := cochainCastDGA_mem_filt A (by omega : (p + 2) + q = (p + 1) + q + 1) (h1 ▸ hu)
      simpa [cochainCastDGA_symm_cancel] using h2
    let a' : filtZ A 2 (p + 1) q :=
      ⟨a.1 - z, Submodule.sub_mem _ a.2.1 (filt_mono A (Nat.le_succ (p + 1)) _ (by simpa using hz)), hza⟩
    refine ⟨mkFiltPage A 2 (p + 1) q a', ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext
    change Submodule.Quotient.mk (p := filtDenom A 1 (p + 1) q) (filtZ2ToZ1 A (p + 1) q a') =
      Submodule.Quotient.mk (p := filtDenom A 1 (p + 1) q) a
    rw [Submodule.Quotient.eq]
    apply Submodule.mem_sup_left
    change a.1 - z - a.1 ∈ A.filt (p + 2) ((p + 1) + q)
    have : a.1 - z - a.1 = -z := by abel
    rw [this]; exact (A.filt (p + 2) _).neg_mem (by simpa using hz)

/-! ## Section 2: Bijectivity of `e2FiberRestr` and the `E_2` Tensor Product Map -/

/-- Bijectivity of the fiber-edge map `E_2^{0, q} → H^q_simp(K(ℤ₂, n); ℤ₂)`. -/
theorem e2FiberRestr_bijective (n q : ℕ) (w : EMPathE1IdentWitness n) :
    Function.Bijective (e2FiberRestr n q) := by
  let eval0 : NormSimpCochainV (emSimpSet (n + 1)) (SimpCohomology (emSimpSet n) q) 0 ≃ₗ[ZMod 2]
      SimpCohomology (emSimpSet n) q :=
    { toFun := fun c => c.1 (emZeroSimplex n)
      invFun := fun v => ⟨fun _ => v, fun _ ⟨k, _, _, hk, _⟩ => absurd hk (by omega)⟩
      left_inv := fun c => by
        apply Subtype.ext; funext x; rw [emSimpSet_obj_zero_eq n x]
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd1_zero : ∀ x : filtPage (emPathDGA n) 1 0 q, filtD1 (emPathDGA n) 0 q x = 0 := by
    intro x
    apply (w.e1Equiv 1 q).injective
    apply Subtype.ext; funext σ
    rw [map_zero, w.e1Equiv_d1]
    change ∑ i : Fin 2, (w.e1Equiv 0 q x).1 ((emSimpSet (n + 1)).map (SimplexCategory.δ i) σ) = 0
    rw [Fin.sum_univ_two, emSimpSet_obj_zero_eq n ((emSimpSet (n + 1)).map (SimplexCategory.δ 0) σ),
      emSimpSet_obj_zero_eq n ((emSimpSet (n + 1)).map (SimplexCategory.δ 1) σ)]
    have h2 : (2 : ZMod 2) • (w.e1Equiv 0 q x).1 (emZeroSimplex n) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_smul]
    simpa [two_smul] using h2
  have hcomp : ∀ x : filtPage (emPathDGA n) 2 0 q,
      e2FiberRestr n q x = eval0 (w.e1Equiv 0 q (filtE2ZeroToKerD1 (emPathDGA n) q x).1) := by
    intro x
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    exact (w.e1Equiv_zero q a).symm
  have hker_bij : Function.Bijective (Subtype.val : LinearMap.ker (filtD1 (emPathDGA n) 0 q) → _) :=
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hd1_zero y⟩, rfl⟩⟩
  have htot := eval0.bijective.comp ((w.e1Equiv 0 q).bijective.comp
    (hker_bij.comp (filtE2ZeroToKerD1_bijective (emPathDGA n) q)))
  convert htot using 1; ext x; exact hcomp x

/-- Bilinear tensor-product map `H^p_norm(K(ℤ₂, n+1)) →ₗ E_2^{0, q} →ₗ E_2^{p, q}`. -/
def e2TensorNormBilin (n p q : ℕ) :
    NormSimpCohomology (emSimpSet (n + 1)) p →ₗ[ZMod 2]
      filtPage (emPathDGA n) 2 0 q →ₗ[ZMod 2] filtPage (emPathDGA n) 2 p q where
  toFun b :=
    (filtPageCast (emPathDGA n) (Nat.add_zero p) (Nat.zero_add q)).comp
      (e2Mul (emPathDGA n) p 0 0 q (e2EdgeBaseNorm n p b))
  map_add' b₁ b₂ := by
    ext f; simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' r b := by
    ext f; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

private lemma filtPageCast_mk' (A : BoundedFilteredMod2DGA) {r p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (z : filtZ A r p₁ q₁) :
    filtPageCast A hp hq (mkFiltPage A r p₁ q₁ z) =
      mkFiltPage A r p₂ q₂
        ⟨cochainCastDGA A (by rw [hp, hq]) z.1,
         cochainCastDGA_mem_filt A _ (by simpa [hp] using z.2.1),
         by rw [d_cochainCastDGA]; exact cochainCastDGA_mem_filt A _ (by simpa [hp] using z.2.2)⟩ := by
  subst hp; subst hq; rfl

private lemma e2TensorNorm_zero_bijective (n q : ℕ) (w : EMPathE1IdentWitness n) :
    Function.Bijective (TensorProduct.lift (e2TensorNormBilin n 0 q)) := by
  let evalB : NormSimpCohomology (emSimpSet (n + 1)) 0 ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun b => b.1.1 (emZeroSimplex n)
      invFun := fun r =>
        ⟨⟨fun _ => r, fun _ ⟨k, _, _, hk, _⟩ => absurd hk (by omega)⟩, by
          apply Subtype.ext; funext σ
          change ∑ i : Fin 2, r = 0
          rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero r⟩
      left_inv := fun b => by
        apply Subtype.ext; apply Subtype.ext; funext x
        rw [emSimpSet_obj_zero_eq n x]
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eLeft : NormSimpCohomology (emSimpSet (n + 1)) 0 ⊗[ZMod 2] filtPage (emPathDGA n) 2 0 q ≃ₗ[ZMod 2]
      filtPage (emPathDGA n) 2 0 q :=
    (TensorProduct.congr evalB (LinearEquiv.refl (ZMod 2) _)).trans
      (TensorProduct.lid (ZMod 2) _)
  have heq : TensorProduct.lift (e2TensorNormBilin n 0 q) = eLeft.toLinearMap := by
    apply TensorProduct.ext'
    intro b f
    refine Submodule.Quotient.induction_on _ f fun x => ?_
    apply (e2FiberRestr_bijective n q w).1
    have hL : e2FiberRestr n q (TensorProduct.lift (e2TensorNormBilin n 0 q)
        (b ⊗ₜ[ZMod 2] mkFiltPage (emPathDGA n) 2 0 q x)) =
        (b.1.1 (emZeroSimplex n)) • simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x) := by
      change e2FiberRestr n q (filtPageCast (emPathDGA n) (Nat.add_zero 0) (Nat.zero_add q)
        (mkFiltPage (emPathDGA n) 2 (0 + 0) (0 + q)
          (filtZ2Mul (emPathDGA n) 0 0 0 q (e2EdgeBaseNormZ n 0 b) x))) = _
      rw [filtPageCast_mk']
      have h1 := w.e1Equiv_mul_base 0 q b x
      have h2 := congrArg (fun c => c.1 (emZeroSimplex n)) h1
      dsimp only at h2
      rw [w.e1Equiv_zero q] at h2
      exact h2
    have hR : e2FiberRestr n q (eLeft (b ⊗ₜ[ZMod 2] mkFiltPage (emPathDGA n) 2 0 q x)) =
        (b.1.1 (emZeroSimplex n)) • simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x) := by
      simp [eLeft, evalB, map_smul]; rfl
    exact hL.trans hR.symm
  rw [heq]; exact eLeft.bijective

private lemma kunnethHomMap_mk_tmul {X Y Z V : Type}
    [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y]
    [AddCommGroup Z] [Module (ZMod 2) Z]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : X →ₗ[ZMod 2] Y) (g : Y →ₗ[ZMod 2] Z)
    (bZ : LinearMap.ker g) (v : V) :
    kunnethHomMap (V := V) f g
      ((Submodule.Quotient.mk (p := (LinearMap.range f).comap (LinearMap.ker g).subtype) bZ) ⊗ₜ[ZMod 2] v) =
      Submodule.mkQ ((LinearMap.range (f.rTensor V)).comap (LinearMap.ker (g.rTensor V)).subtype)
        ⟨bZ.1 ⊗ₜ[ZMod 2] v, LinearMap.mem_ker.mpr (by
          rw [LinearMap.rTensor_tmul, LinearMap.mem_ker.mp bZ.2, TensorProduct.zero_tmul])⟩ := by
  simp only [kunnethHomMap, TensorProduct.lift.tmul, Submodule.liftQ_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply]

set_option maxHeartbeats 400000 in
private lemma e2TensorNorm_succ_bijective (n p q : ℕ) (w : EMPathE1IdentWitness n) :
    Function.Bijective (TensorProduct.lift (e2TensorNormBilin n (p + 1) q)) := by
  letI := emSimpSet_obj_finite (n + 1)
  let B := emSimpSet (n + 1)
  let V := SimpCohomology (emSimpSet n) q
  let f := normSimpCoboundary B p
  let g := normSimpCoboundary B (p + 1)
  let Q := (LinearMap.range (f.rTensor V)).comap (LinearMap.ker (g.rTensor V)).subtype
  let eNorm : NormSimpCohomology B (p + 1) ≃ₗ[ZMod 2]
      (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) :=
    Submodule.quotEquivOfEq _ _ (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_comap, LinearMap.mem_range, Submodule.coe_subtype]
      constructor
      · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
      · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩)
  let e1p := (w.e1Equiv p q).trans (normCochainVEquivTensor B V p).symm
  let e1p1 := (w.e1Equiv (p + 1) q).trans (normCochainVEquivTensor B V (p + 1)).symm
  let e1p2 := (w.e1Equiv (p + 2) q).trans (normCochainVEquivTensor B V (p + 2)).symm
  have hd1_p : ∀ x, e1p1 (filtD1 (emPathDGA n) p q x) = f.rTensor V (e1p x) := fun x => by
    apply (normCochainVEquivTensor B V (p + 1)).injective
    apply Subtype.ext
    dsimp only [e1p1, e1p, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, normCochainVEquivTensor_coboundary,
      LinearEquiv.apply_symm_apply, w.e1Equiv_d1]
  have hd1_p1 : ∀ x, e1p2 (filtD1 (emPathDGA n) (p + 1) q x) = g.rTensor V (e1p1 x) := fun x => by
    apply (normCochainVEquivTensor B V (p + 2)).injective
    apply Subtype.ext
    dsimp only [e1p2, e1p1, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, normCochainVEquivTensor_coboundary,
      LinearEquiv.apply_symm_apply, w.e1Equiv_d1]
  let eKer : LinearMap.ker (filtD1 (emPathDGA n) (p + 1) q) ≃ₗ[ZMod 2] LinearMap.ker (g.rTensor V) :=
    { toFun := fun x => ⟨e1p1 x.1, LinearMap.mem_ker.mpr (by
        rw [← hd1_p1, LinearMap.mem_ker.mp x.2, map_zero])⟩
      invFun := fun y => ⟨e1p1.symm y.1, LinearMap.mem_ker.mpr (by
        apply e1p2.injective; rw [hd1_p1, e1p1.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero])⟩
      left_inv := fun x => by apply Subtype.ext; exact e1p1.symm_apply_apply x.1
      right_inv := fun y => by apply Subtype.ext; exact e1p1.apply_symm_apply y.1
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
  let eHom : (LinearMap.ker (filtD1 (emPathDGA n) (p + 1) q) ⧸
      (LinearMap.range (filtD1 (emPathDGA n) p q)).comap
        (LinearMap.ker (filtD1 (emPathDGA n) (p + 1) q)).subtype) ≃ₗ[ZMod 2]
      (LinearMap.ker (g.rTensor V) ⧸ Q) :=
    Submodule.Quotient.equiv _ _ eKer (by
      ext ⟨y, hy⟩
      simp only [Q, Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_range,
        Submodule.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨x, hx, ⟨z, hz⟩, hxy⟩
        refine ⟨e1p z, ?_⟩
        have h1 : e1p1 x = y := congrArg Subtype.val hxy
        rw [← hd1_p, hz, h1]
      · rintro ⟨z, hz⟩
        refine ⟨e1p1.symm y, LinearMap.mem_ker.mpr ?_, ⟨e1p.symm z, ?_⟩, Subtype.ext (e1p1.apply_symm_apply y)⟩
        · apply e1p2.injective; rw [hd1_p1, e1p1.apply_symm_apply, LinearMap.mem_ker.mp hy, map_zero]
        · apply e1p1.injective; rw [hd1_p, e1p.apply_symm_apply, e1p1.apply_symm_apply, hz])
  let fRight := eHom.toLinearMap.comp (filtE2SuccToHomD1 (emPathDGA n) p q)
  let fLeft := TensorProduct.map eNorm.toLinearMap (e2FiberRestr n q)
  have hfRight_bij : Function.Bijective fRight :=
    eHom.bijective.comp (filtE2SuccToHomD1_bijective (emPathDGA n) p q)
  have hfLeft_bij : Function.Bijective fLeft := by
    let eF : filtPage (emPathDGA n) 2 0 q ≃ₗ[ZMod 2] V :=
      LinearEquiv.ofBijective (e2FiberRestr n q) (e2FiberRestr_bijective n q w)
    have hEq : fLeft = (TensorProduct.congr eNorm eF).toLinearMap := by
      apply TensorProduct.ext'; intro b fx; rfl
    rw [hEq]; exact (TensorProduct.congr eNorm eF).bijective
  have hK := kunneth_hom_bijective (V := V) f g
  have hcomm : fRight.comp (TensorProduct.lift (e2TensorNormBilin n (p + 1) q)) =
      (kunnethHomMap (V := V) f g).comp fLeft := by
    apply TensorProduct.ext'
    intro b fx
    refine Submodule.Quotient.induction_on _ b fun bZ => ?_
    refine Submodule.Quotient.induction_on _ fx fun x => ?_
    let z : filtZ (emPathDGA n) 2 (p + 1) q :=
      ⟨cochainCastDGA (emPathDGA n) (by omega)
         (filtZ2Mul (emPathDGA n) (p + 1) 0 0 q (e2EdgeBaseNormZ n (p + 1) bZ) x).1,
       cochainCastDGA_mem_filt (emPathDGA n) _
         (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) (p + 1) 0 0 q (e2EdgeBaseNormZ n (p + 1) bZ) x).2.1),
       by
         rw [d_cochainCastDGA]
         exact cochainCastDGA_mem_filt (emPathDGA n) _
           (by simpa [Nat.add_zero] using (filtZ2Mul (emPathDGA n) (p + 1) 0 0 q (e2EdgeBaseNormZ n (p + 1) bZ) x).2.2)⟩
    have hcast : filtPageCast (emPathDGA n) (Nat.add_zero (p + 1)) (Nat.zero_add q)
        (e2Mul (emPathDGA n) (p + 1) 0 0 q (e2EdgeBaseNorm n (p + 1) (Submodule.Quotient.mk bZ))
          (mkFiltPage (emPathDGA n) 2 0 q x)) =
        mkFiltPage (emPathDGA n) 2 (p + 1) q z :=
      filtPageCast_mk' (emPathDGA n) (Nat.add_zero (p + 1)) (Nat.zero_add q) _
    have hz_ker : mkFiltPage (emPathDGA n) 1 (p + 1) q (filtZ2ToZ1 (emPathDGA n) (p + 1) q z) ∈
        LinearMap.ker (filtD1 (emPathDGA n) (p + 1) q) := by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := filtDenom (emPathDGA n) 1 (p + 2) q) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      apply Submodule.mem_sup_left
      exact cochainCastDGA_mem_filt (emPathDGA n) _ z.2.2
    have hL : (fRight.comp (TensorProduct.lift (e2TensorNormBilin n (p + 1) q)))
        (Submodule.Quotient.mk bZ ⊗ₜ[ZMod 2] mkFiltPage (emPathDGA n) 2 0 q x) =
        Submodule.mkQ Q (eKer ⟨mkFiltPage (emPathDGA n) 1 (p + 1) q
          (filtZ2ToZ1 (emPathDGA n) (p + 1) q z), hz_ker⟩) := by
      have h1 : TensorProduct.lift (e2TensorNormBilin n (p + 1) q)
          (Submodule.Quotient.mk bZ ⊗ₜ[ZMod 2] mkFiltPage (emPathDGA n) 2 0 q x) =
          filtPageCast (emPathDGA n) (Nat.add_zero (p + 1)) (Nat.zero_add q)
            (e2Mul (emPathDGA n) (p + 1) 0 0 q (e2EdgeBaseNorm n (p + 1) (Submodule.Quotient.mk bZ))
              (mkFiltPage (emPathDGA n) 2 0 q x)) := by
        rw [TensorProduct.lift.tmul]; rfl
      have h2 : fRight (mkFiltPage (emPathDGA n) 2 (p + 1) q z) =
          Submodule.mkQ Q (eKer ⟨mkFiltPage (emPathDGA n) 1 (p + 1) q
            (filtZ2ToZ1 (emPathDGA n) (p + 1) q z), hz_ker⟩) := rfl
      exact (LinearMap.comp_apply _ _ _).trans ((congrArg fRight (h1.trans hcast)).trans h2)
    have hR : ((kunnethHomMap f g).comp fLeft)
        (Submodule.Quotient.mk bZ ⊗ₜ[ZMod 2] mkFiltPage (emPathDGA n) 2 0 q x) =
        Submodule.mkQ Q ⟨bZ.1 ⊗ₜ[ZMod 2] simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x),
          LinearMap.mem_ker.mpr (by
            rw [LinearMap.rTensor_tmul, LinearMap.mem_ker.mp bZ.2, TensorProduct.zero_tmul])⟩ := by
      have hfL : fLeft (Submodule.Quotient.mk bZ ⊗ₜ[ZMod 2] mkFiltPage (emPathDGA n) 2 0 q x) =
          (Submodule.Quotient.mk (p := (LinearMap.range f).comap (LinearMap.ker g).subtype) bZ) ⊗ₜ[ZMod 2]
            simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x) :=
        TensorProduct.map_tmul eNorm.toLinearMap (e2FiberRestr n q) _ _
      exact (LinearMap.comp_apply (kunnethHomMap (V := V) f g) fLeft _).trans
        ((congrArg (kunnethHomMap (V := V) f g) hfL).trans
          (kunnethHomMap_mk_tmul (V := V) f g bZ (simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x))))
    refine hL.trans (Eq.trans ?_ hR.symm)
    congr 1; apply Subtype.ext
    apply (normCochainVEquivTensor B V (p + 1)).injective
    change (normCochainVEquivTensor B V (p + 1))
      ((normCochainVEquivTensor B V (p + 1)).symm
        (w.e1Equiv (p + 1) q (mkFiltPage (emPathDGA n) 1 (p + 1) q (filtZ2ToZ1 (emPathDGA n) (p + 1) q z)))) =
      normCochainSmulV bZ.1 (simpToCohomologyClass (emSimpSet n) q (e2FiberRestrZ n q x))
    rw [LinearEquiv.apply_symm_apply]
    exact w.e1Equiv_mul_base (p + 1) q bZ x
  have hcomp_bij : Function.Bijective (fRight.comp (TensorProduct.lift (e2TensorNormBilin n (p + 1) q))) := by
    rw [hcomm]; exact hK.comp hfLeft_bij
  exact (Function.Bijective.of_comp_iff' hfRight_bij _).mp hcomp_bij

/-- Bijectivity of `H^p_norm(K(ℤ₂, n+1)) ⊗ E_2^{0, q} → E_2^{p, q}`. -/
theorem e2TensorNorm_bijective (n p q : ℕ) (w : EMPathE1IdentWitness n) :
    Function.Bijective (TensorProduct.lift (e2TensorNormBilin n p q)) := by
  cases p with
  | zero => exact e2TensorNorm_zero_bijective n q w
  | succ p => exact e2TensorNorm_succ_bijective n p q w

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Homology
