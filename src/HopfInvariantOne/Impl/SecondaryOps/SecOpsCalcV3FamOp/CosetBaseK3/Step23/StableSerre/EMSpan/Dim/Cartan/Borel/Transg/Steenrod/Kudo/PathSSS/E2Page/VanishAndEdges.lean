import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.VanishAndEdges

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.PathDGA
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.EdgesAndD1

/-! ## Section 1: Vanishing of Positive Total Cohomology via Extra Degeneracy -/

private def shiftDownHom {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk (m + 1))
    (hpos : 0 < (α.toOrderHom 0).1) : SimplexCategory.mk n ⟶ SimplexCategory.mk m :=
  SimplexCategory.Hom.mk
    ⟨fun i => ⟨(α.toOrderHom i).1 - 1, by
      have hle : (α.toOrderHom i).1 < m + 2 := (α.toOrderHom i).2
      have hge : 1 ≤ (α.toOrderHom i).1 :=
        le_trans hpos (α.toOrderHom.monotone (Fin.zero_le i))
      change (α.toOrderHom i).1 - 1 < m + 1; omega⟩,
     fun _ _ h => Nat.sub_le_sub_right (α.toOrderHom.monotone h) 1⟩

private def conePath (n m : ℕ) (b : EMPathCochain n m) : EMPathCochain n (m + 1) :=
  ⟨fun α => if h : 0 < (α.toOrderHom 0).1 then b.1 (shiftDownHom α h) else 0,
   fun α hα => by
     dsimp only
     by_cases h : 0 < (α.toOrderHom 0).1
     · rw [dif_pos h]
       apply b.2
       intro hinj; apply hα; intro i j hij; apply hinj; apply Fin.ext
       change (α.toOrderHom i).1 - 1 = (α.toOrderHom j).1 - 1; rw [hij]
     · rw [dif_neg h]⟩

private lemma conePath_d0 (n m : ℕ) (b : EMPathCochain n m) :
    (emPathSimpSet n).map (SimplexCategory.δ 0) (conePath n m b) = b := by
  apply Subtype.ext; funext α
  change (if h : 0 < ((α ≫ SimplexCategory.δ 0).toOrderHom 0).1
    then b.1 (shiftDownHom (α ≫ SimplexCategory.δ 0) h) else 0) = b.1 α
  have hpos : 0 < ((α ≫ SimplexCategory.δ 0).toOrderHom 0).1 := by
    change 0 < ((0 : Fin (m + 2)).succAbove (α.toOrderHom 0)).1
    rw [Fin.succAbove_zero]; exact Nat.succ_pos _
  rw [dif_pos hpos]
  apply congrArg b.1; ext i
  change ((0 : Fin (m + 2)).succAbove (α.toOrderHom i)).1 - 1 = (α.toOrderHom i).1
  rw [Fin.succAbove_zero]; simp

private lemma succAbove_succ_val {m : ℕ} (i : Fin (m + 2)) (x : Fin (m + 2)) :
    (i.succ.succAbove x).1 =
      if x.1 = 0 then 0
      else (i.succAbove ⟨x.1 - 1, by have := x.2; omega⟩).1 + 1 := by
  by_cases h0 : x.1 = 0
  · rw [if_pos h0]
    have hlt : x.castSucc < i.succ := by rw [Fin.lt_def]; simp [h0]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact h0
  · rw [if_neg h0]
    simp only [Fin.succAbove]
    split_ifs with h1 h2 h2
    · simp only [Fin.coe_castSucc]; omega
    · exfalso; rw [Fin.lt_def] at h1 h2
      simp only [Fin.coe_castSucc, Fin.val_succ] at h1 h2; omega
    · exfalso; rw [Fin.lt_def] at h1 h2
      simp only [Fin.coe_castSucc, Fin.val_succ] at h1 h2; omega
    · simp only [Fin.val_succ]; omega

private lemma conePath_dsucc (n m : ℕ) (i : Fin (m + 2)) (b : EMPathCochain n (m + 1)) :
    (emPathSimpSet n).map (SimplexCategory.δ i.succ) (conePath n (m + 1) b) =
      conePath n m ((emPathSimpSet n).map (SimplexCategory.δ i) b) := by
  apply Subtype.ext; funext α
  change (if h : 0 < ((α ≫ SimplexCategory.δ i.succ).toOrderHom 0).1
    then b.1 (shiftDownHom (α ≫ SimplexCategory.δ i.succ) h) else 0) =
    (if h' : 0 < (α.toOrderHom 0).1
    then b.1 (shiftDownHom α h' ≫ SimplexCategory.δ i) else 0)
  by_cases h' : 0 < (α.toOrderHom 0).1
  · have hpos : 0 < ((α ≫ SimplexCategory.δ i.succ).toOrderHom 0).1 := by
      change 0 < (i.succ.succAbove (α.toOrderHom 0)).1
      rw [succAbove_succ_val, if_neg (by omega)]; exact Nat.succ_pos _
    rw [dif_pos hpos, dif_pos h']
    apply congrArg b.1; ext j
    change (i.succ.succAbove (α.toOrderHom j)).1 - 1 =
      (i.succAbove ((shiftDownHom α h').toOrderHom j)).1
    have hjpos : 0 < (α.toOrderHom j).1 :=
      lt_of_lt_of_le h' (α.toOrderHom.monotone (Fin.zero_le j))
    rw [succAbove_succ_val, if_neg (by omega)]; rfl
  · have h0 : (α.toOrderHom 0).1 = 0 := by omega
    have hnot : ¬ 0 < ((α ≫ SimplexCategory.δ i.succ).toOrderHom 0).1 := by
      change ¬ 0 < (i.succ.succAbove (α.toOrderHom 0)).1
      rw [succAbove_succ_val, if_pos h0]; omega
    rw [dif_neg hnot, dif_neg h']

theorem emPathDGA_total_cohom_vanish (n m : ℕ) (z : (emPathDGA n).cochain (m + 1))
    (hz : (emPathDGA n).d (m + 1) z = 0) :
    ∃ w : (emPathDGA n).cochain m, (emPathDGA n).d m w = z := by
  refine ⟨fun b => z (conePath n m b), ?_⟩
  funext b
  have hdz : ∑ i : Fin (m + 3), z ((emPathSimpSet n).map (SimplexCategory.δ i) (conePath n (m + 1) b)) = 0 :=
    congrFun hz (conePath n (m + 1) b)
  rw [Fin.sum_univ_succ, conePath_d0] at hdz
  have htail : (∑ i : Fin (m + 2),
      z ((emPathSimpSet n).map (SimplexCategory.δ i.succ) (conePath n (m + 1) b))) =
      ((emPathDGA n).d m (fun c => z (conePath n m c))) b :=
    Finset.sum_congr rfl fun i _ => by rw [conePath_dsucc]
  rw [htail] at hdz
  have hadd := congrArg (· + z b) hdz
  simp only [zero_add] at hadd
  rw [add_comm (z b), add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
  exact hadd

/-! ## Section 2: Cup Product Compatibility on Simplicial and Normalized Cohomology -/

private lemma eqRec_zero {S : SimpSet} {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (h ▸ (0 : SimpCochain S m₁)) = 0 := by subst h; rfl

private def simpCocycMul (S : SimpSet) (p q : ℕ) :
    LinearMap.ker (simpCoboundary S p) →ₗ[ZMod 2]
      LinearMap.ker (simpCoboundary S q) →ₗ[ZMod 2] LinearMap.ker (simpCoboundary S (p + q)) :=
  LinearMap.mk₂ (ZMod 2)
    (fun a b => ⟨simpCupCochain S p q a.1 b.1, by
      rw [LinearMap.mem_ker, simpCoboundary_simpCupCochain,
          LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2]
      simp [map_zero, eqRec_zero]⟩)
    (fun _ _ _ => by apply Subtype.ext; simp [map_add])
    (fun _ _ _ => by apply Subtype.ext; simp [map_smul])
    (fun _ _ _ => by apply Subtype.ext; simp [map_add])
    (fun _ _ _ => by apply Subtype.ext; simp [map_smul])

private lemma simpCocycMul_right_cobdry (S : SimpSet) (p q : ℕ)
    (a : LinearMap.ker (simpCoboundary S p)) (β : SimpCochain S q) :
    simpToCohomologyClass S (p + (q + 1)) (simpCocycMul S p (q + 1) a (simpCoboundaryToKer S q β)) = 0 := by
  change Submodule.Quotient.mk (simpCocycMul S p (q + 1) a (simpCoboundaryToKer S q β)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨simpCupCochain S p q a.1 β, ?_⟩
  apply Subtype.ext
  change simpCoboundary S (p + q) (simpCupCochain S p q a.1 β) =
    simpCupCochain S p (q + 1) a.1 (simpCoboundary S q β)
  rw [simpCoboundary_simpCupCochain, LinearMap.mem_ker.mp a.2]
  simp [map_zero, eqRec_zero]

private lemma simpCocycMul_left_cobdry_zero (S : SimpSet) (p : ℕ)
    (α : SimpCochain S p) (b : LinearMap.ker (simpCoboundary S 0)) :
    simpToCohomologyClass S ((p + 1) + 0) (simpCocycMul S (p + 1) 0 (simpCoboundaryToKer S p α) b) = 0 := by
  change Submodule.Quotient.mk (simpCocycMul S (p + 1) 0 (simpCoboundaryToKer S p α) b) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨simpCupCochain S p 0 α b.1, ?_⟩
  apply Subtype.ext
  change simpCoboundary S (p + 0) (simpCupCochain S p 0 α b.1) =
    simpCupCochain S (p + 1) 0 (simpCoboundary S p α) b.1
  rw [simpCoboundary_simpCupCochain, LinearMap.mem_ker.mp b.2]
  simp [map_zero]

private lemma simpCocycMul_left_cobdry_succ (S : SimpSet) (p q : ℕ)
    (α : SimpCochain S p) (b : LinearMap.ker (simpCoboundary S (q + 1))) :
    simpToCohomologyClass S ((p + 1) + (q + 1))
      (simpCocycMul S (p + 1) (q + 1) (simpCoboundaryToKer S p α) b) = 0 := by
  change Submodule.Quotient.mk (simpCocycMul S (p + 1) (q + 1) (simpCoboundaryToKer S p α) b) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : SimpCochain S m₁),
      simpCoboundary S m₂ (h ▸ u) = (congrArg (· + 1) h) ▸ simpCoboundary S m₁ u := by
    intro _ _ h _; subst h; rfl
  have htr : ∀ {m₁ m₂ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₁) (u : SimpCochain S m₁),
      h2 ▸ (h1 ▸ u) = u := fun h1 _ _ => by subst h1; rfl
  let w : SimpCochain S ((p + 1) + q) :=
    (by omega : p + (q + 1) = (p + 1) + q) ▸ simpCupCochain S p (q + 1) α b.1
  refine ⟨w, ?_⟩
  apply Subtype.ext
  change simpCoboundary S ((p + 1) + q) w =
    simpCupCochain S (p + 1) (q + 1) (simpCoboundary S p α) b.1
  dsimp only [w]
  rw [hcast, simpCoboundary_simpCupCochain, LinearMap.mem_ker.mp b.2]
  simp only [map_zero, add_zero]
  exact htr _ _ _

/-- Simplicial cup product on `SimpCohomology S`. -/
def simpCupClass (S : SimpSet) :
    ∀ p q : ℕ, SimpCohomology S p →ₗ[ZMod 2] SimpCohomology S q →ₗ[ZMod 2] SimpCohomology S (p + q)
  | 0, 0 => simpCocycMul S 0 0
  | 0, q + 1 =>
    { toFun := fun a =>
        Submodule.liftQ (LinearMap.range (simpCoboundaryToKer S q))
          ((simpToCohomologyClass S (0 + (q + 1))).comp (simpCocycMul S 0 (q + 1) a))
          (by rintro _ ⟨β, rfl⟩; exact simpCocycMul_right_cobdry S 0 q a β)
      map_add' := fun a₁ a₂ => by
        apply Submodule.linearMap_qext; apply LinearMap.ext; intro b
        simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply,
          Submodule.liftQ_apply, map_add]
      map_smul' := fun r a => by
        apply Submodule.linearMap_qext; apply LinearMap.ext; intro b
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
          Submodule.liftQ_apply, RingHom.id_apply, map_smul] }
  | p + 1, 0 =>
    Submodule.liftQ (LinearMap.range (simpCoboundaryToKer S p))
      { toFun := fun a => (simpToCohomologyClass S ((p + 1) + 0)).comp (simpCocycMul S (p + 1) 0 a)
        map_add' := fun a₁ a₂ => by
          apply LinearMap.ext; intro b
          simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
        map_smul' := fun r a => by
          apply LinearMap.ext; intro b
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul] }
      (by rintro _ ⟨α, rfl⟩; apply LinearMap.ext; intro b; exact simpCocycMul_left_cobdry_zero S p α b)
  | p + 1, q + 1 =>
    Submodule.liftQ (LinearMap.range (simpCoboundaryToKer S p))
      { toFun := fun a =>
          Submodule.liftQ (LinearMap.range (simpCoboundaryToKer S q))
            ((simpToCohomologyClass S ((p + 1) + (q + 1))).comp (simpCocycMul S (p + 1) (q + 1) a))
            (by rintro _ ⟨β, rfl⟩; exact simpCocycMul_right_cobdry S (p + 1) q a β)
        map_add' := fun a₁ a₂ => by
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro b
          simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply,
            Submodule.liftQ_apply, map_add]
        map_smul' := fun r a => by
          apply Submodule.linearMap_qext; apply LinearMap.ext; intro b
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
            Submodule.liftQ_apply, RingHom.id_apply, map_smul] }
      (by
        rintro _ ⟨α, rfl⟩
        apply Submodule.linearMap_qext; apply LinearMap.ext; intro b
        exact simpCocycMul_left_cobdry_succ S p q α b)

private lemma geomRealUnitCohom_cup (S : SimpSet) (p q : ℕ)
    (x : SingCohomology (GeomReal S) p) (y : SingCohomology (GeomReal S) q) :
    geomRealUnitCohom S (p + q) (cupProduct p q x y) =
      simpCupClass S p q (geomRealUnitCohom S p x) (geomRealUnitCohom S q y) := by
  have hcoch : ∀ (a : SingCochain (GeomReal S) p) (b : SingCochain (GeomReal S) q),
      simpCochainPullback (geomRealUnit S) (p + q) (cupCochain p q a b) =
        simpCupCochain S p q (simpCochainPullback (geomRealUnit S) p a)
          (simpCochainPullback (geomRealUnit S) q b) := by
    intro a b; ext σ
    change a (((geomRealUnit S).toFun (p + q) σ).comp (frontFaceMap p q)) *
        b (((geomRealUnit S).toFun (p + q) σ).comp (backFaceMap p q)) =
      a ((geomRealUnit S).toFun p (S.map (frontSimplexHom p q) σ)) *
        b ((geomRealUnit S).toFun q (S.map (backSimplexHom p q) σ))
    rw [(geomRealUnit S).naturality (frontSimplexHom p q) σ,
        (geomRealUnit S).naturality (backSimplexHom p q) σ]
    rfl
  cases p with
  | zero =>
    cases q with
    | zero => apply Subtype.ext; exact hcoch x.1 y.1
    | succ q =>
      refine Submodule.Quotient.induction_on _ y fun b => ?_
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact hcoch x.1 b.1
  | succ p =>
    cases q with
    | zero =>
      refine Submodule.Quotient.induction_on _ x fun a => ?_
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact hcoch a.1 y.1
    | succ q =>
      refine Submodule.Quotient.induction_on _ x fun a => ?_
      refine Submodule.Quotient.induction_on _ y fun b => ?_
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact hcoch a.1 b.1

lemma simpCupCochain_mem_norm (S : SimpSet) {p q : ℕ}
    (a : NormSimpCochain S p) (b : NormSimpCochain S q) :
    simpCupCochain S p q a.1 b.1 ∈ NormSimpCochain S (p + q) := by
  rintro _ ⟨k, α, τ', hk, rfl⟩
  change a.1 (S.map (frontSimplexHom p q) (S.map α τ')) *
    b.1 (S.map (backSimplexHom p q) (S.map α τ')) = 0
  let mid : Fin ((SimplexCategory.mk (p + q)).len + 1) :=
    ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
  let r : ℕ := (α.toOrderHom mid).1
  have hrk : r ≤ k := Nat.le_of_lt_succ (α.toOrderHom mid).2
  by_cases h1 : r < p
  · have hzero : a.1 (S.map (frontSimplexHom p q) (S.map α τ')) = 0 := by
      apply a.2
      let β : SimplexCategory.mk p ⟶ SimplexCategory.mk r :=
        SimplexCategory.Hom.mk ⟨fun i => ⟨(α.toOrderHom ((frontSimplexHom p q).toOrderHom i)).1, by
          have hle := α.toOrderHom.monotone (show (frontSimplexHom p q).toOrderHom i ≤ mid from
            Fin.le_def.mpr (Nat.le_of_lt_succ i.2))
          exact Nat.lt_succ_of_le hle⟩,
          fun _ _ h => α.toOrderHom.monotone ((frontSimplexHom p q).toOrderHom.monotone h)⟩
      let ι : SimplexCategory.mk r ⟶ SimplexCategory.mk k :=
        SimplexCategory.Hom.mk ⟨fun i => ⟨i.1, by have hi : i.1 < r + 1 := i.2; change i.1 < k + 1; omega⟩,
          fun _ _ h => h⟩
      refine ⟨r, β, S.map ι τ', h1, ?_⟩
      rw [← S.map_comp, ← S.map_comp]; congr 1
    rw [hzero, zero_mul]
  · have h2 : k - r < q := by omega
    have hzero : b.1 (S.map (backSimplexHom p q) (S.map α τ')) = 0 := by
      apply b.2
      let β : SimplexCategory.mk q ⟶ SimplexCategory.mk (k - r) :=
        SimplexCategory.Hom.mk ⟨fun j => ⟨(α.toOrderHom ((backSimplexHom p q).toOrderHom j)).1 - r, by
          have hle : (α.toOrderHom ((backSimplexHom p q).toOrderHom j)).1 < k + 1 :=
            (α.toOrderHom ((backSimplexHom p q).toOrderHom j)).2
          change _ < (k - r) + 1; omega⟩,
          fun _ _ h => Nat.sub_le_sub_right
            (α.toOrderHom.monotone ((backSimplexHom p q).toOrderHom.monotone h)) r⟩
      let ι : SimplexCategory.mk (k - r) ⟶ SimplexCategory.mk k :=
        SimplexCategory.Hom.mk ⟨fun i => ⟨r + i.1, by
          have hi : i.1 < (k - r) + 1 := i.2
          change r + i.1 < k + 1; omega⟩, fun _ _ h => Nat.add_le_add_left h r⟩
      refine ⟨k - r, β, S.map ι τ', h2, ?_⟩
      rw [← S.map_comp, ← S.map_comp]; congr 1; ext j
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, β, ι]
      have hge : r ≤ (α.toOrderHom ((backSimplexHom p q).toOrderHom j)).1 :=
        α.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_add_right p j.1))
      exact Nat.add_sub_of_le hge
    rw [hzero, mul_zero]

private def mkNormCohom (S : SimpSet) :
    ∀ p : ℕ, LinearMap.ker (normSimpCoboundary S p) →ₗ[ZMod 2] NormSimpCohomology S p
  | 0 => LinearMap.id
  | _ + 1 => Submodule.mkQ _

private lemma mkNormCohom_surj (S : SimpSet) (p : ℕ) (u : NormSimpCohomology S p) :
    ∃ a, mkNormCohom S p a = u := by
  cases p with
  | zero => exact ⟨u, rfl⟩
  | succ p => exact Submodule.Quotient.mk_surjective _ u

private lemma normToSimpCohom_mk (S : SimpSet) (p : ℕ)
    (a : LinearMap.ker (normSimpCoboundary S p)) :
    normToSimpCohom S p (mkNormCohom S p a) =
      simpToCohomologyClass S p ⟨a.1.1, congrArg Subtype.val a.2⟩ := by
  cases p <;> rfl

private lemma e2EdgeBaseNorm_mk (n p : ℕ)
    (a : LinearMap.ker (normSimpCoboundary (emSimpSet (n + 1)) p)) :
    e2EdgeBaseNorm n p (mkNormCohom (emSimpSet (n + 1)) p a) =
      mkFiltPage (emPathDGA n) 2 p 0 (e2EdgeBaseNormZ n p a) := by
  cases p <;> rfl

theorem e2EdgeBaseNorm_one (n : ℕ) (u₀ : NormSimpCohomology (emSimpSet (n + 1)) 0)
    (hu₀ : normToSimpCohom (emSimpSet (n + 1)) 0 u₀ =
      geomRealUnitCohom (emSimpSet (n + 1)) 0 (cohomologyOne (emSpace (n + 1)))) :
    e2EdgeBaseNorm n 0 u₀ = e2One (emPathDGA n) := by
  have hval : u₀.1.1 = fun _ => 1 := congrArg Subtype.val hu₀
  change mkFiltPage (emPathDGA n) 2 0 0 (e2EdgeBaseNormZ n 0 u₀) = e2One (emPathDGA n)
  apply congrArg (mkFiltPage (emPathDGA n) 2 0 0)
  apply Subtype.ext; funext σ
  change u₀.1.1 ((emPathProj n).toFun 0 σ) = 1
  rw [hval]

theorem e2EdgeBaseNorm_mul (n p₁ p₂ : ℕ)
    (x₁ : SingCohomology (emSpace (n + 1)) p₁) (x₂ : SingCohomology (emSpace (n + 1)) p₂)
    (u₁ : NormSimpCohomology (emSimpSet (n + 1)) p₁)
    (u₂ : NormSimpCohomology (emSimpSet (n + 1)) p₂)
    (u₁₂ : NormSimpCohomology (emSimpSet (n + 1)) (p₁ + p₂))
    (h1 : normToSimpCohom (emSimpSet (n + 1)) p₁ u₁ = geomRealUnitCohom (emSimpSet (n + 1)) p₁ x₁)
    (h2 : normToSimpCohom (emSimpSet (n + 1)) p₂ u₂ = geomRealUnitCohom (emSimpSet (n + 1)) p₂ x₂)
    (h12 : normToSimpCohom (emSimpSet (n + 1)) (p₁ + p₂) u₁₂ =
      geomRealUnitCohom (emSimpSet (n + 1)) (p₁ + p₂) (cupProduct p₁ p₂ x₁ x₂)) :
    e2EdgeBaseNorm n (p₁ + p₂) u₁₂ =
      e2Mul (emPathDGA n) p₁ 0 p₂ 0 (e2EdgeBaseNorm n p₁ u₁) (e2EdgeBaseNorm n p₂ u₂) := by
  obtain ⟨a, rfl⟩ := mkNormCohom_surj (emSimpSet (n + 1)) p₁ u₁
  obtain ⟨b, rfl⟩ := mkNormCohom_surj (emSimpSet (n + 1)) p₂ u₂
  have ha0 : simpCoboundary (emSimpSet (n + 1)) p₁ a.1.1 = 0 := congrArg Subtype.val a.2
  have hb0 : simpCoboundary (emSimpSet (n + 1)) p₂ b.1.1 = 0 := congrArg Subtype.val b.2
  let ab : LinearMap.ker (normSimpCoboundary (emSimpSet (n + 1)) (p₁ + p₂)) :=
    ⟨⟨simpCupCochain (emSimpSet (n + 1)) p₁ p₂ a.1.1 b.1.1,
      simpCupCochain_mem_norm (emSimpSet (n + 1)) a.1 b.1⟩,
     by
       apply Subtype.ext
       change simpCoboundary (emSimpSet (n + 1)) (p₁ + p₂) _ = 0
       rw [simpCoboundary_simpCupCochain, ha0, hb0]
       simp [map_zero, eqRec_zero]⟩
  have huab_eq : u₁₂ = mkNormCohom (emSimpSet (n + 1)) (p₁ + p₂) ab := by
    apply (normSimpCohomIso (emSimpSet (n + 1)) (p₁ + p₂)).1
    rw [h12, geomRealUnitCohom_cup, ← h1, ← h2,
        normToSimpCohom_mk, normToSimpCohom_mk, normToSimpCohom_mk]
    cases p₁ <;> cases p₂ <;> rfl
  rw [huab_eq, e2EdgeBaseNorm_mk, e2EdgeBaseNorm_mk, e2EdgeBaseNorm_mk]
  apply congrArg (mkFiltPage (emPathDGA n) 2 (p₁ + p₂) 0)
  apply Subtype.ext; funext σ
  change a.1.1 ((emSimpSet (n + 1)).map (frontSimplexHom p₁ p₂) ((emPathProj n).toFun (p₁ + p₂) σ)) *
      b.1.1 ((emSimpSet (n + 1)).map (backSimplexHom p₁ p₂) ((emPathProj n).toFun (p₁ + p₂) σ)) =
    a.1.1 ((emPathProj n).toFun p₁ ((emPathSimpSet n).map (frontSimplexHom p₁ p₂) σ)) *
      b.1.1 ((emPathProj n).toFun p₂ ((emPathSimpSet n).map (backSimplexHom p₁ p₂) σ))
  rw [(emPathProj n).naturality, (emPathProj n).naturality]

theorem e2FiberRestr_one (n : ℕ) :
    e2FiberRestr n 0 (e2One (emPathDGA n)) =
      geomRealUnitCohom (emSimpSet n) 0 (cohomologyOne (emSpace n)) := by
  apply Subtype.ext; ext x; rfl

private lemma simpCupCochain_cast {S : SimpSet} {m₁ m₂ q₁ q₂ : ℕ}
    (h1 : m₁ = q₁) (h2 : m₂ = q₂) (h12 : m₁ + m₂ = q₁ + q₂)
    (a : SimpCochain S m₁) (b : SimpCochain S m₂) :
    (h12 ▸ simpCupCochain S m₁ m₂ a b) =
      simpCupCochain S q₁ q₂ (h1 ▸ a) (h2 ▸ b) := by
  subst h1; subst h2; rfl

theorem e2FiberRestr_mul (n q₁ q₂ : ℕ)
    (f₁ : SingCohomology (emSpace n) q₁) (f₂ : SingCohomology (emSpace n) q₂)
    (v₁ : filtPage (emPathDGA n) 2 0 q₁) (v₂ : filtPage (emPathDGA n) 2 0 q₂)
    (h1 : e2FiberRestr n q₁ v₁ = geomRealUnitCohom (emSimpSet n) q₁ f₁)
    (h2 : e2FiberRestr n q₂ v₂ = geomRealUnitCohom (emSimpSet n) q₂ f₂) :
    e2FiberRestr n (q₁ + q₂) (e2Mul (emPathDGA n) 0 q₁ 0 q₂ v₁ v₂) =
      geomRealUnitCohom (emSimpSet n) (q₁ + q₂) (cupProduct q₁ q₂ f₁ f₂) := by
  rw [geomRealUnitCohom_cup, ← h1, ← h2]
  refine Submodule.Quotient.induction_on _ v₁ fun a => ?_
  refine Submodule.Quotient.induction_on _ v₂ fun b => ?_
  have hcoch :
      simpCochainPullback (emPathFiberIncl n) (q₁ + q₂)
        (cochainCastDGA (emPathDGA n) (Nat.zero_add (q₁ + q₂))
          (filtZ2Mul (emPathDGA n) 0 q₁ 0 q₂ a b).1) =
      simpCupCochain (emSimpSet n) q₁ q₂
        (simpCochainPullback (emPathFiberIncl n) q₁ (cochainCastDGA (emPathDGA n) (Nat.zero_add q₁) a.1))
        (simpCochainPullback (emPathFiberIncl n) q₂ (cochainCastDGA (emPathDGA n) (Nat.zero_add q₂) b.1)) := by
    have hcomp : ∀ {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃) (u : SimpCochain (emPathSimpSet n) m₁),
        (h2 ▸ (h1 ▸ u)) = ((h1.trans h2) ▸ u) := by
      intro _ _ _ h1 h2 _; subst h1; subst h2; rfl
    change simpCochainPullback (emPathFiberIncl n) (q₁ + q₂)
      (Nat.zero_add (q₁ + q₂) ▸
        ((by omega : 0 + q₁ + (0 + q₂) = 0 + 0 + (q₁ + q₂)) ▸
          simpCupCochain (emPathSimpSet n) (0 + q₁) (0 + q₂) a.1 b.1)) = _
    rw [hcomp, simpCupCochain_cast (Nat.zero_add q₁) (Nat.zero_add q₂)]
    ext σ
    change (Nat.zero_add q₁ ▸ a.1) ((emPathSimpSet n).map (frontSimplexHom q₁ q₂) ((emPathFiberIncl n).toFun (q₁ + q₂) σ)) *
      (Nat.zero_add q₂ ▸ b.1) ((emPathSimpSet n).map (backSimplexHom q₁ q₂) ((emPathFiberIncl n).toFun (q₁ + q₂) σ)) = _
    rw [← (emPathFiberIncl n).naturality, ← (emPathFiberIncl n).naturality]; rfl
  cases q₁ <;> cases q₂
  · apply Subtype.ext; exact hcoch
  · apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact hcoch
  · apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact hcoch
  · apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact hcoch

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.VanishAndEdges
