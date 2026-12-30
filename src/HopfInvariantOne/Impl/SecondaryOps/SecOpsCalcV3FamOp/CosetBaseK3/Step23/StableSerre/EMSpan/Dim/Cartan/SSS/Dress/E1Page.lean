import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress.E1
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS.Diff

/-!
# Identification of the `E_1` Page and `d_1` Differential

Identifies `(dressDGA n).Epq 1 p q ≃ₗ[ZMod 2] ((emSimpSet (n + 1)).obj p → SimpCohomology (emSimpSet n) q)`
and proves that `dEpqRaw 1 p q` corresponds to the simplicial coboundary on the base
`emSimpSet (n + 1)` with coefficients in `SimpCohomology (emSimpSet n) q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress

open scoped DirectSum Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.SimpCup
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.DoubleComplexSS

/-- Extract the `(p, q)` cochain coordinate of an element of `(dressDGA n).T`. -/
def dressCoord {n : ℕ} (x : (dressDGA n).T) (p q : ℕ) : DressCochain n p q :=
  let y : DressTotal n := x
  y (p, q)

lemma dressCoord_add {n : ℕ} (x y : (dressDGA n).T) (p q : ℕ) :
    dressCoord (x + y) p q = dressCoord x p q + dressCoord y p q := by
  let x' : DressTotal n := x
  let y' : DressTotal n := y
  exact DFinsupp.add_apply x' y' (p, q)

lemma dressCoord_smul {n : ℕ} (r : ZMod 2) (x : (dressDGA n).T) (p q : ℕ) :
    dressCoord (r • x) p q = r • dressCoord x p q := by
  let x' : DressTotal n := x
  exact DFinsupp.smul_apply r x' (p, q)

lemma dressCoord_zero {n : ℕ} (p q : ℕ) :
    dressCoord (0 : (dressDGA n).T) p q = 0 := by
  exact DFinsupp.zero_apply (i := (p, q))

lemma dressCoord_dressOf_same (n p q : ℕ) (f : DressCochain n p q) :
    dressCoord (dressOf n p q f) p q = f :=
  dressOf_apply_same n p q f

lemma dressCoord_dressOf_ne (n p q p' q' : ℕ) (f : DressCochain n p q) (h : (p, q) ≠ (p', q')) :
    dressCoord (dressOf n p q f) p' q' = 0 :=
  dressOf_apply_ne n p q f (p', q') h

private lemma dressCoord_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (dressDGA n).T) (p q : ℕ) :
    dressCoord (∑ i ∈ s, f i) p q = ∑ i ∈ s, dressCoord (f i) p q := by
  induction s using Finset.induction_on with
  | empty => simp [dressCoord_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dressCoord_add, ih]

private lemma dressTotal_comp_apply (n p q : ℕ) (x : (dressDGA n).T) :
    dressCoord ((dressDGA n).comp p q x) p q = dressCoord x p q := by
  have hx := (dressDGA n).sum_comp x
  have h1 := congrArg (fun u : (dressDGA n).T => dressCoord u p q) hx
  dsimp only at h1
  rw [dressCoord_finset_sum] at h1
  have hterm : ∀ pq ∈ (DirectSum.decompose (fun i : ℕ × ℕ => (dressDGA n).piece i.1 i.2) x).support,
      dressCoord ((dressDGA n).comp pq.1 pq.2 x) p q =
        if pq = (p, q) then dressCoord ((dressDGA n).comp p q x) p q else 0 := by
    intro pq _
    by_cases h : pq = (p, q)
    · subst h; rw [if_pos rfl]
    · rw [if_neg h]
      rcases (dressDGA n).comp_mem pq.1 pq.2 x with ⟨f, hf⟩
      rw [← hf]
      exact dressCoord_dressOf_ne n pq.1 pq.2 p q f h
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h1
  split_ifs at h1 with hmem
  · exact h1
  · have hc : (dressDGA n).comp p q x = 0 := by
      dsimp only [BigradedDGA.comp, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap]
      have h0 : DirectSum.decompose (fun i : ℕ × ℕ => (dressDGA n).piece i.1 i.2) x (p, q) = 0 := by
        simpa only [DFinsupp.mem_support_iff, ne_eq, not_not] using hmem
      change ((DirectSum.decompose (fun i : ℕ × ℕ => (dressDGA n).piece i.1 i.2) x (p, q)).1 :
        (dressDGA n).T) = 0
      rw [h0]; rfl
    rw [hc, dressCoord_zero, h1]

private lemma dressTotal_comp_eq_dressOf (n p q : ℕ) (x : (dressDGA n).T) :
    (dressDGA n).comp p q x = dressOf n p q (dressCoord x p q) := by
  rcases (dressDGA n).comp_mem p q x with ⟨f, hf⟩
  have hfg : f = dressCoord x p q := by
    have h1 := dressTotal_comp_apply n p q x
    rw [← hf, dressCoord_dressOf_same] at h1
    exact h1
  rw [← hf, hfg]

private lemma dressTotal_mem_F_apply_zero {n k p q : ℕ} {x : (dressDGA n).T}
    (hx : x ∈ (dressDGA n).F k) (hp : p < k) : dressCoord x p q = 0 := by
  have h0 : (dressDGA n).comp p q x = 0 := hx p q hp
  rw [dressTotal_comp_eq_dressOf] at h0
  have h1 := congrArg (fun u : (dressDGA n).T => dressCoord u p q) h0
  simpa only [dressCoord_dressOf_same, dressCoord_zero] using h1

private lemma dressTotal_dh_apply_zero_of_mem_F {n p q : ℕ} {y : (dressDGA n).T}
    (hy : y ∈ (dressDGA n).F p) : dressCoord ((dressDGA n).dh y) p q = 0 := by
  have h0 : (dressDGA n).comp p q ((dressDGA n).dh y) = 0 := by
    rw [(dressDGA n).comp_dh p q y]
    split_ifs with hp
    · rw [hy (p - 1) q (by omega), map_zero]
    · rfl
  rw [dressTotal_comp_eq_dressOf] at h0
  have h2 := congrArg (fun u : (dressDGA n).T => dressCoord u p q) h0
  simpa only [dressCoord_dressOf_same, dressCoord_zero] using h2

private lemma dressTotal_dv_apply_zero (n p : ℕ) (y : (dressDGA n).T) :
    dressCoord ((dressDGA n).dv y) p 0 = 0 := by
  have h0 : (dressDGA n).comp p 0 ((dressDGA n).dv y) = 0 := by
    rw [(dressDGA n).comp_dv p 0 y]
    simp
  rw [dressTotal_comp_eq_dressOf] at h0
  have h2 := congrArg (fun u : (dressDGA n).T => dressCoord u p 0) h0
  simpa only [dressCoord_dressOf_same, dressCoord_zero] using h2

private lemma dressTotal_dv_apply_succ (n p q : ℕ) (y : (dressDGA n).T) :
    dressCoord ((dressDGA n).dv y) p (q + 1) =
      simpCoboundary (dressColSimpSet n p) q (dressCoord y p q) := by
  have h1 : (dressDGA n).comp p (q + 1) ((dressDGA n).dv y) =
      (dressDGA n).dv ((dressDGA n).comp p q y) := by
    rw [(dressDGA n).comp_dv p (q + 1) y]
    simp
  rw [dressTotal_comp_eq_dressOf, dressTotal_comp_eq_dressOf] at h1
  change dressOf n p (q + 1) (dressCoord ((dressDGA n).dv y) p (q + 1)) =
    dressDv n (dressOf n p q (dressCoord y p q)) at h1
  rw [dressDv_of] at h1
  have h2 := congrArg (fun u : (dressDGA n).T => dressCoord u p (q + 1)) h1
  simpa only [dressCoord_dressOf_same] using h2

private lemma dressZ1_vertical_cocycle {n p q : ℕ} (x : (dressDGA n).Z 1 p q) :
    simpCoboundary (dressColSimpSet n p) q (dressCoord x.1 p q) = 0 := by
  have hd0 : dressCoord ((dressDGA n).d x.1) p (q + 1) = 0 :=
    dressTotal_mem_F_apply_zero x.2.2 (by omega)
  have hdh0 : dressCoord ((dressDGA n).dh x.1) p (q + 1) = 0 :=
    dressTotal_dh_apply_zero_of_mem_F x.2.1.1
  rw [BigradedDGA.d_apply, dressCoord_add, hdh0, zero_add, dressTotal_dv_apply_succ] at hd0
  exact hd0

/-- Map `(dressDGA n).Epq 1 p q → SimpCohomology (dressColSimpSet n p) q`. -/
noncomputable def epq1ToColCohom (n p q : ℕ) :
    (dressDGA n).Epq 1 p q →ₗ[ZMod 2] SimpCohomology (dressColSimpSet n p) q :=
  Submodule.liftQ (((dressDGA n).B 1 p q).comap ((dressDGA n).Z 1 p q).subtype)
    { toFun := fun x => simpToCohomologyClass (dressColSimpSet n p) q
        ⟨dressCoord x.1 p q, dressZ1_vertical_cocycle x⟩
      map_add' := fun x y => by
        dsimp only; rw [← map_add]; congr 1
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1 }
    (fun x hx => by
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, hsum⟩
      rcases hv.2 with ⟨y, hyF, rfl⟩
      have hyFp : y ∈ (dressDGA n).F p := (dressDGA n).F_antitone (by omega) hyF
      have hu0 : dressCoord u p q = 0 := dressTotal_mem_F_apply_zero hu.2 (by omega)
      have hdh0 : dressCoord ((dressDGA n).dh y) p q = 0 := dressTotal_dh_apply_zero_of_mem_F hyFp
      have hxval : dressCoord x.1 p q = dressCoord ((dressDGA n).dv y) p q := by
        have h := congrArg (fun w : (dressDGA n).T => dressCoord w p q) hsum.symm
        dsimp only at h
        rw [dressCoord_add, BigradedDGA.d_apply, dressCoord_add, hu0, hdh0, zero_add, zero_add] at h
        exact h
      cases q with
      | zero =>
        apply Subtype.ext
        change dressCoord x.1 p 0 = 0
        rw [hxval, dressTotal_dv_apply_zero]
      | succ q' =>
        change Submodule.Quotient.mk _ = (0 : SimpCohomology (dressColSimpSet n p) (q' + 1))
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨dressCoord y p q', Subtype.ext ?_⟩
        change simpCoboundary (dressColSimpSet n p) q' (dressCoord y p q') = dressCoord x.1 p (q' + 1)
        rw [hxval, dressTotal_dv_apply_succ])

private lemma dressPiece_le_F {n k p q : ℕ} (h : k ≤ p) {x : (dressDGA n).T}
    (hx : x ∈ (dressDGA n).piece p q) : x ∈ (dressDGA n).F k := by
  intro p' q' hp'
  rw [(dressDGA n).comp_of_mem p' q' hx, if_neg]
  intro heq; have := (Prod.mk.inj heq).1; omega

private lemma dressPiece_le_totPiece {n m p q : ℕ} (h : p + q = m) {x : (dressDGA n).T}
    (hx : x ∈ (dressDGA n).piece p q) : x ∈ (dressDGA n).totPiece m := by
  intro p' q' hne
  rw [(dressDGA n).comp_of_mem p' q' hx, if_neg]
  intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hne h

private lemma dressOf_mem_Z1 {n p q : ℕ} (c : LinearMap.ker (simpCoboundary (dressColSimpSet n p) q)) :
    (dressOf n p q c.1 : (dressDGA n).T) ∈ (dressDGA n).Z 1 p q := by
  have hpiece : (dressOf n p q c.1 : (dressDGA n).T) ∈ (dressDGA n).piece p q := ⟨c.1, rfl⟩
  refine ⟨⟨dressPiece_le_F (le_refl p) hpiece, dressPiece_le_totPiece rfl hpiece⟩, ?_⟩
  show (dressDGA n).d (dressOf n p q c.1) ∈ (dressDGA n).F (p + 1)
  change (dressDh n (dressOf n p q c.1) + dressDv n (dressOf n p q c.1) : (dressDGA n).T) ∈
    (dressDGA n).F (p + 1)
  rw [dressDv_of, c.2, map_zero, add_zero]
  exact dressPiece_le_F (le_refl (p + 1)) ((dressDGA n).dh_mem hpiece)

/-- Inverse map `SimpCohomology (dressColSimpSet n p) q → (dressDGA n).Epq 1 p q`. -/
noncomputable def colCohomToEpq1 (n p : ℕ) :
    ∀ q : ℕ, SimpCohomology (dressColSimpSet n p) q →ₗ[ZMod 2] (dressDGA n).Epq 1 p q
  | 0 =>
    { toFun := fun c => (dressDGA n).mkEpq 1 p 0 ⟨dressOf n p 0 c.1, dressOf_mem_Z1 c⟩
      map_add' := fun a b => by
        dsimp only; rw [← map_add]; congr 1; apply Subtype.ext; exact map_add _ a.1 b.1
      map_smul' := fun r a => by
        dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1; apply Subtype.ext; exact map_smul _ r a.1 }
  | q + 1 =>
    Submodule.liftQ (LinearMap.range (simpCoboundaryToKer (dressColSimpSet n p) q))
      { toFun := fun c => (dressDGA n).mkEpq 1 p (q + 1) ⟨dressOf n p (q + 1) c.1, dressOf_mem_Z1 c⟩
        map_add' := fun a b => by
          dsimp only; rw [← map_add]; congr 1; apply Subtype.ext; exact map_add _ a.1 b.1
        map_smul' := fun r a => by
          dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1; apply Subtype.ext; exact map_smul _ r a.1 }
      (fun c hc => by
        rcases hc with ⟨α, hα⟩
        have hα' : simpCoboundary (dressColSimpSet n p) q α = c.1 := congrArg Subtype.val hα
        change (dressDGA n).mkEpq 1 p (q + 1) ⟨dressOf n p (q + 1) c.1, dressOf_mem_Z1 c⟩ = 0
        rw [(dressDGA n).mkEpq_eq_zero]
        dsimp only
        let y : (dressDGA n).T := dressOf n p q α
        have hyP : y ∈ (dressDGA n).piece p q := ⟨α, rfl⟩
        have hyF : y ∈ (dressDGA n).F p := dressPiece_le_F (le_refl p) hyP
        have hdhP : (dressDGA n).dh y ∈ (dressDGA n).piece (p + 1) q := (dressDGA n).dh_mem hyP
        have hdhZ : (dressDGA n).dh y ∈ (dressDGA n).Z 1 p (q + 1) := by
          refine ⟨⟨dressPiece_le_F (by omega) hdhP, dressPiece_le_totPiece (by omega) hdhP⟩, ?_⟩
          show (dressDGA n).d ((dressDGA n).dh y) ∈ (dressDGA n).F (p + 1)
          rw [BigradedDGA.d_apply, (dressDGA n).dh_sq, zero_add]
          exact dressPiece_le_F (le_refl (p + 1)) ((dressDGA n).dv_mem hdhP)
        have hdvy : (dressDGA n).dv y = dressOf n p (q + 1) c.1 := by
          change dressDv n (dressOf n p q α) = _; rw [dressDv_of, hα']
        have hdyZ : (dressDGA n).d y ∈ (dressDGA n).Z 1 p (q + 1) := by
          rw [BigradedDGA.d_apply, hdvy]
          exact Submodule.add_mem _ hdhZ (dressOf_mem_Z1 c)
        have heq : (dressOf n p (q + 1) c.1 : (dressDGA n).T) =
            (dressDGA n).dh y + (dressDGA n).d y := by
          rw [BigradedDGA.d_apply, hdvy, ← add_assoc, (dressDGA n).add_self_eq_zero, zero_add]
        rw [heq]
        refine Submodule.add_mem _
          (Submodule.mem_sup_left ⟨hdhZ, dressPiece_le_F (le_refl (p + 1)) hdhP⟩)
          (Submodule.mem_sup_right ⟨hdyZ, ⟨y, (dressDGA n).F_antitone (by omega) hyF, rfl⟩⟩))

lemma colCohomToEpq1_toCohomologyClass (n p q : ℕ)
    (c : LinearMap.ker (simpCoboundary (dressColSimpSet n p) q)) :
    colCohomToEpq1 n p q (simpToCohomologyClass (dressColSimpSet n p) q c) =
      (dressDGA n).mkEpq 1 p q ⟨dressOf n p q c.1, dressOf_mem_Z1 c⟩ := by
  cases q <;> rfl

/-- Linear equivalence `(dressDGA n).Epq 1 p q ≃ₗ[ZMod 2] SimpCohomology (dressColSimpSet n p) q`. -/
noncomputable def epq1EquivColCohom (n p q : ℕ) :
    (dressDGA n).Epq 1 p q ≃ₗ[ZMod 2] SimpCohomology (dressColSimpSet n p) q :=
  LinearEquiv.ofLinear (epq1ToColCohom n p q) (colCohomToEpq1 n p q)
    (by
      apply LinearMap.ext; intro y
      have hy : ∃ c : LinearMap.ker (simpCoboundary (dressColSimpSet n p) q),
          simpToCohomologyClass (dressColSimpSet n p) q c = y := by
        cases q with
        | zero => exact ⟨y, rfl⟩
        | succ q' => exact Submodule.Quotient.mk_surjective _ y
      rcases hy with ⟨c, rfl⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply, colCohomToEpq1_toCohomologyClass]
      change simpToCohomologyClass (dressColSimpSet n p) q
        ⟨dressCoord (dressOf n p q c.1) p q, _⟩ = _
      congr 1; apply Subtype.ext; exact dressCoord_dressOf_same n p q c.1)
    (by
      apply LinearMap.ext; intro v
      induction v using Submodule.Quotient.induction_on with
      | _ x =>
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        change colCohomToEpq1 n p q
          (simpToCohomologyClass (dressColSimpSet n p) q ⟨dressCoord x.1 p q, _⟩) =
          (dressDGA n).mkEpq 1 p q x
        rw [colCohomToEpq1_toCohomologyClass, (dressDGA n).mkEpq_eq]
        let u : (dressDGA n).T := dressOf n p q (dressCoord x.1 p q)
        have hdiffF : u - x.1 ∈ (dressDGA n).F (p + 1) := by
          intro p' q' hp'
          rw [map_sub]
          by_cases h : p' = p
          · rw [h]
            by_cases hq : q' = q
            · rw [hq, dressTotal_comp_eq_dressOf, dressTotal_comp_eq_dressOf]
              dsimp only [u]
              rw [dressCoord_dressOf_same, sub_self]
            · have hx0 : (dressDGA n).comp p q' x.1 = 0 := x.2.1.2 p q' (by omega)
              have ho0 : (dressDGA n).comp p q' u = 0 := by
                rw [dressTotal_comp_eq_dressOf]
                dsimp only [u]
                rw [dressCoord_dressOf_ne n p q p q' _ (fun heq => hq (Prod.mk.inj heq).2.symm),
                  map_zero]
              rw [ho0, hx0, sub_zero]
          · have hlt : p' < p := by omega
            have hx0 : (dressDGA n).comp p' q' x.1 = 0 := x.2.1.1 p' q' hlt
            have ho0 : (dressDGA n).comp p' q' u = 0 := by
              rw [dressTotal_comp_eq_dressOf]
              dsimp only [u]
              rw [dressCoord_dressOf_ne n p q p' q' _ (fun heq => h (Prod.mk.inj heq).1.symm),
                map_zero]
            rw [ho0, hx0, sub_zero]
        exact Submodule.mem_sup_left ⟨Submodule.sub_mem _ (dressOf_mem_Z1 _) x.2, hdiffF⟩)

/-- Inclusion of a vertical fiber `dressColFiber n p σ` into `dressColSimpSet n p`. -/
def dressColFiberToCol (n p : ℕ) (σ : (emSimpSet (n + 1)).obj p) :
    SimpMap (dressColFiber n p σ) (dressColSimpSet n p) where
  toFun _ x := x.1
  naturality _ _ := rfl

/-- Evaluation of column cohomology on all fibers `σ : (emSimpSet (n + 1)).obj p`. -/
noncomputable def colCohomToFibers (n p q : ℕ) :
    SimpCohomology (dressColSimpSet n p) q →ₗ[ZMod 2]
      ((emSimpSet (n + 1)).obj p → SimpCohomology (emSimpSet n) q) where
  toFun y σ :=
    simpCohomologyMap (dressColFiberIncl n p σ) q
      (simpCohomologyMap (dressColFiberToCol n p σ) q y)
  map_add' y₁ y₂ := by funext σ; simp [map_add]
  map_smul' r y := by funext σ; simp [map_smul]

lemma colCohomToFibers_bijective (n p q : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (colCohomToFibers n p q) := by
  constructor
  · intro y₁ y₂ heq
    rw [← sub_eq_zero]
    have h0 : colCohomToFibers n p q (y₁ - y₂) = 0 := by
      rw [map_sub, heq, sub_self]
    set y := y₁ - y₂
    have hfib : ∀ σ : (emSimpSet (n + 1)).obj p,
        simpCohomologyMap (dressColFiberToCol n p σ) q y = 0 := by
      intro σ
      have hσ : simpCohomologyMap (dressColFiberIncl n p σ) q
          (simpCohomologyMap (dressColFiberToCol n p σ) q y) = 0 :=
        congrFun h0 σ
      have h1 := LinearMap.congr_fun (dressColFiberIncl_eval0_cohom (q := q) hn σ)
        (simpCohomologyMap (dressColFiberToCol n p σ) q y)
      rw [LinearMap.comp_apply, LinearMap.id_apply, hσ, map_zero] at h1
      exact h1.symm
    cases q with
    | zero =>
      apply Subtype.ext; ext x
      have hσ := congrArg (fun c : LinearMap.ker (simpCoboundary (dressColFiber n p x.base) 0) =>
        c.1 ⟨x, rfl⟩) (hfib x.base)
      exact hσ
    | succ q' =>
      obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← hφ]
      change Submodule.Quotient.mk φ = (0 : SimpCohomology (dressColSimpSet n p) (q' + 1))
      rw [Submodule.Quotient.mk_eq_zero]
      have hα : ∀ σ : (emSimpSet (n + 1)).obj p,
          ∃ α : SimpCochain (dressColFiber n p σ) q',
            simpCoboundary (dressColFiber n p σ) q' α =
              simpCochainPullback (dressColFiberToCol n p σ) (q' + 1) φ.1 := by
        intro σ
        have hfib' : simpCohomologyMap (dressColFiberToCol n p σ) (q' + 1)
            (Submodule.Quotient.mk φ) = 0 := by rw [hφ]; exact hfib σ
        have hσ := (Submodule.Quotient.mk_eq_zero _).mp hfib'
        rcases hσ with ⟨α, hα⟩
        exact ⟨α, congrArg Subtype.val hα⟩
      choose α hα using hα
      refine ⟨fun x => α x.base ⟨x, rfl⟩, Subtype.ext ?_⟩
      ext x
      have h := congrFun (hα x.base) ⟨x, rfl⟩
      exact h
  · intro g
    have hc : ∀ σ : (emSimpSet (n + 1)).obj p,
        ∃ c : LinearMap.ker (simpCoboundary (emSimpSet n) q),
          simpToCohomologyClass (emSimpSet n) q c = g σ := by
      intro σ
      cases q with
      | zero => exact ⟨g σ, rfl⟩
      | succ q' => exact Submodule.Quotient.mk_surjective _ (g σ)
    choose c hc using hc
    let φ : SimpCochain (dressColSimpSet n p) q :=
      fun x => (c x.base).1 ((dressColFiberEval0 n p x.base).toFun q ⟨x, rfl⟩)
    have hφ : simpCoboundary (dressColSimpSet n p) q φ = 0 := by
      ext x
      have hpull := congrFun
        (simpCoboundary_pullback (dressColFiberEval0 n p x.base) q (c x.base).1) ⟨x, rfl⟩
      have hc0 := congrFun (c x.base).2 ((dressColFiberEval0 n p x.base).toFun (q + 1) ⟨x, rfl⟩)
      change simpCoboundary (dressColFiber n p x.base) q
        (simpCochainPullback (dressColFiberEval0 n p x.base) q (c x.base).1) ⟨x, rfl⟩ = 0
      rw [hpull]
      exact hc0
    refine ⟨simpToCohomologyClass (dressColSimpSet n p) q ⟨φ, hφ⟩, ?_⟩
    funext σ
    have hpull : simpCohomologyMap (dressColFiberToCol n p σ) q
        (simpToCohomologyClass (dressColSimpSet n p) q ⟨φ, hφ⟩) =
        simpCohomologyMap (dressColFiberEval0 n p σ) q (g σ) := by
      rw [← hc σ]
      cases q with
      | zero =>
        apply Subtype.ext; ext x
        rcases x with ⟨x, hx⟩; subst hx; rfl
      | succ q' =>
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; ext x
        rcases x with ⟨x, hx⟩; subst hx; rfl
    change simpCohomologyMap (dressColFiberIncl n p σ) q
      (simpCohomologyMap (dressColFiberToCol n p σ) q _) = g σ
    rw [hpull]
    have hinv := LinearMap.congr_fun (dressColFiberEval0_incl_cohom (q := q) hn σ) (g σ)
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hinv

/-- Linear equivalence `(dressDGA n).Epq 1 p q ≃ₗ[ZMod 2] ((emSimpSet (n + 1)).obj p → SimpCohomology (emSimpSet n) q)`. -/
noncomputable def e1Equiv (n p q : ℕ) (hn : 1 ≤ n) :
    (dressDGA n).Epq 1 p q ≃ₗ[ZMod 2]
      ((emSimpSet (n + 1)).obj p → SimpCohomology (emSimpSet n) q) :=
  (epq1EquivColCohom n p q).trans
    (LinearEquiv.ofBijective (colCohomToFibers n p q) (colCohomToFibers_bijective n p q hn))

/-- Horizontal simplicial map `dressColSimpSet n p₂ → dressColSimpSet n p₁` induced by `f : [p₁] ⟶ [p₂]`. -/
def dressColMapH {n p₁ p₂ : ℕ} (f : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂) :
    SimpMap (dressColSimpSet n p₂) (dressColSimpSet n p₁) where
  toFun _ x := dressMapH f x
  naturality g x := (dressMapH_dressMapV_comm f g x).symm

/-- `d_1` on `E_1^{p,q}` corresponds under `e1Equiv` to the base simplicial coboundary `δ_B`. -/
theorem e1Equiv_dEpqRaw (n p q : ℕ) (hn : 1 ≤ n) (v : (dressDGA n).Epq 1 p q)
    (τ : (emSimpSet (n + 1)).obj (p + 1)) :
    e1Equiv n (p + 1) q hn ((dressDGA n).dEpqRaw 1 p q (by omega) v) τ =
      ∑ i : Fin (p + 2),
        e1Equiv n p q hn v ((emSimpSet (n + 1)).map (SimplexCategory.δ i) τ) := by
  obtain ⟨y, rfl⟩ := (epq1EquivColCohom n p q).symm.surjective v
  have hy : ∃ φ : LinearMap.ker (simpCoboundary (dressColSimpSet n p) q),
      simpToCohomologyClass (dressColSimpSet n p) q φ = y := by
    cases q with
    | zero => exact ⟨y, rfl⟩
    | succ q' => exact Submodule.Quotient.mk_surjective _ y
  rcases hy with ⟨φ, rfl⟩
  have hcol : epq1ToColCohom n (p + 1) q
      ((dressDGA n).dEpqRaw 1 p q (by omega)
        (colCohomToEpq1 n p q (simpToCohomologyClass (dressColSimpSet n p) q φ))) =
      ∑ i : Fin (p + 2),
        simpCohomologyMap (dressColMapH (SimplexCategory.δ i)) q
          (simpToCohomologyClass (dressColSimpSet n p) q φ) := by
    rw [colCohomToEpq1_toCohomologyClass]
    have hd : (dressDGA n).d (dressOf n p q φ.1) =
        dressOf n (p + 1) q (fun x => ∑ i : Fin (p + 2), φ.1 (dressMapH (SimplexCategory.δ i) x)) := by
      change dressDh n (dressOf n p q φ.1) + dressDv n (dressOf n p q φ.1) = _
      rw [dressDv_of, φ.2, map_zero, add_zero, dressDh_of]
      rfl
    have hdz : (dressDGA n).d (dressOf n p q φ.1) ∈ (dressDGA n).Z 1 (p + 1) q :=
      (dressDGA n).d_mem_Z (r := 1) (p := p) (q := q) (by omega) (dressOf_mem_Z1 φ)
    have hsum_cohom : simpToCohomologyClass (dressColSimpSet n (p + 1)) q
        ⟨dressCoord ((dressDGA n).d (dressOf n p q φ.1)) (p + 1) q,
          dressZ1_vertical_cocycle ⟨(dressDGA n).d (dressOf n p q φ.1), hdz⟩⟩ =
        ∑ i : Fin (p + 2),
          simpToCohomologyClass (dressColSimpSet n (p + 1)) q
            ⟨simpCochainPullback (dressColMapH (SimplexCategory.δ i)) q φ.1, by
              change simpCoboundary _ q _ = 0
              rw [simpCoboundary_pullback]
              exact congrArg (simpCochainPullback _ (q + 1)) φ.2⟩ := by
      rw [← map_sum]
      congr 1; apply Subtype.ext; ext x
      dsimp only
      rw [hd, dressCoord_dressOf_same, Submodule.coe_sum, Finset.sum_apply]; rfl
    exact hsum_cohom.trans (Finset.sum_congr rfl fun i _ => by cases q <;> rfl)
  change colCohomToFibers n (p + 1) q
      (epq1ToColCohom n (p + 1) q
        ((dressDGA n).dEpqRaw 1 p q (by omega)
          (colCohomToEpq1 n p q (simpToCohomologyClass (dressColSimpSet n p) q φ)))) τ = _
  rw [hcol, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : e1Equiv n p q hn
      ((epq1EquivColCohom n p q).symm (simpToCohomologyClass (dressColSimpSet n p) q φ))
      ((emSimpSet (n + 1)).map (SimplexCategory.δ i) τ) =
      colCohomToFibers n p q (simpToCohomologyClass (dressColSimpSet n p) q φ)
        ((emSimpSet (n + 1)).map (SimplexCategory.δ i) τ) := by
    simp [e1Equiv]
  rw [h1]
  set σ := (emSimpSet (n + 1)).map (SimplexCategory.δ i) τ
  set y₀ := simpToCohomologyClass (dressColSimpSet n p) q φ
  dsimp only [colCohomToFibers, LinearMap.coe_mk, AddHom.coe_mk]
  have hcomm : simpMapComp (dressColMapH (SimplexCategory.δ i)) (dressColFiberToCol n (p + 1) τ) =
      simpMapComp (dressColFiberToCol n p σ) (dressColFiberMapH (SimplexCategory.δ i) τ) := rfl
  have hinner : simpCohomologyMap (dressColFiberToCol n (p + 1) τ) q
      (simpCohomologyMap (dressColMapH (SimplexCategory.δ i)) q y₀) =
      simpCohomologyMap (dressColFiberMapH (SimplexCategory.δ i) τ) q
        (simpCohomologyMap (dressColFiberToCol n p σ) q y₀) := by
    rw [← LinearMap.comp_apply, ← simpCohomologyMap_comp, hcomm, simpCohomologyMap_comp,
      LinearMap.comp_apply]
  rw [hinner]
  set z := simpCohomologyMap (dressColFiberToCol n p σ) q y₀
  have hz : z = simpCohomologyMap (dressColFiberEval0 n p σ) q
      (simpCohomologyMap (dressColFiberIncl n p σ) q z) :=
    (LinearMap.congr_fun (dressColFiberIncl_eval0_cohom (q := q) hn σ) z).symm
  conv_lhs => rw [hz]
  have hmapH := LinearMap.congr_fun (dressColFiberMapH_eval0_cohom hn (SimplexCategory.δ i) τ q)
    (simpCohomologyMap (dressColFiberIncl n p σ) q z)
  rw [LinearMap.comp_apply] at hmapH
  rw [hmapH]
  have hinv := LinearMap.congr_fun (dressColFiberEval0_incl_cohom (q := q) hn τ)
    (simpCohomologyMap (dressColFiberIncl n p σ) q z)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hinv

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Dress
