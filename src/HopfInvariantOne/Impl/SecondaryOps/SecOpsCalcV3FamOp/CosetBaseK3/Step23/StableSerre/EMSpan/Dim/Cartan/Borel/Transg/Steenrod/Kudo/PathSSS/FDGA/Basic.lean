import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageRing

/-!
# Filtered Mod-2 DGA to `ContractibleSerreSS` and Filtrational Transgression

Constructs a `ContractibleSerreSS B F` from any `BoundedFilteredMod2DGA` `A` equipped with an
`E2TensorWitness A B F`, and proves the filtrational characterization of `IsTransgressive`:
a fiber cohomology class `x ∈ H^q(F; ℤ₂)` is transgressive in the constructed spectral sequence
if and only if `w.edgeFiber q x ∈ E_2^{0,q}` admits a representative `φ ∈ A^q` with
`d φ ∈ F^{max 2 (q + 1)} A^{q + 1}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.Basic

open scoped Classical TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.PageRing

noncomputable section

/-- Effective page index clamped below at `2`, with definitional equalities
`effR 0 = 2`, `effR 1 = 2`, and `effR (r + 2) = r + 2`. -/
def effR : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | r + 2 => r + 2

lemma two_le_effR : ∀ r : ℕ, 2 ≤ effR r
  | 0 => le_rfl
  | 1 => le_rfl
  | _ + 2 => by simp [effR]

/-- Differential on page `r` of the clamped spectral sequence. -/
def ssDiff (A : BoundedFilteredMod2DGA) : ∀ r : ℕ, PageAlg A (effR r) →ₗ[ZMod 2] PageAlg A (effR r)
  | 0 => 0
  | 1 => 0
  | r + 2 => pageDiff A (r + 2) (by omega)

/-- Homology projection `ker(ssDiff r) → E_{r+1}` of the clamped spectral sequence. -/
def ssNext (A : BoundedFilteredMod2DGA) :
    ∀ r : ℕ, { x : PageAlg A (effR r) // ssDiff A r x = 0 } → PageAlg A (effR (r + 1))
  | 0, x => x.1
  | 1, x => x.1
  | r + 2, x => pageNext A (r + 2) (by omega) x

private lemma mkFDGASerreSS_d_leibniz (A : BoundedFilteredMod2DGA) (B F : Type)
    [TopologicalSpace B] [TopologicalSpace F] (w : E2TensorWitness A B F) :
    ∀ r (x y : PageAlg A (effR r)),
      letI := pageCommRing A w.e2_comm (effR r) (two_le_effR r)
      ssDiff A r (x * y) = ssDiff A r x * y + x * ssDiff A r y
  | 0, _, _ => by
    letI := pageCommRing A w.e2_comm 2 le_rfl
    change (0 : PageAlg A 2) = pageMul A 2 (by omega) 0 _ + pageMul A 2 (by omega) _ 0
    simp
  | 1, _, _ => by
    letI := pageCommRing A w.e2_comm 2 le_rfl
    change (0 : PageAlg A 2) = pageMul A 2 (by omega) 0 _ + pageMul A 2 (by omega) _ 0
    simp
  | r + 2, x, y => pageDiff_leibniz A (r + 2) (by omega) x y

private lemma mkFDGASerreSS_next_mul (A : BoundedFilteredMod2DGA) (B F : Type)
    [TopologicalSpace B] [TopologicalSpace F] (w : E2TensorWitness A B F) :
    ∀ r (x y : { x : PageAlg A (effR r) // ssDiff A r x = 0 }),
      letI := pageCommRing A w.e2_comm (effR r) (two_le_effR r)
      letI := pageCommRing A w.e2_comm (effR (r + 1)) (two_le_effR (r + 1))
      ∃ hm : ssDiff A r (x.1 * y.1) = 0,
        ssNext A r ⟨x.1 * y.1, hm⟩ = ssNext A r x * ssNext A r y
  | 0, x, y => ⟨rfl, by
      letI := pageCommRing A w.e2_comm 2 le_rfl
      change pageMul A 2 (by omega) x.1 y.1 = pageMul A 2 (by omega) x.1 y.1
      rfl⟩
  | 1, x, y => ⟨rfl, by
      letI := pageCommRing A w.e2_comm 2 le_rfl
      change pageMul A 2 (by omega) x.1 y.1 = pageMul A 2 (by omega) x.1 y.1
      rfl⟩
  | r + 2, x, y => by
    letI := pageCommRing A w.e2_comm (r + 2) (by omega)
    letI := pageCommRing A w.e2_comm (r + 2 + 1) (by omega)
    obtain ⟨hm, h2⟩ := pageNext_mul A (r + 2) (by omega) x y
    refine ⟨hm, ?_⟩
    change pageNext A (r + 2) (by omega) ⟨pageMul A (r + 2) (by omega) x.1 y.1, hm⟩ =
      pageMul A (r + 2 + 1) (by omega) (pageNext A (r + 2) (by omega) x)
        (pageNext A (r + 2) (by omega) y)
    exact h2

private lemma mkFDGASerreSS_next_surj (A : BoundedFilteredMod2DGA) :
    ∀ r p q (y : PageAlg A (effR (r + 1))), y ∈ pagePiece A (effR (r + 1)) p q →
      ∃ x : { x : PageAlg A (effR r) // ssDiff A r x = 0 },
        x.1 ∈ pagePiece A (effR r) p q ∧ ssNext A r x = y
  | 0, _, _, y, hy => ⟨⟨y, rfl⟩, hy, rfl⟩
  | 1, _, _, y, hy => ⟨⟨y, rfl⟩, hy, rfl⟩
  | r + 2, p, q, y, hy => pageNext_surj A (r + 2) (by omega) p q y hy

private lemma mkFDGASerreSS_next_ker (A : BoundedFilteredMod2DGA) :
    ∀ r (x : { x : PageAlg A (effR r) // ssDiff A r x = 0 }),
      ssNext A r x = 0 ↔ ∃ z : PageAlg A (effR r), ssDiff A r z = x.1
  | 0, x => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, hz⟩ => hz.symm⟩
  | 1, x => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, hz⟩ => hz.symm⟩
  | r + 2, x => pageNext_ker A (r + 2) (by omega) x

private def e2TensorMap (A : BoundedFilteredMod2DGA) (B F : Type)
    [TopologicalSpace B] [TopologicalSpace F] (w : E2TensorWitness A B F) (p q : ℕ) :
    SingCohomology B p ⊗[ZMod 2] SingCohomology F q →ₗ[ZMod 2] filtPage A 2 p q :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun (b : SingCohomology B p) (f : SingCohomology F q) =>
        filtPageCast A (Nat.add_zero p) (Nat.zero_add q)
          (e2Mul A p 0 0 q (w.edgeBase p b) (w.edgeFiber q f)))
      (fun b₁ b₂ f => by simp [map_add])
      (fun c b f => by simp [map_smul])
      (fun b f₁ f₂ => by simp [map_add])
      (fun c b f => by simp [map_smul]))

private lemma pageOf_piece_bijective (A : BoundedFilteredMod2DGA) (p q : ℕ) :
    Function.Bijective
      (fun u : filtPage A 2 p q =>
        (⟨pageOf A 2 p q u, pageOf_mem_pagePiece A 2 p q u⟩ : pagePiece A 2 p q)) := by
  refine ⟨fun u₁ u₂ h => pageOf_injective A 2 p q (congrArg Subtype.val h), ?_⟩
  rintro ⟨_, u, rfl⟩
  exact ⟨u, rfl⟩

set_option maxHeartbeats 400000 in
/-- The `ContractibleSerreSS B F` constructed from a `BoundedFilteredMod2DGA` and an
`E2TensorWitness A B F`. -/
def mkFDGASerreSS (A : BoundedFilteredMod2DGA) (B F : Type)
    [TopologicalSpace B] [TopologicalSpace F] (w : E2TensorWitness A B F) :
    ContractibleSerreSS B F where
  E r := PageAlg A (effR r)
  ring r := pageCommRing A w.e2_comm (effR r) (two_le_effR r)
  alg r := pageAlgebra A w.e2_comm (effR r) (two_le_effR r)
  piece r p q := pagePiece A (effR r) p q
  decomp r := pageDecomp A (effR r)
  one_mem r := pageOne_mem_pagePiece A (effR r)
  mul_mem r p₁ q₁ p₂ q₂ _ _ hx hy :=
    pageMul_mem_pagePiece A (effR r) (by have := two_le_effR r; omega) p₁ q₁ p₂ q₂ hx hy
  d r := ssDiff A r
  d_sq
    | 0, _ => rfl
    | 1, _ => rfl
    | r + 2, x => pageDiff_sq A (r + 2) (by omega) x
  d_leibniz r x y := mkFDGASerreSS_d_leibniz A B F w r x y
  d_mem := fun r p q {x} hx =>
    match r, x, hx with
    | 0, _, _ => by
      split_ifs
      · exact Submodule.zero_mem _
      · rfl
    | 1, _, _ => by
      split_ifs
      · exact Submodule.zero_mem _
      · rfl
    | r + 2, _, hx => pageDiff_mem A (r + 2) (by omega) p q hx
  next r := ssNext A r
  next_add
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | r + 2, x, y => pageNext_add A (r + 2) (by omega) x y
  next_one
    | 0 => ⟨rfl, rfl⟩
    | 1 => ⟨rfl, rfl⟩
    | r + 2 => by
      obtain ⟨h1, h2⟩ := pageNext_one A (r + 2) (by omega)
      exact ⟨h1, h2⟩
  next_mul r x y := mkFDGASerreSS_next_mul A B F w r x y
  next_mem
    | 0, _, _, _, hx => hx
    | 1, _, _, _, hx => hx
    | r + 2, p, q, x, hx => pageNext_mem A (r + 2) (by omega) p q x hx
  next_surj r p q y hy := mkFDGASerreSS_next_surj A r p q y hy
  next_ker r x := mkFDGASerreSS_next_ker A r x
  edgeBase p := (pageOf A 2 p 0).comp (w.edgeBase p)
  edgeBase_mem p b := pageOf_mem_pagePiece A 2 p 0 (w.edgeBase p b)
  edgeBase_one := by
    change pageOf A 2 0 0 (w.edgeBase 0 (cohomologyOne B)) = pageOne A 2
    rw [w.edgeBase_one, pageOne]
    rfl
  edgeBase_mul p₁ p₂ b₁ b₂ := by
    change pageOf A 2 (p₁ + p₂) 0 (w.edgeBase (p₁ + p₂) (cupProduct p₁ p₂ b₁ b₂)) =
      pageMul A 2 (by omega) (pageOf A 2 p₁ 0 (w.edgeBase p₁ b₁))
        (pageOf A 2 p₂ 0 (w.edgeBase p₂ b₂))
    rw [w.edgeBase_mul, pageMul_of_of, filtMul_two_eq_e2Mul]
  edgeFiber q := (pageOf A 2 0 q).comp (w.edgeFiber q)
  edgeFiber_mem q f := pageOf_mem_pagePiece A 2 0 q (w.edgeFiber q f)
  edgeFiber_one := by
    change pageOf A 2 0 0 (w.edgeFiber 0 (cohomologyOne F)) = pageOne A 2
    rw [w.edgeFiber_one, pageOne]
    rfl
  edgeFiber_mul q₁ q₂ f₁ f₂ := by
    change pageOf A 2 0 (q₁ + q₂) (w.edgeFiber (q₁ + q₂) (cupProduct q₁ q₂ f₁ f₂)) =
      pageMul A 2 (by omega) (pageOf A 2 0 q₁ (w.edgeFiber q₁ f₁))
        (pageOf A 2 0 q₂ (w.edgeFiber q₂ f₂))
    rw [w.edgeFiber_mul, pageMul_of_of, filtMul_two_eq_e2Mul]
  e2_tensor_bijective p q := by
    let e : filtPage A 2 p q → pagePiece A 2 p q :=
      fun u => ⟨pageOf A 2 p q u, pageOf_mem_pagePiece A 2 p q u⟩
    have hbij : Function.Bijective (fun t => e (e2TensorMap A B F w p q t)) :=
      (pageOf_piece_bijective A p q).comp (w.e2_tensor_bijective p q)
    convert hbij using 1
    funext t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [LinearMap.map_zero, LinearMap.map_zero]
      apply Subtype.ext
      change (0 : PageAlg A 2) = pageOf A 2 p q 0
      rw [LinearMap.map_zero]
    | tmul b f =>
      apply Subtype.ext
      simp only [e2TensorMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply, e]
      change pageMul A 2 (by omega) (pageOf A 2 p 0 (w.edgeBase p b))
          (pageOf A 2 0 q (w.edgeFiber q f)) =
        pageOf A 2 p q (filtPageCast A (Nat.add_zero p) (Nat.zero_add q)
          (e2Mul A p 0 0 q (w.edgeBase p b) (w.edgeFiber q f)))
      rw [pageOf_filtPageCast, pageMul_of_of, filtMul_two_eq_e2Mul]
    | add x y hx hy =>
      rw [LinearMap.map_add, LinearMap.map_add]
      apply Subtype.ext
      have hx' : (_ : PageAlg A 2) = pageOf A 2 p q (e2TensorMap A B F w p q x) :=
        congrArg Subtype.val hx
      have hy' : (_ : PageAlg A 2) = pageOf A 2 p q (e2TensorMap A B F w p q y) :=
        congrArg Subtype.val hy
      change _ + _ = pageOf A 2 p q (e2TensorMap A B F w p q x + e2TensorMap A B F w p q y)
      rw [hx', hy', LinearMap.map_add]
  abutment_vanish p q hpq x hx := by
    rcases hx with ⟨u, rfl⟩
    rw [filtPage_abutment_vanish A w.total_cohom_vanish p q hpq u, map_zero]

private lemma pageAlg_add_self (A : BoundedFilteredMod2DGA) (r : ℕ) (x : PageAlg A r) :
    x + x = 0 := by
  have h : ((2 : ZMod 2)) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

private lemma pageAlg_eq_of_add_eq_zero (A : BoundedFilteredMod2DGA) (r : ℕ)
    {x y : PageAlg A r} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [pageAlg_add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma pageDiff_of_mk_zero_of_filt (A : BoundedFilteredMod2DGA) (k q : ℕ)
    (φ : A.cochain (0 + q))
    (hfilt : A.d (0 + q) φ ∈ A.filt (max 2 (q + 1)) (0 + q + 1))
    (hk : k + 2 ≤ q) :
    pageDiff A (k + 2) (by omega)
      (pageOf A (k + 2) 0 q
        (mkFiltPage A (k + 2) 0 q
          ⟨φ, by rw [A.filt_zero]; trivial,
            filt_mono A (by omega : 0 + (k + 2) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩)) = 0 := by
  rw [pageDiff_of, dif_pos (by omega : k + 2 ≤ q + 1), filtDiff_mk]
  have hmem : filtZDiff A (k + 2) 0 q (by omega)
      ⟨φ, by rw [A.filt_zero]; trivial,
        filt_mono A (by omega : 0 + (k + 2) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩ ∈
      filtDenom A (k + 2) (0 + (k + 2)) (q + 1 - (k + 2)) := by
    apply Submodule.mem_sup_left
    exact cochainCastDGA_mem_filt A _
      (filt_mono A (by omega : 0 + (k + 2) + 1 ≤ max 2 (q + 1)) (0 + q + 1) hfilt)
  have hq0 : mkFiltPage A (k + 2) (0 + (k + 2)) (q + 1 - (k + 2))
      (filtZDiff A (k + 2) 0 q (by omega)
        ⟨φ, by rw [A.filt_zero]; trivial,
          filt_mono A (by omega : 0 + (k + 2) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [hq0, map_zero]

/-- Filtrational characterization of `IsTransgressive` in `mkFDGASerreSS A B F w`. -/
lemma isTransgressive_mkFDGASerreSS_iff (A : BoundedFilteredMod2DGA) (B F : Type)
    [TopologicalSpace B] [TopologicalSpace F] (w : E2TensorWitness A B F)
    (q : ℕ) (x : SingCohomology F q) :
    IsTransgressive (mkFDGASerreSS A B F w) q x ↔
      ∃ (φ : A.cochain (0 + q))
        (hfilt : A.d (0 + q) φ ∈ A.filt (max 2 (q + 1)) (0 + q + 1)),
        mkFiltPage A 2 0 q
          ⟨φ, by rw [A.filt_zero]; trivial,
            filt_mono A (Nat.le_max_left 2 (q + 1)) (0 + q + 1) hfilt⟩ = w.edgeFiber q x := by
  let ss := mkFDGASerreSS A B F w
  constructor
  · rintro ⟨z, hz2, hstep⟩
    let K : ℕ := max 2 (q + 1) - 2
    have hK_eq : K + 2 = max 2 (q + 1) := by omega
    have hpiece : ∀ k : ℕ, k ≤ K → z (k + 2) ∈ pagePiece A (k + 2) 0 q := by
      intro k
      induction k with
      | zero =>
        intro _
        change z 2 ∈ pagePiece A 2 0 q
        rw [hz2]
        exact pageOf_mem_pagePiece A 2 0 q (w.edgeFiber q x)
      | succ k ih =>
        intro hk1
        have hk_le_q : k + 2 ≤ q := by omega
        obtain ⟨hz, hnext⟩ := hstep (k + 2) (by omega) hk_le_q
        rw [hnext]
        exact pageNext_mem A (k + 2) (by omega) 0 q ⟨z (k + 2), hz⟩ (ih (by omega))
    obtain ⟨uK, huK⟩ := hpiece K le_rfl
    obtain ⟨φz, rfl⟩ := mkFiltPage_surjective A (K + 2) 0 q uK
    have hfilt : A.d (0 + q) φz.1 ∈ A.filt (max 2 (q + 1)) (0 + q + 1) :=
      filt_mono A (by omega : max 2 (q + 1) ≤ 0 + (K + 2)) (0 + q + 1) φz.2.2
    have hdown : ∀ d : ℕ, ∀ (_hd : d ≤ K), ∀ m : ℕ, ∀ (_hm : m = K - d),
        z (m + 2) =
          pageOf A (m + 2) 0 q
            (mkFiltPage A (m + 2) 0 q
              ⟨φz.1, by rw [A.filt_zero]; trivial,
                filt_mono A (by omega : 0 + (m + 2) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩) := by
      intro d
      induction d with
      | zero =>
        intro _ m hm
        have hmK : m = K := by omega
        subst hmK
        exact huK.symm
      | succ d ih =>
        intro hd1 m hm
        have hm_le_K : m ≤ K := by omega
        have hm_le_q : m + 2 ≤ q := by omega
        have hih : z (m + 2 + 1) =
            pageOf A (m + 2 + 1) 0 q
              (mkFiltPage A (m + 2 + 1) 0 q
                ⟨φz.1, by rw [A.filt_zero]; trivial,
                  filt_mono A (by omega : 0 + (m + 2 + 1) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩) :=
          ih (by omega) (m + 1) (by omega)
        obtain ⟨hz, hnext⟩ := hstep (m + 2) (by omega) hm_le_q
        let zm : PageAlg A (m + 2) := z (m + 2)
        have hzm_diff : pageDiff A (m + 2) (by omega) zm = 0 := hz
        have hzm_next : pageNext A (m + 2) (by omega) ⟨zm, hzm_diff⟩ = z (m + 2 + 1) :=
          hnext.symm
        let φz_next : filtZ A (m + 2 + 1) 0 q :=
          ⟨φz.1, by rw [A.filt_zero]; trivial,
            filt_mono A (by omega : 0 + (m + 2 + 1) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩
        let y : PageAlg A (m + 2) :=
          pageOf A (m + 2) 0 q
            (mkFiltPage A (m + 2) 0 q ⟨φz_next.1, filtZ_mono A (by omega) 0 q φz_next.2⟩)
        have hy_diff : pageDiff A (m + 2) (by omega) y = 0 :=
          pageDiff_of_mk_zero_of_filt A m q φz.1 hfilt hm_le_q
        have hy_next : pageNext A (m + 2) (by omega) ⟨y, hy_diff⟩ = z (m + 2 + 1) := by
          dsimp [y]
          rw [pageNext_of, filtNextPiece_mk A (m + 2) (by omega) 0 q φz_next]
          exact hih.symm
        have hsum_diff : pageDiff A (m + 2) (by omega) (zm + y) = 0 := by
          rw [map_add, hzm_diff, hy_diff, add_zero]
        have hsum_next : pageNext A (m + 2) (by omega) ⟨zm + y, hsum_diff⟩ = 0 := by
          rw [pageNext_add A (m + 2) (by omega) ⟨zm, hzm_diff⟩ ⟨y, hy_diff⟩,
            hzm_next, hy_next, pageAlg_add_self]
        obtain ⟨t, ht⟩ := (pageNext_ker A (m + 2) (by omega)
          ⟨zm + y, hsum_diff⟩).mp hsum_next
        have hsum_mem : zm + y ∈ pagePiece A (m + 2) 0 q :=
          Submodule.add_mem _ (hpiece m hm_le_K) (pageOf_mem_pagePiece A (m + 2) 0 q _)
        rcases hsum_mem with ⟨v, hv⟩
        have hv0 : v = 0 := by
          have hcoord := pageDiff_apply_of_lt A (m + 2) (by omega) t 0 q (by omega)
          rw [ht] at hcoord
          change (zm + y) (0, q) = 0 at hcoord
          rw [← hv, pageOf_apply_same] at hcoord
          exact hcoord
        have hsum0 : zm + y = 0 := by
          rw [← hv, hv0, map_zero]
        exact pageAlg_eq_of_add_eq_zero A (m + 2) hsum0
    have h0 := hdown K le_rfl 0 (by omega)
    refine ⟨φz.1, hfilt, ?_⟩
    apply pageOf_injective A 2 0 q
    change pageOf A 2 0 q _ = ss.edgeFiber q x
    rw [← hz2]
    exact h0.symm
  · rintro ⟨φ, hfilt, hmk⟩
    let z : ∀ r : ℕ, PageAlg A (effR r)
      | 0 => (0 : PageAlg A 2)
      | 1 => (0 : PageAlg A 2)
      | r + 2 =>
        if h : r + 2 ≤ max 2 (q + 1) then
          pageOf A (r + 2) 0 q
            (mkFiltPage A (r + 2) 0 q
              ⟨φ, by rw [A.filt_zero]; trivial,
                filt_mono A (by omega : 0 + (r + 2) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩)
        else (0 : PageAlg A (r + 2))
    refine ⟨z, ?_, ?_⟩
    · change (if h : 2 ≤ max 2 (q + 1) then _ else (0 : PageAlg A 2)) =
        pageOf A 2 0 q (w.edgeFiber q x)
      rw [dif_pos (Nat.le_max_left 2 (q + 1)), hmk]
    · intro r hr2 hrq
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      have hk1 : k + 2 ≤ max 2 (q + 1) := by omega
      have hk2 : k + 3 ≤ max 2 (q + 1) := by omega
      have hz : pageDiff A (k + 2) (by omega) (z (k + 2)) = 0 := by
        change pageDiff A (k + 2) (by omega)
          (if h : k + 2 ≤ max 2 (q + 1) then _ else (0 : PageAlg A (k + 2))) = 0
        rw [dif_pos hk1]
        exact pageDiff_of_mk_zero_of_filt A k q φ hfilt hrq
      refine ⟨hz, ?_⟩
      change (if h : k + 3 ≤ max 2 (q + 1) then _ else (0 : PageAlg A (k + 3))) =
        pageNext A (k + 2) (by omega) ⟨z (k + 2), hz⟩
      rw [dif_pos hk2]
      let φ_next : filtZ A (k + 2 + 1) 0 q :=
        ⟨φ, by rw [A.filt_zero]; trivial,
          filt_mono A (by omega : 0 + (k + 2 + 1) ≤ max 2 (q + 1)) (0 + q + 1) hfilt⟩
      have hzk : z (k + 2) = pageOf A (k + 2) 0 q
          (mkFiltPage A (k + 2) 0 q ⟨φ_next.1, filtZ_mono A (by omega) 0 q φ_next.2⟩) := by
        change (if h : k + 2 ≤ max 2 (q + 1) then _ else (0 : PageAlg A (k + 2))) = _
        rw [dif_pos hk1]
      have hstep : pageNext A (k + 2) (by omega) ⟨z (k + 2), hz⟩ =
          pageNext A (k + 2) (by omega) ⟨_, hzk ▸ hz⟩ := by
        congr 1; apply Subtype.ext; exact hzk
      rw [hstep, pageNext_of, filtNextPiece_mk A (k + 2) (by omega) 0 q φ_next]

/-- Main theorem for `M10M_STEP23_EM16_KUDO_PATH_SSS_FDGA`. -/
theorem fdgaSerreSS : FDGASerreSSStatement := by
  intro A B F _ _ w
  exact ⟨mkFDGASerreSS A B F w, isTransgressive_mkFDGASerreSS_iff A B F w⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.Basic
