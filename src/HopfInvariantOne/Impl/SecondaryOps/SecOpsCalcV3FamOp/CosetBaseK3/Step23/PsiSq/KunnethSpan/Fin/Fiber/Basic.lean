import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.RelFiberExc

/-!
# Finite Mod-2 Cohomology of Homotopy Fibers over Simplicial Sets

Proves `HofibSimpFiniteCohom` (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN_FIBER`):
for any simplicial set `S` with finite `k`-simplices in every degree, any path-connected
space `K`, any continuous map `kMap : GeomReal S → K`, and any `b₀ : K`, if
`SingCohomology (LoopSpace K b₀) q` is finite for all `q ≤ N`, then
`SingCohomology (HomotopyFiber kMap b₀) q` is finite for all `q ≤ N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber

private def fiberSkel (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (k : ℕ) : Set (HomotopyFiber kMap b₀) :=
  homotopyFiberProj kMap b₀ ⁻¹' skel S k

private def fiberSkelSub (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (k : ℕ) : Set ↥(fiberSkel S kMap b₀ (k + 1)) :=
  { e | e.1 ∈ fiberSkel S kMap b₀ k }

private lemma fiberSkel_mono (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) {i j : ℕ} (hij : i ≤ j) :
    fiberSkel S kMap b₀ i ⊆ fiberSkel S kMap b₀ j :=
  Set.preimage_mono (skel_mono S hij)

private def fiberSkelIncl (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) {i j : ℕ} (hij : i ≤ j) :
    C(↥(fiberSkel S kMap b₀ i), ↥(fiberSkel S kMap b₀ j)) where
  toFun e := ⟨e.1, fiberSkel_mono S kMap b₀ hij e.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

private def fiberSkelHomeo (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (k : ℕ) :
    ↥(fiberSkel S kMap b₀ k) ≃ₜ HomotopyFiber (kMap.comp (subtypeIncl (skel S k))) b₀ where
  toFun e := ⟨(⟨e.1.1.1, e.2⟩, e.1.1.2), e.1.2⟩
  invFun e := ⟨⟨(e.1.1.1, e.1.2), e.2⟩, e.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prod_mk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
          (continuous_snd.comp continuous_subtype_val)) _) _

private def fiberSkelSubHomeo (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (k : ℕ) :
    ↥(fiberSkelSub S kMap b₀ k) ≃ₜ ↥(fiberSkel S kMap b₀ k) where
  toFun e := ⟨e.1.1, e.2⟩
  invFun e := ⟨⟨e.1, fiberSkel_mono S kMap b₀ (Nat.le_succ k) e.2⟩, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma fiberSkelRel_equiv_prod (S : SimpSet) {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] (kMap : C(GeomReal S, K)) (b₀ : K) (k m : ℕ) :
    Nonempty
      (RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) m ≃ₗ[ZMod 2]
       (NonDeg S k →
         RelSingCohomology (StdSimplex k × LoopSpace K b₀) (stdSimplexBdry k ×ˢ Set.univ) m)) := by
  have h1 := relCohomologyMap_bijective_of_homeomorph
    (fiberSkelHomeo S kMap b₀ (k + 1)).symm
    (A := homotopyFiberProj (kMap.comp (subtypeIncl (skel S (k + 1)))) b₀ ⁻¹' skelSub S k)
    (B := fiberSkelSub S kMap b₀ k)
    (fun _ => Iff.rfl) m
  rcases skelFiberRel_equiv S kMap b₀ k m with ⟨e2⟩
  have h3 : ∀ x : NonDeg S k,
      Nonempty
        (RelSingCohomology
          (HomotopyFiber ((kMap.comp (subtypeIncl (skel S (k + 1)))).comp (charMapInSkel S k x.1)) b₀)
          (homotopyFiberProj _ b₀ ⁻¹' stdSimplexBdry k) m ≃ₗ[ZMod 2]
         RelSingCohomology (StdSimplex k × LoopSpace K b₀) (stdSimplexBdry k ×ˢ Set.univ) m) :=
    fun x => cellTriv_relCohomology_equiv b₀ _ (stdSimplexBdry k) m
  let e1 := LinearEquiv.ofBijective _ h1
  let e3 := LinearEquiv.piCongrRight (fun x : NonDeg S k => Classical.choice (h3 x))
  exact ⟨e1.trans (e2.trans e3)⟩

private lemma fiberSkelRel_subsingleton (S : SimpSet) {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] (kMap : C(GeomReal S, K)) (b₀ : K) {k m : ℕ} (hmk : m < k) :
    Subsingleton (RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) m) := by
  rcases fiberSkelRel_equiv_prod S kMap b₀ k m with ⟨e⟩
  haveI : Subsingleton (RelSingCohomology (StdSimplex k × LoopSpace K b₀)
      (stdSimplexBdry k ×ˢ Set.univ) m) := (simplexProd_relCohom k m).1 hmk
  exact Function.Injective.subsingleton e.injective

private lemma fiberSkelRel_finite (S : SimpSet) (hFinS : ∀ k : ℕ, Finite (S.obj k))
    {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) {N : ℕ}
    (hFinF : ∀ q ≤ N, Finite (SingCohomology (LoopSpace K b₀) q))
    (k m : ℕ) (hm : m ≤ N) :
    Finite (RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) m) := by
  rcases fiberSkelRel_equiv_prod S kMap b₀ k m with ⟨e⟩
  haveI : Finite (S.obj k) := hFinS k
  haveI : Finite (NonDeg S k) := Subtype.finite
  haveI : Finite (RelSingCohomology (StdSimplex k × LoopSpace K b₀)
      (stdSimplexBdry k ×ˢ Set.univ) m) := by
    have hsp := simplexProd_relCohom (F := LoopSpace K b₀) k m
    by_cases hmk : m < k
    · haveI := hsp.1 hmk
      infer_instance
    · rcases hsp.2 (Nat.le_of_not_lt hmk) with ⟨eCell⟩
      haveI : Finite (SingCohomology (LoopSpace K b₀) (m - k)) :=
        hFinF (m - k) (Nat.sub_le_of_le_add (le_trans hm (Nat.le_add_right N k)))
      exact Finite.of_equiv _ eCell.toEquiv.symm
  exact Finite.of_equiv _ e.toEquiv.symm

/-! ### Skeletal stabilization for `HomotopyFiber kMap b₀` -/

private def liftToFiberSkel (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) {d k : ℕ}
    (σ : SingSimplex (HomotopyFiber kMap b₀) d)
    (hσ : Set.range σ ⊆ fiberSkel S kMap b₀ k) :
    SingSimplex ↥(fiberSkel S kMap b₀ k) d :=
  ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩

private lemma fiberCompactSupport (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (d : ℕ) (σ : SingSimplex (HomotopyFiber kMap b₀) d) :
    ∃ k : ℕ, Set.range σ ⊆ fiberSkel S kMap b₀ k := by
  rcases skelCompactSupport S d ((homotopyFiberProj kMap b₀).comp σ) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hk ⟨t, rfl⟩

private lemma extend_cocycle_step (S : SimpSet) {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] (kMap : C(GeomReal S, K)) (b₀ : K) {q k : ℕ} (hqk : q + 1 < k)
    (c : LinearMap.ker (coboundary ↥(fiberSkel S kMap b₀ k) q)) :
    ∃ c' : LinearMap.ker (coboundary ↥(fiberSkel S kMap b₀ (k + 1)) q),
      cochainPullback (fiberSkelIncl S kMap b₀ (Nat.le_succ k)) q c'.1 = c.1 := by
  let eSub := fiberSkelSubHomeo S kMap b₀ k
  let cSub : LinearMap.ker (coboundary ↥(fiberSkelSub S kMap b₀ k) q) :=
    ⟨cochainPullback (eSub : C(↥(fiberSkelSub S kMap b₀ k), ↥(fiberSkel S kMap b₀ k))) q c.1, by
      change coboundary _ q (cochainPullback _ q c.1) = 0
      rw [coboundary_pullback, c.2, map_zero]⟩
  have hvanish : Subsingleton (RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1))
      (fiberSkelSub S kMap b₀ k) (q + 1)) :=
    fiberSkelRel_subsingleton S kMap b₀ hqk
  have hconn : connectingMap ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) q
      (toCohomologyClass q cSub) = 0 :=
    @Subsingleton.elim _ hvanish _ _
  have hmem : toCohomologyClass q cSub ∈
      LinearMap.range (cohomologyMap (subtypeIncl (fiberSkelSub S kMap b₀ k)) q) := by
    rw [range_pullback_eq_ker_connectingMap]; exact hconn
  rcases hmem with ⟨u, hu⟩
  cases q with
  | zero =>
      refine ⟨u, ?_⟩
      ext σ
      have h1 := congrFun (congrArg Subtype.val hu)
        ((eSub.symm : C(↥(fiberSkel S kMap b₀ k), ↥(fiberSkelSub S kMap b₀ k))).comp σ)
      exact h1
  | succ m =>
      refine Submodule.Quotient.induction_on _ u (fun u0 hu0 => ?_) hu
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk cSub at hu0
      rw [Submodule.Quotient.eq] at hu0
      rcases hu0 with ⟨γ, hγ⟩
      have hγ' : coboundary ↥(fiberSkelSub S kMap b₀ k) m γ =
          cochainPullback (subtypeIncl (fiberSkelSub S kMap b₀ k)) (m + 1) u0.1 - cSub.1 :=
        congrArg Subtype.val hγ
      let β := extendCochain ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) m γ
      let c'val := u0.1 - coboundary ↥(fiberSkel S kMap b₀ (k + 1)) m β
      have hc'cocyc : coboundary ↥(fiberSkel S kMap b₀ (k + 1)) (m + 1) c'val = 0 := by
        simp only [c'val, map_sub, LinearMap.mem_ker.mp u0.2]
        have hsq : coboundary ↥(fiberSkel S kMap b₀ (k + 1)) (m + 1)
            (coboundary ↥(fiberSkel S kMap b₀ (k + 1)) m β) = 0 :=
          LinearMap.congr_fun (coboundary_comp_coboundary _ m) β
        rw [hsq, sub_self]
      refine ⟨⟨c'val, hc'cocyc⟩, ?_⟩
      have hpull : cochainPullback (subtypeIncl (fiberSkelSub S kMap b₀ k)) (m + 1) c'val = cSub.1 := by
        simp only [c'val, β, map_sub, ← coboundary_pullback, pullback_extendCochain, hγ']
        abel
      ext σ
      have h1 := congrFun hpull
        ((eSub.symm : C(↥(fiberSkel S kMap b₀ k), ↥(fiberSkelSub S kMap b₀ k))).comp σ)
      exact h1

private lemma extend_coboundary_step (S : SimpSet) {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] (kMap : C(GeomReal S, K)) (b₀ : K) {m k : ℕ} (hmk : m + 1 < k)
    (z : LinearMap.ker (coboundary (HomotopyFiber kMap b₀) (m + 1)))
    (b : SingCochain ↥(fiberSkel S kMap b₀ k) m)
    (hb : coboundary ↥(fiberSkel S kMap b₀ k) m b =
      cochainPullback (subtypeIncl (fiberSkel S kMap b₀ k)) (m + 1) z.1) :
    ∃ b' : SingCochain ↥(fiberSkel S kMap b₀ (k + 1)) m,
      cochainPullback (fiberSkelIncl S kMap b₀ (Nat.le_succ k)) m b' = b ∧
      coboundary ↥(fiberSkel S kMap b₀ (k + 1)) m b' =
        cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (k + 1))) (m + 1) z.1 := by
  let eSub := fiberSkelSubHomeo S kMap b₀ k
  let bSub : SingCochain ↥(fiberSkelSub S kMap b₀ k) m :=
    cochainPullback (eSub : C(↥(fiberSkelSub S kMap b₀ k), ↥(fiberSkel S kMap b₀ k))) m b
  let B0 : SingCochain ↥(fiberSkel S kMap b₀ (k + 1)) m :=
    extendCochain ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) m bSub
  let d : SingCochain ↥(fiberSkel S kMap b₀ (k + 1)) (m + 1) :=
    cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (k + 1))) (m + 1) z.1 -
      coboundary ↥(fiberSkel S kMap b₀ (k + 1)) m B0
  have hd_rel : d ∈ RelSingCochain ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) (m + 1) := by
    rw [mem_relSingCochain_iff_pullback_eq_zero]
    simp only [d, B0, map_sub, ← coboundary_pullback, pullback_extendCochain]
    ext σ
    have h1 := congrFun (coboundary_pullback (eSub : C(_, _)) m b) σ
    change cochainPullback (subtypeIncl (fiberSkelSub S kMap b₀ k)) (m + 1)
        (cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (k + 1))) (m + 1) z.1) σ -
      coboundary ↥(fiberSkelSub S kMap b₀ k) m bSub σ = 0
    dsimp only [bSub]; rw [h1, hb]
    exact sub_self _
  have hd_cocyc : relCoboundary ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) (m + 1)
      ⟨d, hd_rel⟩ = 0 := by
    apply Subtype.ext
    change coboundary _ (m + 1) d = 0
    simp only [d, map_sub, coboundary_pullback, LinearMap.mem_ker.mp z.2, map_zero]
    have hsq : coboundary _ (m + 1) (coboundary _ m B0) = 0 :=
      LinearMap.congr_fun (coboundary_comp_coboundary _ m) B0
    rw [hsq, sub_self]
  have hvanish : Subsingleton (RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1))
      (fiberSkelSub S kMap b₀ k) (m + 1)) :=
    fiberSkelRel_subsingleton S kMap b₀ hmk
  have hzero : (Submodule.Quotient.mk ⟨⟨d, hd_rel⟩, hd_cocyc⟩ :
      RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) (m + 1)) = 0 :=
    @Subsingleton.elim _ hvanish _ _
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨r, hr⟩
  have hr' : coboundary ↥(fiberSkel S kMap b₀ (k + 1)) m r.1 = d :=
    congrArg (fun w => w.1.1) hr
  refine ⟨B0 + r.1, ?_, ?_⟩
  · ext σ
    have hB0 := congrFun (pullback_extendCochain ↥(fiberSkel S kMap b₀ (k + 1))
        (fiberSkelSub S kMap b₀ k) m bSub)
      ((eSub.symm : C(↥(fiberSkel S kMap b₀ k), ↥(fiberSkelSub S kMap b₀ k))).comp σ)
    have hr0 : r.1 ((fiberSkelIncl S kMap b₀ (Nat.le_succ k)).comp σ) = 0 :=
      r.2 _ (by rintro _ ⟨t, rfl⟩; exact (σ t).2)
    change B0 ((fiberSkelIncl S kMap b₀ (Nat.le_succ k)).comp σ) +
      r.1 ((fiberSkelIncl S kMap b₀ (Nat.le_succ k)).comp σ) = b σ
    rw [hr0, add_zero]
    exact hB0
  · rw [map_add, hr']
    simp only [d]; abel

private lemma compatible_glue (S : SimpSet) {K : Type} [TopologicalSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) (b d : ℕ)
    (f : ∀ n : ℕ, SingCochain ↥(fiberSkel S kMap b₀ (b + n)) d)
    (hcompat : ∀ n : ℕ,
      cochainPullback (fiberSkelIncl S kMap b₀ (Nat.le_succ (b + n))) d (f (n + 1)) = f n) :
    ∃ F : SingCochain (HomotopyFiber kMap b₀) d,
      ∀ n : ℕ, cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (b + n))) d F = f n := by
  have hcompat_le : ∀ {i j : ℕ} (hij : i ≤ j),
      cochainPullback (fiberSkelIncl S kMap b₀ (Nat.add_le_add_left hij b)) d (f j) = f i := by
    intro i j hij
    induction hij with
    | refl => rfl
    | @step j hij ih =>
      rw [← ih, ← hcompat j]; ext σ; rfl
  let F : SingCochain (HomotopyFiber kMap b₀) d := fun σ =>
    let k := Classical.choose (fiberCompactSupport S kMap b₀ d σ)
    f k (liftToFiberSkel S kMap b₀ σ
      ((Classical.choose_spec (fiberCompactSupport S kMap b₀ d σ)).trans
        (fiberSkel_mono S kMap b₀ (Nat.le_add_left k b))))
  refine ⟨F, fun n => ?_⟩
  ext σ
  change F ((subtypeIncl (fiberSkel S kMap b₀ (b + n))).comp σ) = f n σ
  dsimp only [F]
  set k := Classical.choose (fiberCompactSupport S kMap b₀ d
    ((subtypeIncl (fiberSkel S kMap b₀ (b + n))).comp σ))
  have h1 := congrFun (hcompat_le (le_max_left k n))
    (liftToFiberSkel S kMap b₀ ((subtypeIncl (fiberSkel S kMap b₀ (b + n))).comp σ)
      ((Classical.choose_spec (fiberCompactSupport S kMap b₀ d
        ((subtypeIncl (fiberSkel S kMap b₀ (b + n))).comp σ))).trans
        (fiberSkel_mono S kMap b₀ (Nat.le_add_left k b))))
  have h2 := congrFun (hcompat_le (le_max_right k n)) σ
  rw [← h1, ← h2]; rfl

private lemma fiber_stabilize_bijective (S : SimpSet) {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] (kMap : C(GeomReal S, K)) (b₀ : K) (q : ℕ) :
    Function.Bijective (cohomologyMap (subtypeIncl (fiberSkel S kMap b₀ (q + 2))) q) := by
  constructor
  · cases q with
    | zero =>
      intro a b hab
      apply Subtype.ext
      have hsub0 : ∀ n : ℕ,
          cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (2 + n))) 0 (a.1 - b.1) = 0 := by
        intro n
        induction n with
        | zero =>
          ext σ
          have h := congrFun (congrArg Subtype.val hab) σ
          exact sub_eq_zero.mpr h
        | succ n ih =>
          let d : SingCochain ↥(fiberSkel S kMap b₀ (2 + n + 1)) 0 :=
            cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (2 + n + 1))) 0 (a.1 - b.1)
          have hd_rel : d ∈ RelSingCochain ↥(fiberSkel S kMap b₀ (2 + n + 1))
              (fiberSkelSub S kMap b₀ (2 + n)) 0 := by
            intro σ hσ
            exact congrFun ih (liftToFiberSkel S kMap b₀
              ((subtypeIncl (fiberSkel S kMap b₀ (2 + n + 1))).comp σ)
              (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩))
          have hd_cocyc : relCoboundary ↥(fiberSkel S kMap b₀ (2 + n + 1))
              (fiberSkelSub S kMap b₀ (2 + n)) 0 ⟨d, hd_rel⟩ = 0 := by
            apply Subtype.ext
            change coboundary _ 0 d = 0
            simp only [d, coboundary_pullback, map_sub,
              LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2, map_zero, sub_self]
          have hrel := fiberSkelRel_subsingleton S kMap b₀ (k := 2 + n) (m := 0) (by omega)
          have hd0 : (⟨⟨d, hd_rel⟩, hd_cocyc⟩ :
              RelSingCohomology ↥(fiberSkel S kMap b₀ (2 + n + 1))
                (fiberSkelSub S kMap b₀ (2 + n)) 0) = 0 :=
            @Subsingleton.elim _ hrel _ _
          exact congrArg (fun z => z.1.1) hd0
      ext σ
      rcases fiberCompactSupport S kMap b₀ 0 σ with ⟨k, hk⟩
      have h0 := congrFun (hsub0 k) (liftToFiberSkel S kMap b₀ σ
        (hk.trans (fiberSkel_mono S kMap b₀ (Nat.le_add_left k 2))))
      exact sub_eq_zero.mp h0
    | succ m =>
      intro a b hab
      refine Submodule.Quotient.induction_on _ a (fun x =>
        Submodule.Quotient.induction_on _ b (fun y hxy => ?_)) hab
      rw [Submodule.Quotient.eq]
      have hxy' : cohomologyMap (subtypeIncl (fiberSkel S kMap b₀ (m + 3))) (m + 1)
          (toCohomologyClass (m + 1) (x - y)) = 0 := by
        change cohomologyMap _ (m + 1) (Submodule.Quotient.mk x - Submodule.Quotient.mk y) = 0
        rw [map_sub, hxy, sub_self]
      change Submodule.Quotient.mk _ = (0 : SingCohomology ↥(fiberSkel S kMap b₀ (m + 3)) (m + 1)) at hxy'
      rw [Submodule.Quotient.mk_eq_zero] at hxy'
      rcases hxy' with ⟨b0, hb0⟩
      have hb0' : coboundary ↥(fiberSkel S kMap b₀ (m + 3)) m b0 =
          cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (m + 3))) (m + 1) (x - y).1 :=
        congrArg Subtype.val hb0
      let step : ∀ n : ℕ, { b : SingCochain ↥(fiberSkel S kMap b₀ (m + 3 + n)) m //
          coboundary ↥(fiberSkel S kMap b₀ (m + 3 + n)) m b =
            cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (m + 3 + n))) (m + 1) (x - y).1 } :=
        Nat.rec ⟨b0, hb0'⟩ fun n prev =>
          let ex := extend_coboundary_step S kMap b₀ (by omega) (x - y) prev.1 prev.2
          ⟨Classical.choose ex, (Classical.choose_spec ex).2⟩
      have hcompat : ∀ n : ℕ,
          cochainPullback (fiberSkelIncl S kMap b₀ (Nat.le_succ (m + 3 + n))) m (step (n + 1)).1 =
            (step n).1 :=
        fun n => (Classical.choose_spec (extend_coboundary_step S kMap b₀ (by omega)
          (x - y) (step n).1 (step n).2)).1
      rcases compatible_glue S kMap b₀ (m + 3) m (fun n => (step n).1) hcompat with ⟨B, hB⟩
      refine ⟨B, Subtype.ext ?_⟩
      ext σ
      rcases fiberCompactSupport S kMap b₀ (m + 1) σ with ⟨k, hk⟩
      let σ' := liftToFiberSkel S kMap b₀ σ
        (hk.trans (fiberSkel_mono S kMap b₀ (Nat.le_add_left k (m + 3))))
      have hcob := congrFun (coboundary_pullback (subtypeIncl (fiberSkel S kMap b₀ (m + 3 + k))) m B) σ'
      rw [hB k, (step k).2] at hcob
      exact hcob.symm
  · intro y
    have hlift : ∀ c0 : LinearMap.ker (coboundary ↥(fiberSkel S kMap b₀ (q + 2)) q),
        ∃ C : LinearMap.ker (coboundary (HomotopyFiber kMap b₀) q),
          cochainPullback (subtypeIncl (fiberSkel S kMap b₀ (q + 2))) q C.1 = c0.1 := by
      intro c0
      let step : ∀ n : ℕ, LinearMap.ker (coboundary ↥(fiberSkel S kMap b₀ (q + 2 + n)) q) :=
        Nat.rec c0 fun n prev =>
          Classical.choose (extend_cocycle_step S kMap b₀ (by omega) prev)
      have hcompat : ∀ n : ℕ,
          cochainPullback (fiberSkelIncl S kMap b₀ (Nat.le_succ (q + 2 + n))) q (step (n + 1)).1 =
            (step n).1 :=
        fun n => Classical.choose_spec (extend_cocycle_step S kMap b₀ (by omega) (step n))
      rcases compatible_glue S kMap b₀ (q + 2) q (fun n => (step n).1) hcompat with ⟨C, hC⟩
      have hC_cocyc : coboundary (HomotopyFiber kMap b₀) q C = 0 := by
        ext σ
        rcases fiberCompactSupport S kMap b₀ (q + 1) σ with ⟨k, hk⟩
        let σ' := liftToFiberSkel S kMap b₀ σ
          (hk.trans (fiberSkel_mono S kMap b₀ (Nat.le_add_left k (q + 2))))
        have hcob := congrFun (coboundary_pullback (subtypeIncl (fiberSkel S kMap b₀ (q + 2 + k))) q C) σ'
        rw [hC k, (step k).2] at hcob
        exact hcob.symm
      exact ⟨⟨C, hC_cocyc⟩, hC 0⟩
    cases q with
    | zero =>
      rcases hlift y with ⟨C, hC⟩
      exact ⟨C, Subtype.ext hC⟩
    | succ m =>
      refine Submodule.Quotient.induction_on _ y fun c0 => ?_
      rcases hlift c0 with ⟨C, hC⟩
      exact ⟨Submodule.Quotient.mk C, congrArg Submodule.Quotient.mk (Subtype.ext hC)⟩

/-! ### Finite-exact-sequence induction on `k` and assembly -/

private lemma finite_of_exact {A B C : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup C] [Module (ZMod 2) C]
    (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C)
    (hex : LinearMap.range f = LinearMap.ker g)
    [Finite A] [Finite C] : Finite B := by
  haveI : Finite (Set.range g) := Subtype.finite
  haveI : Finite (LinearMap.ker g) := by
    rw [← hex]
    exact Finite.of_surjective f.rangeRestrict (fun y => let ⟨a, ha⟩ := y.2; ⟨a, Subtype.ext ha⟩)
  let s : Set.range g → B := fun y => Classical.choose y.2
  have hs : ∀ y : Set.range g, g (s y) = y.1 := fun y => Classical.choose_spec y.2
  let emb : B → Set.range g × LinearMap.ker g := fun b =>
    (⟨g b, ⟨b, rfl⟩⟩, ⟨b - s ⟨g b, ⟨b, rfl⟩⟩, by
      change g (b - s ⟨g b, ⟨b, rfl⟩⟩) = 0
      rw [map_sub, hs, sub_self]⟩)
  refine Finite.of_injective emb fun b₁ b₂ h => ?_
  have h1 : g b₁ = g b₂ := congrArg (fun p => p.1.1) h
  have h2 : b₁ - s ⟨g b₁, ⟨b₁, rfl⟩⟩ = b₂ - s ⟨g b₂, ⟨b₂, rfl⟩⟩ := congrArg (fun p => p.2.1) h
  have hs_eq : s ⟨g b₁, ⟨b₁, rfl⟩⟩ = s ⟨g b₂, ⟨b₂, rfl⟩⟩ := by
    congr 1; exact Subtype.ext h1
  rw [hs_eq] at h2
  exact sub_left_inj.mp h2

private lemma fiberSkel_cohom_finite (S : SimpSet) (hFinS : ∀ k : ℕ, Finite (S.obj k))
    {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    (kMap : C(GeomReal S, K)) (b₀ : K) {N : ℕ}
    (hFinF : ∀ q ≤ N, Finite (SingCohomology (LoopSpace K b₀) q)) :
    ∀ (k m : ℕ), m ≤ N → Finite (SingCohomology ↥(fiberSkel S kMap b₀ k) m) := by
  intro k
  induction k with
  | zero =>
      intro m _
      have hempty : IsEmpty ↥(fiberSkel S kMap b₀ 0) :=
        ⟨fun e => by rcases e.2 with ⟨d, hd, _⟩; exact Nat.not_lt_zero d hd⟩
      haveI : Subsingleton (SingCohomology ↥(fiberSkel S kMap b₀ 0) m) := by
        cases m with
        | zero =>
            refine ⟨fun a b => ?_⟩; apply Subtype.ext; ext σ
            exact (hempty.false (σ (mkSimplex (fun _ => 1) (by simp)))).elim
        | succ m =>
            refine ⟨fun a b => ?_⟩
            induction a using Submodule.Quotient.induction_on with
            | _ φ =>
              induction b using Submodule.Quotient.induction_on with
              | _ ψ =>
                congr 1; apply Subtype.ext; ext σ
                exact (hempty.false (σ (vtxZero m))).elim
      infer_instance
  | succ k ih =>
      intro m hm
      haveI : Finite (RelSingCohomology ↥(fiberSkel S kMap b₀ (k + 1))
          (fiberSkelSub S kMap b₀ k) m) :=
        fiberSkelRel_finite S hFinS kMap b₀ hFinF k m hm
      haveI : Finite (SingCohomology ↥(fiberSkel S kMap b₀ k) m) := ih m hm
      let eSub : C(↥(fiberSkelSub S kMap b₀ k), ↥(fiberSkel S kMap b₀ k)) :=
        fiberSkelSubHomeo S kMap b₀ k
      let eSubInv : C(↥(fiberSkel S kMap b₀ k), ↥(fiberSkelSub S kMap b₀ k)) :=
        (fiberSkelSubHomeo S kMap b₀ k).symm
      have hsub_bij : Function.Bijective (cohomologyMap eSub m) :=
        cohomologyMap_bijective_of_homotopyEquiv eSub eSubInv
          (by
            have : eSub.comp eSubInv = ContinuousMap.id _ := by ext _; rfl
            rw [this]; exact ContinuousMap.Homotopy.refl _)
          (by
            have : eSubInv.comp eSub = ContinuousMap.id _ := by ext _; rfl
            rw [this]; exact ContinuousMap.Homotopy.refl _) m
      haveI : Finite (SingCohomology ↥(fiberSkelSub S kMap b₀ k) m) :=
        Finite.of_equiv _ (LinearEquiv.ofBijective _ hsub_bij).toEquiv
      exact finite_of_exact
        (relToAbsMap ↥(fiberSkel S kMap b₀ (k + 1)) (fiberSkelSub S kMap b₀ k) m)
        (cohomologyMap (subtypeIncl (fiberSkelSub S kMap b₀ k)) m)
        (range_relToAbsMap_eq_ker_pullback _ _ m)

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN_FIBER`:
finiteness of `H^q(HomotopyFiber kMap b₀; ℤ₂)` for `q ≤ N` whenever `S` has finite
`k`-simplices in every degree and `H^q(LoopSpace K b₀; ℤ₂)` is finite for `q ≤ N`. -/
theorem hofibSimpFiniteCohom : HofibSimpFiniteCohom := by
  intro S hFinS K _ _ kMap b₀ N hFinF q hq
  haveI : Finite (SingCohomology ↥(fiberSkel S kMap b₀ (q + 2)) q) :=
    fiberSkel_cohom_finite S hFinS kMap b₀ hFinF (q + 2) q hq
  exact Finite.of_equiv _
    (LinearEquiv.ofBijective _ (fiber_stabilize_bijective S kMap b₀ q)).toEquiv.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic
