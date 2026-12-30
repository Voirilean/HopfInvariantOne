import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers

/-!
# `ℂP^∞` dichotomy and vanishing of pulled-back indeterminacy for `Step23PsiSquareVanish`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers

lemma finrank_one_dichotomy {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (hfin : Module.finrank (ZMod 2) V = 1) {v : V} (hv : v ≠ 0) (x : V) :
    x = 0 ∨ x = v := by
  obtain ⟨b⟩ := (finrank_eq_one_iff (ι := Unit)).mp hfin
  let v₀ := b ()
  have hgen : ∀ w : V, ∃ c : ZMod 2, c • v₀ = w := fun w =>
    ⟨b.repr w (), by simpa [v₀] using b.sum_repr w⟩
  obtain ⟨cv, hcv⟩ := hgen v
  obtain ⟨cx, hcx⟩ := hgen x
  have hv_eq : v = v₀ := by
    fin_cases cv
    · simp at hcv; exact (hv hcv.symm).elim
    · simpa using hcv.symm
  subst hv_eq
  fin_cases cx
  · left; simpa using hcx.symm
  · right; simpa using hcx.symm

lemma cp_even_dichotomy {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (x : SingCohomology CP.space (2 * k)) :
    x = 0 ∨ x = cupPowEven CP.y k :=
  finrank_one_dichotomy (hCP.even_finrank k) (hCP.pow_ne_zero k) x

lemma cp'_even_dichotomy {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ)
    (x : SingCohomology (GeomReal (singSimpSet CP.space)) (2 * k)) :
    x = 0 ∨ x = cohomologyMap (geomRealCounit CP.space) (2 * k) (cupPowEven CP.y k) := by
  obtain ⟨u, rfl⟩ := (counit_bijective CP.space (2 * k)).2 x
  rcases cp_even_dichotomy hCP k u with rfl | rfl
  · left; exact map_zero _
  · right; rfl

lemma cp'_odd_subsingleton {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) :
    Subsingleton (SingCohomology (GeomReal (singSimpSet CP.space)) (2 * k + 1)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := (counit_bijective CP.space (2 * k + 1)).2 a
  obtain ⟨v, rfl⟩ := (counit_bijective CP.space (2 * k + 1)).2 b
  haveI := hCP.odd_subsingleton k
  rw [Subsingleton.elim u v]

lemma sq_vanish_cp_y4 {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    S.sq k 8 (cupPowEven CP.y 4) = 0 := by
  interval_cases k
  · exact hCP.sq_odd 4 0
  · have h := hCP.sq_even 4 1
    have hch : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hch, zero_smul, map_zero] at h; exact h
  · exact hCP.sq_odd 4 1
  · have h := hCP.sq_even 4 2
    have hch : ((Nat.choose 4 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hch, zero_smul, map_zero] at h; exact h

lemma sq_vanish_cp_y8 {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    S.sq k 16 (cupPowEven CP.y 8) = 0 := by
  interval_cases k
  · exact hCP.sq_odd 8 0
  · have h := hCP.sq_even 8 1
    have hch : ((Nat.choose 8 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hch, zero_smul, map_zero] at h; exact h
  · exact hCP.sq_odd 8 1
  · have h := hCP.sq_even 8 2
    have hch : ((Nat.choose 8 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hch, zero_smul, map_zero] at h; exact h

lemma sq_vanish_cp'_8 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (x : SingCohomology (GeomReal (singSimpSet CP.space)) 8) :
    S.sq k 8 x = 0 := by
  rcases cp'_even_dichotomy hCP 4 x with rfl | rfl
  · exact map_zero _
  · rw [hS.natural, sq_vanish_cp_y4 hCP k hk1 hk4, map_zero]

lemma sq_vanish_cp'_16 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (x : SingCohomology (GeomReal (singSimpSet CP.space)) 16) :
    S.sq k 16 x = 0 := by
  rcases cp'_even_dichotomy hCP 8 x with rfl | rfl
  · exact map_zero _
  · rw [hS.natural, sq_vanish_cp_y8 hCP k hk1 hk4, map_zero]

lemma indet_cp'_16_eq_bot {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (d₂ : StdCycle S α 2) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) :
    indeterminacy S α d₂.z d₂.N d₂.hN (X := GeomReal (singSimpSet CP.space)) 16 = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r, hr, w, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_bot, coefActLow]
  have hN5 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have hr2 : r ≤ 2 := by
    by_contra h
    have h8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases r
  · have hdeg : d₂.N - 2 ^ 0 = 4 := by omega
    have hzero : α.act (d₂.N - 2 ^ 0) ⟨d₂.z 0, (d₂.hN 0).2⟩ (16 + 2 ^ 0 - 1) w = 0 :=
      act_deg_eq_zero_of_sq_eq_zero hα (by omega) w
        (fun k hk1 hk4 => sq_vanish_cp'_16 hS hCP k hk1 (by omega) w)
        (d₂.z 0) (d₂.hN 0).2
    rw [hzero, map_zero]
  · haveI : Subsingleton (SingCohomology (GeomReal (singSimpSet CP.space)) 17) :=
      cp'_odd_subsingleton hCP 8
    rw [Subsingleton.elim w 0, map_zero, map_zero]
  · haveI : Subsingleton (SingCohomology (GeomReal (singSimpSet CP.space)) 19) :=
      cp'_odd_subsingleton hCP 9
    rw [Subsingleton.elim w 0, map_zero, map_zero]

lemma sq_crossProd_vanish_cp' {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {p q : ℕ} (hpq : (p = 16 ∧ q = 0) ∨ (p = 0 ∧ q = 16) ∨ (p = 8 ∧ q = 8))
    (a : SingCohomology (GeomReal (singSimpSet CP.space)) p)
    (b : SingCohomology (GeomReal (singSimpSet CP.space)) q)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    S.sq k (p + q) (crossProd p q a b) = 0 := by
  simp only [crossProd, hS.sq_cartan]
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
  rw [dif_pos hik]
  have hzero_term :
      cupProduct (p + i) (q + (k - i))
        (S.sq i p (cohomologyMap ContinuousMap.fst p a))
        (S.sq (k - i) q (cohomologyMap ContinuousMap.snd q b)) = 0 := by
    rw [hS.natural, hS.natural]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hi0 : i = 0
      · rw [hi0, Nat.sub_zero, hS.sq_instability k b (by omega), map_zero, map_zero]
      · rw [sq_vanish_cp'_16 hS hCP i (by omega) (by omega) a, map_zero, map_zero,
          LinearMap.zero_apply]
    · by_cases hi0 : i = 0
      · rw [hi0, Nat.sub_zero, sq_vanish_cp'_16 hS hCP k hk1 hk4 b, map_zero, map_zero]
      · rw [hS.sq_instability i a (by omega), map_zero, map_zero, LinearMap.zero_apply]
    · by_cases hi0 : i = 0
      · rw [hi0, Nat.sub_zero, sq_vanish_cp'_8 hS hCP k hk1 hk4 b, map_zero, map_zero]
      · rw [sq_vanish_cp'_8 hS hCP i (by omega) (by omega) a, map_zero, map_zero,
          LinearMap.zero_apply]
  rw [hzero_term, map_zero]

lemma prodMap_indet_e8_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (d₂ : StdCycle S α 2) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    {E₈ : Type} [TopologicalSpace E₈]
    (hE8 : ∀ q : ℕ, 1 ≤ q → q ≤ 7 → Subsingleton (SingCohomology E₈ q))
    (hKun : ∀ n : ℕ, n ≤ 20 → crossProdSpan E₈ E₈ n = ⊤)
    (g : C(GeomReal (singSimpSet CP.space), E₈))
    {z : SingCohomology (E₈ × E₈) (16 + (d₂.N - 1))}
    (hz : z ∈ indeterminacy S α d₂.z d₂.N d₂.hN 16) :
    cohomologyMap (ContinuousMap.prodMap g g) (16 + (d₂.N - 1)) z = 0 := by
  refine Submodule.span_induction
    (p := fun z _ => cohomologyMap (ContinuousMap.prodMap g g) (16 + (d₂.N - 1)) z = 0)
    ?_ (map_zero _) (fun u v _ _ hu hv => by dsimp only at hu hv ⊢; rw [map_add, hu, hv, add_zero])
    (fun c u _ hu => by dsimp only at hu ⊢; rw [map_smul, hu, smul_zero]) hz
  rintro _ ⟨r, hr, x, rfl⟩
  simp only [coefActLow]
  rw [cohomologyMap_cast, ← hα.act_natural]
  have hN5 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  have hr2 : r ≤ 2 := by
    by_contra h
    have h8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hx_mem : x ∈ crossProdSpan E₈ E₈ (16 + 2 ^ r - 1) := by
    rw [hKun (16 + 2 ^ r - 1) (by interval_cases r <;> omega)]; trivial
  have hact_zero : α.act (d₂.N - 2 ^ r) ⟨d₂.z r, (d₂.hN r).2⟩ (16 + 2 ^ r - 1)
      (cohomologyMap (ContinuousMap.prodMap g g) (16 + 2 ^ r - 1) x) = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => α.act (d₂.N - 2 ^ r) ⟨d₂.z r, (d₂.hN r).2⟩ (16 + 2 ^ r - 1)
        (cohomologyMap (ContinuousMap.prodMap g g) (16 + 2 ^ r - 1) x) = 0)
      ?_ (by dsimp only; rw [map_zero, map_zero])
      (fun u v _ _ hu hv => by dsimp only at hu hv ⊢; rw [map_add, map_add, hu, hv, add_zero])
      (fun c u _ hu => by dsimp only at hu ⊢; rw [map_smul, map_smul, hu, smul_zero]) hx_mem
    rintro _ ⟨p, q, hpq, a, b, rfl⟩
    rw [cohomologyMap_cast, crossProd_natural]
    by_cases hpv : 1 ≤ p ∧ p ≤ 7
    · haveI := hE8 p hpv.1 hpv.2
      rw [Subsingleton.elim a 0, map_zero]
      simp only [crossProd, map_zero, LinearMap.zero_apply]
    · by_cases hqv : 1 ≤ q ∧ q ≤ 7
      · haveI := hE8 q hqv.1 hqv.2
        rw [Subsingleton.elim b 0, map_zero]
        simp only [crossProd, map_zero]
      · interval_cases r
        · have hcases : (p = 16 ∧ q = 0) ∨ (p = 0 ∧ q = 16) ∨ (p = 8 ∧ q = 8) := by omega
          refine act_deg_eq_zero_of_sq_eq_zero hα (by omega) _ (fun k hk1 hk4 => ?_) _ _
          have hsq_cast : ∀ {m n : ℕ} (h : m = n) (y : SingCohomology (GeomReal (singSimpSet CP.space) × GeomReal (singSimpSet CP.space)) m),
              S.sq k m y = 0 → S.sq k n (cohomologyCast h y) = 0 := by
            intro m n h y hy; subst h; exact hy
          exact hsq_cast hpq _ (sq_crossProd_vanish_cp' hS hCP hcases
            (cohomologyMap g p a) (cohomologyMap g q b) k hk1 (by omega))
        · have hodd : Odd p ∨ Odd q := by
            by_cases hp : p % 2 = 1
            · left; exact Nat.odd_iff.mpr hp
            · right; exact Nat.odd_iff.mpr (by omega)
          rcases hodd with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · haveI := cp'_odd_subsingleton hCP t
            rw [Subsingleton.elim (cohomologyMap g (2 * t + 1) a) 0]
            simp only [crossProd, map_zero, LinearMap.zero_apply]
          · haveI := cp'_odd_subsingleton hCP t
            rw [Subsingleton.elim (cohomologyMap g (2 * t + 1) b) 0]
            simp only [crossProd, map_zero]
        · have hodd : Odd p ∨ Odd q := by
            by_cases hp : p % 2 = 1
            · left; exact Nat.odd_iff.mpr hp
            · right; exact Nat.odd_iff.mpr (by omega)
          rcases hodd with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · haveI := cp'_odd_subsingleton hCP t
            rw [Subsingleton.elim (cohomologyMap g (2 * t + 1) a) 0]
            simp only [crossProd, map_zero, LinearMap.zero_apply]
          · haveI := cp'_odd_subsingleton hCP t
            rw [Subsingleton.elim (cohomologyMap g (2 * t + 1) b) 0]
            simp only [crossProd, map_zero]
  rw [hact_zero, map_zero]

lemma sq_vanish_e8_iota {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    let U := u₂.univ 8 (by omega)
    let p₈ := homotopyFiberProj U.kMap (U.kMap (emBasepoint 8))
    S.sq k 8 (cohomologyMap p₈ 8 (ι.ι 8)) = 0 := by
  intro U p₈
  have hpow : ∀ r : Fin (d₂.J + 1), S.sq (2 ^ r.1) 8 (cohomologyMap p₈ 8 (ι.ι 8)) = 0 := by
    intro r
    rw [hS.natural, ← U.hkMap r, ← cohomologyMap_comp]
    let H : ContinuousMap.Homotopy
        (ContinuousMap.const (HomotopyFiber U.kMap (U.kMap (emBasepoint 8)))
          (U.kMap (emBasepoint 8) r))
        (((emProdProj 8 d₂.J r).comp U.kMap).comp p₈) :=
      { toFun := fun ⟨t, e⟩ => e.1.2 t r
        continuous_toFun :=
          (continuous_apply r).comp
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
                continuous_fst))
        map_zero_left := fun e => congrFun e.2.1 r
        map_one_left := fun e => congrFun e.2.2 r }
    have hhi := homotopy_invariance H (8 + 2 ^ r.1)
    rw [← hhi]
    exact cohomologyMap_const_eq_zero _ (8 + 2 ^ r.1) (Nat.le_add_right_of_le (by omega : 1 ≤ 8)) (ι.ι (8 + 2 ^ r.1))
  have hJ2 : d₂.J = 2 := d₂.hJk
  have h1 : S.sq 1 8 (cohomologyMap p₈ 8 (ι.ι 8)) = 0 := hpow ⟨0, by omega⟩
  have h2 : S.sq 2 8 (cohomologyMap p₈ 8 (ι.ι 8)) = 0 := hpow ⟨1, by omega⟩
  have h4 : S.sq 4 8 (cohomologyMap p₈ 8 (ι.ι 8)) = 0 := hpow ⟨2, by omega⟩
  interval_cases k
  · exact h1
  · exact h2
  · have hadem := hS.sq_adem (a := 1) (b := 2) (by omega) (by omega) 8 (cohomologyMap p₈ 8 (ι.ι 8))
    rw [h2, map_zero] at hadem
    have hrhs : (∑ c ∈ Finset.range (1 / 2 + 1),
        if hc : c ≤ 1 / 2 then
          ((Nat.choose (2 - c - 1) (1 - 2 * c) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (8 + c) + (1 + 2 - c) = (8 + 2) + 1)
              (S.sq (1 + 2 - c) (8 + c) (S.sq c 8 (cohomologyMap p₈ 8 (ι.ι 8))))
        else 0) =
        cohomologyCast (by omega : (8 + 0) + 3 = (8 + 2) + 1)
          (S.sq 3 (8 + 0) (cohomologyMap p₈ 8 (ι.ι 8))) := by
      simp [hS.sq_zero, cohomologyCast_rfl]
    rw [hrhs] at hadem
    exact (cohomologyCast _).injective (by rw [← hadem, map_zero])
  · exact h4

lemma inDomain_z16 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂) :
    let U := u₂.univ 8 (by omega)
    let p₈ := homotopyFiberProj U.kMap (U.kMap (emBasepoint 8))
    let ι₈ := cohomologyMap p₈ 8 (ι.ι 8)
    InDomain S d₂.J 16 (crossProd 8 8 ι₈ ι₈) := by
  intro U p₈ ι₈ r hr
  have hJ2 : d₂.J = 2 := d₂.hJk
  have hpow4 : 2 ^ r ≤ 4 := by
    have : r ≤ 2 := by omega
    interval_cases r <;> norm_num
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  change S.sq (2 ^ r) (8 + 8) (crossProd 8 8 ι₈ ι₈) = 0
  simp only [crossProd, hS.sq_cartan]
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i ≤ 2 ^ r := by rw [Finset.mem_range] at hi; omega
  rw [dif_pos hik]
  have hterm : cupProduct (8 + i) (8 + (2 ^ r - i))
      (S.sq i 8 (cohomologyMap ContinuousMap.fst 8 ι₈))
      (S.sq (2 ^ r - i) 8 (cohomologyMap ContinuousMap.snd 8 ι₈)) = 0 := by
    let E₈ := HomotopyFiber U.kMap (U.kMap (emBasepoint 8))
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.sub_zero]
      have h2 : S.sq (2 ^ r) 8 (cohomologyMap (ContinuousMap.snd : C(E₈ × E₈, E₈)) 8 ι₈) = 0 := by
        rw [hS.natural, sq_vanish_e8_iota hS ι d₂ u₂ (2 ^ r) hpow1 hpow4, map_zero]
      rw [h2, map_zero]
    · have h1 : S.sq i 8 (cohomologyMap (ContinuousMap.fst : C(E₈ × E₈, E₈)) 8 ι₈) = 0 := by
        rw [hS.natural, sq_vanish_e8_iota hS ι d₂ u₂ i (by omega) (by omega), map_zero]
      rw [h1, map_zero, LinearMap.zero_apply]
  rw [hterm, map_zero]

lemma cp'_nonempty {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) :
    Nonempty (GeomReal (singSimpSet CP.space)) := by
  by_contra hne
  haveI : IsEmpty CP.space := ⟨fun x => hne ⟨Quot.mk _ ⟨⟨0, ContinuousMap.const _ x⟩, stdSimplexZeroPt⟩⟩⟩
  have hsub : Subsingleton (SingCohomology CP.space 0) :=
    ⟨fun a b => by
      apply Subtype.ext; ext σ
      exact IsEmpty.elim ‹IsEmpty CP.space› (σ stdSimplexZeroPt)⟩
  exact hCP.pow_ne_zero 0 (Subsingleton.elim _ _)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet
