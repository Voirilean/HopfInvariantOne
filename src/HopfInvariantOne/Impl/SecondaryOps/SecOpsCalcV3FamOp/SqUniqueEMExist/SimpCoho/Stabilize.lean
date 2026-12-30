import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.Cohomology.PairLES.Main

/-!
# Skeletal Stabilization and Lower-Skeleton Vanishing

From `SkelCompactSupportStatement` and the off-diagonal vanishing of
`H^m(Sk_k |S|, Sk_{k-1} |S|; ℤ₂)` (`m ≠ k`), proves:
1. `H^q(skel S k; ℤ₂) = 0` for `k ≤ q`.
2. Restriction `H^q(|S|; ℤ₂) → H^q(skel S (q + 2); ℤ₂)` is bijective.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Stabilize

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.PairLES

/-- Continuous inclusion `skel S j ↪ skel S k` for `j ≤ k`. -/
def skelIncl (S : SimpSet) {j k : ℕ} (h : j ≤ k) : C(skel S j, skel S k) where
  toFun p := ⟨p.1, skel_mono S h p.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- Canonical homeomorphism `skelSub S k ≃ₜ skel S k`. -/
def skelSubHomeo (S : SimpSet) (k : ℕ) : skelSub S k ≃ₜ skel S k where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, skel_mono S (Nat.le_succ k) p.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

lemma subtypeIncl_comp_skelSubHomeo_symm (S : SimpSet) (k : ℕ) :
    (subtypeIncl (skelSub S k)).comp ((skelSubHomeo S k).symm : C(skel S k, skelSub S k)) =
      skelIncl S (Nat.le_succ k) := rfl

lemma cohomologyMap_homeo_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) : Function.Bijective (cohomologyMap (e : C(X, Y)) q) := by
  refine ⟨fun x y hxy => ?_, fun y => ⟨cohomologyMap (e.symm : C(Y, X)) q y, ?_⟩⟩
  · have h1 := congrArg (cohomologyMap (e.symm : C(Y, X)) q) hxy
    have hcomp : ∀ z : SingCohomology Y q,
        cohomologyMap (e.symm : C(Y, X)) q (cohomologyMap (e : C(X, Y)) q z) = z := by
      intro z
      cases q with
      | zero =>
        apply Subtype.ext; ext σ
        exact congrArg z.1 (ContinuousMap.ext fun t => e.apply_symm_apply (σ t))
      | succ q =>
        refine Submodule.Quotient.induction_on _ z fun c => ?_
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ
        exact congrArg c.1 (ContinuousMap.ext fun t => e.apply_symm_apply (σ t))
    simpa only [hcomp] using h1
  · cases q with
    | zero =>
      apply Subtype.ext; ext σ
      exact congrArg y.1 (ContinuousMap.ext fun t => e.symm_apply_apply (σ t))
    | succ q =>
      refine Submodule.Quotient.induction_on _ y fun c => ?_
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ
      exact congrArg c.1 (ContinuousMap.ext fun t => e.symm_apply_apply (σ t))

/-- Lower skeletons have vanishing cohomology in degree `q ≥ k`. -/
theorem skel_subsingleton_of_le
    (hVanish : ∀ (S : SimpSet) (k m : ℕ), m ≠ k →
      Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) m))
    (S : SimpSet) : ∀ (k q : ℕ), k ≤ q → Subsingleton (SingCohomology (skel S k) q)
  | 0, q, _ => by
    have hemp : IsEmpty (SingSimplex (skel S 0) q) := ⟨fun σ => by
      let v : StdSimplex q := ⟨fun j : Fin (q + 1) => if j = 0 then 1 else 0, by
        change ∑ j : Fin (q + 1), (if j = 0 then (1 : NNReal) else 0) = 1; simp⟩
      rcases (σ v).2 with ⟨m, hm, _, _, _⟩
      exact Nat.not_lt_zero m hm⟩
    haveI hsubC : Subsingleton (SingCochain (skel S 0) q) := ⟨fun _ _ => funext fun σ => hemp.elim σ⟩
    cases q with
    | zero => exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    | succ q =>
      exact ⟨fun a b =>
        Submodule.Quotient.induction_on _ a fun x =>
          Submodule.Quotient.induction_on _ b fun y =>
            congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim x.1 y.1))⟩
  | k + 1, q, hk => by
    haveI hIH : Subsingleton (SingCohomology (skel S k) q) :=
      skel_subsingleton_of_le hVanish S k q (Nat.le_of_succ_le hk)
    have hbij := cohomologyMap_homeo_bijective (skelSubHomeo S k).symm q
    haveI hsub : Subsingleton (SingCohomology (skelSub S k) q) :=
      ⟨fun a b => hbij.1 (Subsingleton.elim _ _)⟩
    haveI hrel : Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) q) :=
      hVanish S k q (by omega)
    have hexact := (bundle.long_exact_sequence_pair.choose_spec (skel S (k + 1)) (skelSub S k)).2 q
    refine ⟨fun a b => ?_⟩
    have hker : ∀ x : SingCohomology (skel S (k + 1)) q, x = 0 := by
      intro x
      have hx : x ∈ LinearMap.ker (cohomologyMap (subtypeIncl (skelSub S k)) q) :=
        Subsingleton.elim _ _
      rw [← hexact.1] at hx
      rcases hx with ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
    rw [hker a, hker b]

/-- Lift a singular simplex in `|S|` whose range lies in `skel S k` to `SingSimplex (skel S k) d`. -/
def liftToSkel (S : SimpSet) {k d : ℕ} (σ : SingSimplex (GeomReal S) d)
    (hσ : Set.range σ ⊆ skel S k) : SingSimplex (skel S k) d where
  toFun t := ⟨σ t, hσ ⟨t, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk σ.continuous _

private lemma extend_cocycle_step
    (hVanish : ∀ (S : SimpSet) (k m : ℕ), m ≠ k →
      Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) m))
    (S : SimpSet) {q k : ℕ} (hk : q + 1 < k)
    (c : LinearMap.ker (coboundary (skel S k) q)) :
    ∃ c' : LinearMap.ker (coboundary (skel S (k + 1)) q),
      cochainPullback (skelIncl S (Nat.le_succ k)) q c'.1 = c.1 := by
  let e := skelSubHomeo S k
  let cSub : LinearMap.ker (coboundary (skelSub S k) q) :=
    ⟨cochainPullback (e : C(skelSub S k, skel S k)) q c.1, by
      change coboundary (skelSub S k) q (cochainPullback (e : C(skelSub S k, skel S k)) q c.1) = 0
      rw [coboundary_pullback, c.2, map_zero]⟩
  let d := connectingCocycle (skel S (k + 1)) (skelSub S k) q cSub
  have hrel : Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) (q + 1)) :=
    hVanish S k (q + 1) (by omega)
  have hd0 : (Submodule.Quotient.mk d : RelSingCohomology (skel S (k + 1)) (skelSub S k) (q + 1)) = 0 :=
    @Subsingleton.elim _ hrel _ _
  rw [Submodule.Quotient.mk_eq_zero] at hd0
  rcases hd0 with ⟨b, hb⟩
  let c' : SingCochain (skel S (k + 1)) q := extendCochain (skel S (k + 1)) (skelSub S k) q cSub.1 - b.1
  have hc' : coboundary (skel S (k + 1)) q c' = 0 := by
    change coboundary (skel S (k + 1)) q (extendCochain (skel S (k + 1)) (skelSub S k) q cSub.1 - b.1) = 0
    rw [map_sub]
    have hbd : coboundary (skel S (k + 1)) q b.1 =
        coboundary (skel S (k + 1)) q (extendCochain (skel S (k + 1)) (skelSub S k) q cSub.1) :=
      congrArg (fun z => z.1.1) hb
    rw [hbd, sub_self]
  refine ⟨⟨c', hc'⟩, ?_⟩
  ext σ
  change extendCochain (skel S (k + 1)) (skelSub S k) q cSub.1 ((skelIncl S (Nat.le_succ k)).comp σ) -
    b.1 ((skelIncl S (Nat.le_succ k)).comp σ) = c.1 σ
  have hσsub : Set.range ((skelIncl S (Nat.le_succ k)).comp σ) ⊆ skelSub S k := by
    rintro _ ⟨t, rfl⟩; exact (σ t).2
  rw [b.2 _ hσsub, sub_zero]
  have hpull : cochainPullback (subtypeIncl (skelSub S k)) q
      (extendCochain (skel S (k + 1)) (skelSub S k) q cSub.1) = cSub.1 :=
    pullback_extendCochain (skel S (k + 1)) (skelSub S k) q cSub.1
  have hval := congrFun hpull ((e.symm : C(skel S k, skelSub S k)).comp σ)
  simpa only [cochainPullback, LinearMap.coe_mk, AddHom.coe_mk, cSub, ContinuousMap.comp_assoc,
    subtypeIncl_comp_skelSubHomeo_symm] using hval

private lemma extend_coboundary_step
    (hVanish : ∀ (S : SimpSet) (k m : ℕ), m ≠ k →
      Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) m))
    (S : SimpSet) {m k : ℕ} (hk : m + 1 < k)
    (c : LinearMap.ker (coboundary (GeomReal S) (m + 1)))
    (b : SingCochain (skel S k) m)
    (hb : coboundary (skel S k) m b = cochainPullback (subtypeIncl (skel S k)) (m + 1) c.1) :
    ∃ b' : SingCochain (skel S (k + 1)) m,
      cochainPullback (skelIncl S (Nat.le_succ k)) m b' = b ∧
      coboundary (skel S (k + 1)) m b' = cochainPullback (subtypeIncl (skel S (k + 1))) (m + 1) c.1 := by
  let e := skelSubHomeo S k
  let bExt : SingCochain (skel S (k + 1)) m :=
    extendCochain (skel S (k + 1)) (skelSub S k) m (cochainPullback (e : C(skelSub S k, skel S k)) m b)
  let r : SingCochain (skel S (k + 1)) (m + 1) :=
    cochainPullback (subtypeIncl (skel S (k + 1))) (m + 1) c.1 - coboundary (skel S (k + 1)) m bExt
  have hr_rel : r ∈ RelSingCochain (skel S (k + 1)) (skelSub S k) (m + 1) := by
    rw [mem_relSingCochain_iff_pullback_eq_zero]
    simp only [r, map_sub, ← coboundary_pullback, pullback_extendCochain, bExt]
    rw [coboundary_pullback, hb]
    ext σ
    change c.1 _ - c.1 _ = 0
    exact sub_self _
  have hr_cocyc : relCoboundary (skel S (k + 1)) (skelSub S k) (m + 1) ⟨r, hr_rel⟩ = 0 := by
    apply Subtype.ext
    change coboundary (skel S (k + 1)) (m + 1) r = 0
    simp only [r, map_sub, coboundary_pullback]
    have hc : coboundary (GeomReal S) (m + 1) c.1 = 0 := c.2
    have hdd : coboundary (skel S (k + 1)) (m + 1) (coboundary (skel S (k + 1)) m bExt) = 0 := by
      change ((coboundary _ (m + 1)).comp (coboundary _ m)) bExt = 0
      rw [coboundary_comp_coboundary]; rfl
    rw [hc, map_zero, hdd, sub_self]
  have hrel : Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) (m + 1)) :=
    hVanish S k (m + 1) (by omega)
  let rKer : LinearMap.ker (relCoboundary (skel S (k + 1)) (skelSub S k) (m + 1)) := ⟨⟨r, hr_rel⟩, hr_cocyc⟩
  have hr0 : (Submodule.Quotient.mk rKer : RelSingCohomology (skel S (k + 1)) (skelSub S k) (m + 1)) = 0 :=
    @Subsingleton.elim _ hrel _ _
  rw [Submodule.Quotient.mk_eq_zero] at hr0
  rcases hr0 with ⟨d, hd⟩
  refine ⟨bExt + d.1, ?_, ?_⟩
  · ext σ
    change bExt ((skelIncl S (Nat.le_succ k)).comp σ) + d.1 ((skelIncl S (Nat.le_succ k)).comp σ) = b σ
    have hσsub : Set.range ((skelIncl S (Nat.le_succ k)).comp σ) ⊆ skelSub S k := by
      rintro _ ⟨t, rfl⟩; exact (σ t).2
    rw [d.2 _ hσsub, add_zero]
    have hpull := pullback_extendCochain (skel S (k + 1)) (skelSub S k) m
      (cochainPullback (e : C(skelSub S k, skel S k)) m b)
    have hval := congrFun hpull ((e.symm : C(skel S k, skelSub S k)).comp σ)
    simpa only [bExt, cochainPullback, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_assoc,
      subtypeIncl_comp_skelSubHomeo_symm] using hval
  · rw [map_add]
    have hdd : coboundary (skel S (k + 1)) m d.1 = r := congrArg (fun z => z.1.1) hd
    rw [hdd]; simp [r]

private lemma compatible_glue (S : SimpSet) (hCompact : SkelCompactSupportStatement)
    (b d : ℕ) (f : ∀ n : ℕ, SingCochain (skel S (b + n)) d)
    (hcompat : ∀ n : ℕ, cochainPullback (skelIncl S (Nat.le_succ (b + n))) d (f (n + 1)) = f n) :
    ∃ F : SingCochain (GeomReal S) d,
      ∀ n : ℕ, cochainPullback (subtypeIncl (skel S (b + n))) d F = f n := by
  have hcompat_le : ∀ {i j : ℕ} (hij : i ≤ j),
      cochainPullback (skelIncl S (Nat.add_le_add_left hij b)) d (f j) = f i := by
    intro i j hij
    induction hij with
    | refl => rfl
    | @step j hij ih =>
      rw [← ih, ← hcompat j]
      ext σ; rfl
  let F : SingCochain (GeomReal S) d := fun σ =>
    let k := Classical.choose (hCompact S d σ)
    f k (liftToSkel S σ ((Classical.choose_spec (hCompact S d σ)).trans (skel_mono S (Nat.le_add_left k b))))
  refine ⟨F, fun n => ?_⟩
  ext σ
  change F ((subtypeIncl (skel S (b + n))).comp σ) = f n σ
  dsimp only [F]
  set k := Classical.choose (hCompact S d ((subtypeIncl (skel S (b + n))).comp σ))
  have h1 := congrFun (hcompat_le (le_max_left k n))
    (liftToSkel S ((subtypeIncl (skel S (b + n))).comp σ)
      ((Classical.choose_spec (hCompact S d ((subtypeIncl (skel S (b + n))).comp σ))).trans
        (skel_mono S (Nat.le_add_left k b))))
  have h2 := congrFun (hcompat_le (le_max_right k n)) σ
  rw [← h1, ← h2]
  rfl

/-- Skeletal stabilization: restriction `H^q(|S|) → H^q(skel S (q + 2))` is bijective. -/
theorem skel_stabilize_bijective
    (hCompact : SkelCompactSupportStatement)
    (hVanish : ∀ (S : SimpSet) (k m : ℕ), m ≠ k →
      Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) m))
    (S : SimpSet) (q : ℕ) :
    Function.Bijective (cohomologyMap (subtypeIncl (skel S (q + 2))) q) := by
  constructor
  · cases q with
    | zero =>
      intro a b hab
      apply Subtype.ext
      have hsub0 : ∀ n : ℕ,
          cochainPullback (subtypeIncl (skel S (2 + n))) 0 (a.1 - b.1) = 0 := by
        intro n
        induction n with
        | zero =>
          ext σ
          have h := congrFun (congrArg Subtype.val hab) σ
          change a.1 ((subtypeIncl (skel S 2)).comp σ) = b.1 ((subtypeIncl (skel S 2)).comp σ) at h
          change a.1 ((subtypeIncl (skel S 2)).comp σ) - b.1 ((subtypeIncl (skel S 2)).comp σ) = 0
          rw [h, sub_self]
        | succ n ih =>
          let d : SingCochain (skel S (2 + n + 1)) 0 :=
            cochainPullback (subtypeIncl (skel S (2 + n + 1))) 0 (a.1 - b.1)
          have hd_rel : d ∈ RelSingCochain (skel S (2 + n + 1)) (skelSub S (2 + n)) 0 := by
            intro σ hσ
            have h1 := congrFun ih (liftToSkel S ((subtypeIncl (skel S (2 + n + 1))).comp σ) (by
              rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩))
            exact h1
          have hd_cocyc : relCoboundary (skel S (2 + n + 1)) (skelSub S (2 + n)) 0 ⟨d, hd_rel⟩ = 0 := by
            apply Subtype.ext
            change coboundary (skel S (2 + n + 1)) 0 d = 0
            simp only [d, coboundary_pullback, map_sub]
            have ha : coboundary (GeomReal S) 0 a.1 = 0 := a.2
            have hb : coboundary (GeomReal S) 0 b.1 = 0 := b.2
            rw [ha, hb, map_zero, sub_self]
          have hrel : Subsingleton (RelSingCohomology (skel S (2 + n + 1)) (skelSub S (2 + n)) 0) :=
            hVanish S (2 + n) 0 (by omega)
          have hd0 : (⟨⟨d, hd_rel⟩, hd_cocyc⟩ : RelSingCohomology (skel S (2 + n + 1)) (skelSub S (2 + n)) 0) = 0 :=
            @Subsingleton.elim _ hrel _ _
          exact congrArg (fun z => z.1.1) hd0
      ext σ
      rcases hCompact S 0 σ with ⟨k, hk⟩
      have h0 := congrFun (hsub0 k) (liftToSkel S σ (hk.trans (skel_mono S (Nat.le_add_left k 2))))
      exact sub_eq_zero.mp h0
    | succ m =>
      intro a b hab
      refine Submodule.Quotient.induction_on _ a (fun x =>
        Submodule.Quotient.induction_on _ b (fun y hxy => ?_)) hab
      rw [Submodule.Quotient.eq]
      have hxy' : cohomologyMap (subtypeIncl (skel S (m + 3))) (m + 1)
          (toCohomologyClass (m + 1) (x - y)) = 0 := by
        change cohomologyMap (subtypeIncl (skel S (m + 3))) (m + 1)
          (Submodule.Quotient.mk x - Submodule.Quotient.mk y) = 0
        rw [map_sub, hxy, sub_self]
      change Submodule.Quotient.mk _ = (0 : SingCohomology (skel S (m + 3)) (m + 1)) at hxy'
      rw [Submodule.Quotient.mk_eq_zero] at hxy'
      rcases hxy' with ⟨b0, hb0⟩
      have hb0' : coboundary (skel S (m + 3)) m b0 =
          cochainPullback (subtypeIncl (skel S (m + 3))) (m + 1) (x - y).1 :=
        congrArg Subtype.val hb0
      let step : ∀ n : ℕ, { b : SingCochain (skel S (m + 3 + n)) m //
          coboundary (skel S (m + 3 + n)) m b =
            cochainPullback (subtypeIncl (skel S (m + 3 + n))) (m + 1) (x - y).1 } :=
        Nat.rec ⟨b0, hb0'⟩ fun n prev =>
          let ex := extend_coboundary_step hVanish S (by omega) (x - y) prev.1 prev.2
          ⟨Classical.choose ex, (Classical.choose_spec ex).2⟩
      have hcompat : ∀ n : ℕ,
          cochainPullback (skelIncl S (Nat.le_succ (m + 3 + n))) m (step (n + 1)).1 = (step n).1 :=
        fun n => (Classical.choose_spec (extend_coboundary_step hVanish S (by omega)
          (x - y) (step n).1 (step n).2)).1
      rcases compatible_glue S hCompact (m + 3) m (fun n => (step n).1) hcompat with ⟨B, hB⟩
      refine ⟨B, Subtype.ext ?_⟩
      ext σ
      rcases hCompact S (m + 1) σ with ⟨k, hk⟩
      let σ' := liftToSkel S σ (hk.trans (skel_mono S (Nat.le_add_left k (m + 3))))
      have hcob := congrFun (coboundary_pullback (subtypeIncl (skel S (m + 3 + k))) m B) σ'
      rw [hB k, (step k).2] at hcob
      exact hcob.symm
  · intro y
    have hlift : ∀ c0 : LinearMap.ker (coboundary (skel S (q + 2)) q),
        ∃ C : LinearMap.ker (coboundary (GeomReal S) q),
          cochainPullback (subtypeIncl (skel S (q + 2))) q C.1 = c0.1 := by
      intro c0
      let step : ∀ n : ℕ, LinearMap.ker (coboundary (skel S (q + 2 + n)) q) :=
        Nat.rec c0 fun n prev =>
          Classical.choose (extend_cocycle_step hVanish S (by omega) prev)
      have hcompat : ∀ n : ℕ,
          cochainPullback (skelIncl S (Nat.le_succ (q + 2 + n))) q (step (n + 1)).1 = (step n).1 :=
        fun n => Classical.choose_spec (extend_cocycle_step hVanish S (by omega) (step n))
      rcases compatible_glue S hCompact (q + 2) q (fun n => (step n).1) hcompat with ⟨C, hC⟩
      have hC_cocyc : coboundary (GeomReal S) q C = 0 := by
        ext σ
        rcases hCompact S (q + 1) σ with ⟨k, hk⟩
        let σ' := liftToSkel S σ (hk.trans (skel_mono S (Nat.le_add_left k (q + 2))))
        have hcob := congrFun (coboundary_pullback (subtypeIncl (skel S (q + 2 + k))) q C) σ'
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

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Stabilize
