import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Stabilize

/-!
# Assembly of `GeomRealCohomIsoStatement` from the Four Split Obligations

Defines the canonical evaluation map `skelRelToNorm S k : H^k(Sk_k |S|, Sk_{k-1} |S|; ℤ₂) → C^k_norm(S)`,
proves its bijectivity and compatibility with the cellular coboundary and `geomRealUnitCohom`,
and assembles `GeomRealCohomIsoStatement`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Assemble

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Stabilize

private lemma charMapInSkel_range_of_isDegenerate (S : SimpSet) {k : ℕ} {x : S.obj k}
    (hx : IsDegenerate S x) : Set.range (charMapInSkel S k x) ⊆ skelSub S k := by
  rintro _ ⟨t, rfl⟩
  rcases hx with ⟨m, α, y, hm, rfl⟩
  refine ⟨m, hm, y, SimplexCategory.toTop.map α t, ?_⟩
  exact Quot.sound (GeomRealRel.glue α y t)

private lemma charMapInSkel_comp_faceMap (S : SimpSet) (k : ℕ) (x : S.obj (k + 1))
    (i : Fin (k + 2)) :
    (charMapInSkel S (k + 1) x).comp (faceMap i) =
      (skelIncl S (Nat.le_succ (k + 1))).comp (charMapInSkel S k (S.map (SimplexCategory.δ i) x)) := by
  apply ContinuousMap.ext; intro t; apply Subtype.ext
  exact (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x t)).symm

/-- Canonical evaluation map `H^k(Sk_k |S|, Sk_{k-1} |S|; ℤ₂) → C^k_norm(S; ℤ₂)`. -/
noncomputable def skelRelToNorm (S : SimpSet) :
    ∀ k : ℕ, RelSingCohomology (skel S (k + 1)) (skelSub S k) k →ₗ[ZMod 2] NormSimpCochain S k
  | 0 =>
      { toFun := fun c => ⟨fun x => c.1.1 (charMapInSkel S 0 x), fun x hx =>
          c.1.2 (charMapInSkel S 0 x) (charMapInSkel_range_of_isDegenerate S hx)⟩
        map_add' := fun _ _ => by apply Subtype.ext; ext x; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext x; rfl }
  | k + 1 =>
      Submodule.liftQ
        (LinearMap.range (relCoboundaryToKer (skel S (k + 2)) (skelSub S (k + 1)) k))
        { toFun := fun c => ⟨fun x => c.1.1 (charMapInSkel S (k + 1) x), fun x hx =>
            c.1.2 (charMapInSkel S (k + 1) x) (charMapInSkel_range_of_isDegenerate S hx)⟩
          map_add' := fun _ _ => by apply Subtype.ext; ext x; rfl
          map_smul' := fun _ _ => by apply Subtype.ext; ext x; rfl }
        (by
          rintro _ ⟨b, rfl⟩
          apply Subtype.ext; ext x
          change ∑ i : Fin (k + 2), b.1 ((charMapInSkel S (k + 1) x).comp (faceMap i)) = 0
          apply Finset.sum_eq_zero; intro i _
          apply b.2
          rintro _ ⟨t, rfl⟩
          exact charMapInSkel_mapsTo_bdry S (k + 1) x (faceMap_mem_stdSimplexBdry i t))

private lemma skelRelToNorm_eval_nonDeg (S : SimpSet) (k : ℕ)
    (u : RelSingCohomology (skel S (k + 1)) (skelSub S k) k) (x : NonDeg S k) :
    (skelRelToNorm S k u).1 x.1 = stdSimplexEval k (skelRelPullback S k k u x) := by
  cases k with
  | zero =>
    exact congrArg u.1.1 (ContinuousMap.ext fun _ => rfl)
  | succ k =>
    refine Submodule.Quotient.induction_on _ u fun c => ?_
    exact congrArg c.1.1 (ContinuousMap.ext fun _ => rfl)

private lemma skelRelToNorm_bijective
    (hSkelExc : SkelRelProdIsoStatement) (hSimplex : StdSimplexRelCohomStatement)
    (S : SimpSet) (k : ℕ) : Function.Bijective (skelRelToNorm S k) := by
  let rest : NormSimpCochain S k →ₗ[ZMod 2] (NonDeg S k → ZMod 2) :=
    { toFun := fun c x => c.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrest : Function.Bijective rest := by
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · apply Subtype.ext; ext x
      by_cases hx : IsDegenerate S x
      · rw [a.2 x hx, b.2 x hx]
      · exact congrFun hab ⟨x, hx⟩
    · classical
      refine ⟨⟨fun x => if hx : IsDegenerate S x then 0 else f ⟨x, hx⟩, fun x hx => dif_pos hx⟩, ?_⟩
      ext ⟨x, hx⟩; exact dif_neg hx
  have hcomp : rest.comp (skelRelToNorm S k) =
      { toFun := fun u x => stdSimplexEval k (skelRelPullback S k k u x)
        map_add' := fun u v => by ext x; simp [map_add]
        map_smul' := fun r u => by ext x; simp [map_smul] } := by
    apply LinearMap.ext; intro u; ext x
    exact skelRelToNorm_eval_nonDeg S k u x
  have hcomp_bij : Function.Bijective (rest.comp (skelRelToNorm S k)) := by
    rw [hcomp]
    have h1 := hSkelExc S k k
    have h2 := hSimplex.2 k
    refine ⟨fun a b hab => h1.1 (funext fun x => h2.1 (congrFun hab x)), fun g => ?_⟩
    rcases h1.2 (fun x => Classical.choose (h2.2 (g x))) with ⟨u, hu⟩
    refine ⟨u, funext fun x => ?_⟩
    change stdSimplexEval k (skelRelPullback S k k u x) = g x
    rw [hu]; exact Classical.choose_spec (h2.2 (g x))
  exact ⟨fun a b hab => hcomp_bij.1 (by simp [LinearMap.comp_apply, hab]), fun y => by
    rcases hcomp_bij.2 (rest y) with ⟨u, hu⟩
    exact ⟨u, hrest.1 hu⟩⟩

private lemma skelRelToNorm_connectingMap (S : SimpSet) (k : ℕ)
    (u : RelSingCohomology (skel S (k + 1)) (skelSub S k) k) :
    skelRelToNorm S (k + 1)
      (connectingMap (skel S (k + 2)) (skelSub S (k + 1)) k
        (cohomologyMap (skelSubHomeo S (k + 1) : C(skelSub S (k + 1), skel S (k + 1))) k
          (relToAbsMap (skel S (k + 1)) (skelSub S k) k u))) =
      normSimpCoboundary S k (skelRelToNorm S k u) := by
  have hcore : ∀ (c : LinearMap.ker (relCoboundary (skel S (k + 1)) (skelSub S k) k)),
      let cAbs : LinearMap.ker (coboundary (skelSub S (k + 1)) k) :=
        ⟨cochainPullback (skelSubHomeo S (k + 1) : C(skelSub S (k + 1), skel S (k + 1))) k c.1.1, by
          change coboundary _ k (cochainPullback _ k c.1.1) = 0
          rw [coboundary_pullback]; have hc : coboundary _ k c.1.1 = 0 := congrArg Subtype.val c.2
          rw [hc, map_zero]⟩
      (skelRelToNorm S (k + 1) (Submodule.Quotient.mk
          (connectingCocycle (skel S (k + 2)) (skelSub S (k + 1)) k cAbs))).1 =
        simpCoboundary S k (fun y => c.1.1 (charMapInSkel S k y)) := by
    intro c cAbs
    ext x
    change ∑ i : Fin (k + 2),
      extendCochain (skel S (k + 2)) (skelSub S (k + 1)) k cAbs.1
        ((charMapInSkel S (k + 1) x).comp (faceMap i)) =
      ∑ i : Fin (k + 2), c.1.1 (charMapInSkel S k (S.map (SimplexCategory.δ i) x))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [charMapInSkel_comp_faceMap]
    have hpull := pullback_extendCochain (skel S (k + 2)) (skelSub S (k + 1)) k cAbs.1
    have hval := congrFun hpull
      (((skelSubHomeo S (k + 1)).symm : C(skel S (k + 1), skelSub S (k + 1))).comp
        (charMapInSkel S k (S.map (SimplexCategory.δ i) x)))
    simpa only [cAbs, cochainPullback, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_assoc,
      subtypeIncl_comp_skelSubHomeo_symm] using hval
  cases k with
  | zero =>
    apply Subtype.ext; exact hcore u
  | succ k =>
    refine Submodule.Quotient.induction_on _ u fun c => ?_
    apply Subtype.ext; exact hcore c

private lemma geomRealUnitCohom_eq_of_rel (S : SimpSet) (q : ℕ)
    (u : SingCohomology (GeomReal S) q)
    (v : RelSingCohomology (skel S (q + 1)) (skelSub S q) q)
    (huv : relToAbsMap (skel S (q + 1)) (skelSub S q) q v =
      cohomologyMap (subtypeIncl (skel S (q + 1))) q u) :
    ∃ hcocyc : normSimpCoboundary S q (skelRelToNorm S q v) = 0,
      normToSimpCohom S q
        (match q with
         | 0 => ⟨skelRelToNorm S 0 v, hcocyc⟩
         | m + 1 => Submodule.Quotient.mk ⟨skelRelToNorm S (m + 1) v, hcocyc⟩) =
        geomRealUnitCohom S q u := by
  have hcocyc : normSimpCoboundary S q (skelRelToNorm S q v) = 0 := by
    rw [← skelRelToNorm_connectingMap S q v, huv]
    have hcomp :
        cohomologyMap (skelSubHomeo S (q + 1) : C(skelSub S (q + 1), skel S (q + 1))) q
          (cohomologyMap (subtypeIncl (skel S (q + 1))) q u) =
        cohomologyMap (subtypeIncl (skelSub S (q + 1))) q
          (cohomologyMap (subtypeIncl (skel S (q + 2))) q u) := by
      cases q with
      | zero => apply Subtype.ext; ext σ; rfl
      | succ m =>
        refine Submodule.Quotient.induction_on _ u fun c => ?_
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
    rw [hcomp]
    have hconn0 : connectingMap (skel S (q + 2)) (skelSub S (q + 1)) q
        (cohomologyMap (subtypeIncl (skelSub S (q + 1))) q
          (cohomologyMap (subtypeIncl (skel S (q + 2))) q u)) = 0 := by
      have hker := range_pullback_eq_ker_connectingMap (skel S (q + 2)) (skelSub S (q + 1)) q
      have hmem : cohomologyMap (subtypeIncl (skelSub S (q + 1))) q
          (cohomologyMap (subtypeIncl (skel S (q + 2))) q u) ∈
            LinearMap.ker (connectingMap (skel S (q + 2)) (skelSub S (q + 1)) q) := by
        rw [← hker]; exact ⟨_, rfl⟩
      exact hmem
    rw [hconn0, map_zero]
  refine ⟨hcocyc, ?_⟩
  cases q with
  | zero =>
    apply Subtype.ext; ext x
    exact congrFun (congrArg Subtype.val huv) (charMapInSkel S 0 x)
  | succ m =>
    revert huv hcocyc
    refine Submodule.Quotient.induction_on _ u fun cu => ?_
    refine Submodule.Quotient.induction_on _ v fun cv h hcocyc => ?_
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at h
    rw [Submodule.Quotient.eq] at h
    rcases h with ⟨b, hb⟩
    refine ⟨fun y => b ((skelIncl S (Nat.le_succ (m + 1))).comp (charMapInSkel S m y)), ?_⟩
    apply Subtype.ext; ext x
    have hb_val := congrFun (congrArg Subtype.val hb) (charMapInSkel S (m + 1) x)
    change ∑ i : Fin (m + 2),
        b ((skelIncl S (Nat.le_succ (m + 1))).comp (charMapInSkel S m (S.map (SimplexCategory.δ i) x))) =
      cv.1.1 (charMapInSkel S (m + 1) x) - cu.1 ((geomRealUnit S).toFun (m + 1) x)
    have hface_eq : ∀ i : Fin (m + 2),
        (skelIncl S (Nat.le_succ (m + 1))).comp (charMapInSkel S m (S.map (SimplexCategory.δ i) x)) =
          (charMapInSkel S (m + 1) x).comp (faceMap i) :=
      fun i => (charMapInSkel_comp_faceMap S m x i).symm
    simp_rw [hface_eq]
    exact hb_val

/-- Main reduction assembling `GeomRealCohomIsoStatement` from the four split obligations. -/
theorem geomRealCohomIso_of_split
    (hNorm : NormSimpCohomIsoStatement)
    (hCompact : SkelCompactSupportStatement)
    (hSkelExc : SkelRelProdIsoStatement)
    (hSimplex : StdSimplexRelCohomStatement) :
    GeomRealCohomIsoStatement := by
  have hVanish : ∀ (S : SimpSet) (k m : ℕ), m ≠ k →
      Subsingleton (RelSingCohomology (skel S (k + 1)) (skelSub S k) m) := by
    intro S k m hmk
    haveI : Subsingleton (RelSingCohomology (StdSimplex k) (stdSimplexBdry k) m) :=
      hSimplex.1 k m hmk
    exact ⟨fun a b => (hSkelExc S k m).1 (funext fun x => Subsingleton.elim _ _)⟩
  intro S q
  have hstab := skel_stabilize_bijective hCompact hVanish S q
  have hnorm_bij := hNorm S q
  have hrel_bij := skelRelToNorm_bijective hSkelExc hSimplex S q
  have hrel_surj : ∀ (k : ℕ),
      Function.Surjective (relToAbsMap (skel S (k + 1)) (skelSub S k) k) := by
    intro k y
    haveI : Subsingleton (SingCohomology (skel S k) k) :=
      skel_subsingleton_of_le hVanish S k k (le_refl k)
    have hbij := cohomologyMap_homeo_bijective (skelSubHomeo S k).symm k
    haveI : Subsingleton (SingCohomology (skelSub S k) k) :=
      ⟨fun a b => hbij.1 (Subsingleton.elim _ _)⟩
    have hker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl (skelSub S k)) k) :=
      Subsingleton.elim _ _
    rw [← range_relToAbsMap_eq_ker_pullback (skel S (k + 1)) (skelSub S k) k] at hker
    exact hker
  have hincl_inj : Function.Injective (cohomologyMap (skelIncl S (Nat.le_succ (q + 1))) q) := by
    intro a b hab
    have hsub : cohomologyMap (subtypeIncl (skelSub S (q + 1))) q (a - b) = 0 := by
      have hbij := cohomologyMap_homeo_bijective (skelSubHomeo S (q + 1)).symm q
      apply hbij.1
      rw [map_zero]
      have hcomp : ∀ z : SingCohomology (skel S (q + 2)) q,
          cohomologyMap ((skelSubHomeo S (q + 1)).symm : C(skel S (q + 1), skelSub S (q + 1))) q
            (cohomologyMap (subtypeIncl (skelSub S (q + 1))) q z) =
          cohomologyMap (skelIncl S (Nat.le_succ (q + 1))) q z := by
        intro z
        cases q with
        | zero => apply Subtype.ext; ext σ; rfl
        | succ m =>
          refine Submodule.Quotient.induction_on _ z fun c => ?_
          apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
      rw [hcomp, map_sub, hab, sub_self]
    have hmem : a - b ∈ LinearMap.range (relToAbsMap (skel S (q + 2)) (skelSub S (q + 1)) q) := by
      rw [range_relToAbsMap_eq_ker_pullback]; exact hsub
    rcases hmem with ⟨w, hw⟩
    have hrel : Subsingleton (RelSingCohomology (skel S (q + 2)) (skelSub S (q + 1)) q) :=
      hVanish S (q + 1) q (by omega)
    rw [@Subsingleton.elim _ hrel w 0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  constructor
  · intro u₁ u₂ hu
    have hdiff : geomRealUnitCohom S q (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
    rcases hrel_surj q (cohomologyMap (subtypeIncl (skel S (q + 1))) q (u₁ - u₂)) with ⟨v, hv⟩
    rcases geomRealUnitCohom_eq_of_rel S q (u₁ - u₂) v hv with ⟨hcocyc, heq⟩
    rw [hdiff] at heq
    have hnorm0 := hnorm_bij.1 (heq.trans (map_zero _).symm)
    have hsk0 : cohomologyMap (subtypeIncl (skel S (q + 1))) q (u₁ - u₂) = 0 := by
      cases q with
      | zero =>
        have hv0 : skelRelToNorm S 0 v = 0 := congrArg Subtype.val hnorm0
        rw [← hv, hrel_bij.1 (hv0.trans (map_zero _).symm), map_zero]
      | succ m =>
        change Submodule.Quotient.mk _ = (0 : NormSimpCohomology S (m + 1)) at hnorm0
        rw [Submodule.Quotient.mk_eq_zero] at hnorm0
        rcases hnorm0 with ⟨w, hw⟩
        rcases (skelRelToNorm_bijective hSkelExc hSimplex S m).2 w with ⟨v', hv'⟩
        have hv_eq : v = connectingMap (skel S (m + 2)) (skelSub S (m + 1)) m
            (cohomologyMap (skelSubHomeo S (m + 1) : C(skelSub S (m + 1), skel S (m + 1))) m
              (relToAbsMap (skel S (m + 1)) (skelSub S m) m v')) := by
          apply hrel_bij.1
          rw [skelRelToNorm_connectingMap, hv']
          exact (congrArg Subtype.val hw).symm
        rw [← hv, hv_eq]
        have hker := range_connectingMap_eq_ker_relToAbsMap (skel S (m + 2)) (skelSub S (m + 1)) m
        have hmem : connectingMap (skel S (m + 2)) (skelSub S (m + 1)) m
            (cohomologyMap (skelSubHomeo S (m + 1) : C(skelSub S (m + 1), skel S (m + 1))) m
              (relToAbsMap (skel S (m + 1)) (skelSub S m) m v')) ∈
            LinearMap.ker (relToAbsMap (skel S (m + 2)) (skelSub S (m + 1)) (m + 1)) := by
          rw [← hker]; exact ⟨_, rfl⟩
        exact hmem
    apply hstab.1
    rw [map_zero]
    apply hincl_inj
    rw [map_zero]
    have hcomp : cohomologyMap (skelIncl S (Nat.le_succ (q + 1))) q
        (cohomologyMap (subtypeIncl (skel S (q + 2))) q (u₁ - u₂)) =
      cohomologyMap (subtypeIncl (skel S (q + 1))) q (u₁ - u₂) := by
      cases q with
      | zero => apply Subtype.ext; ext σ; rfl
      | succ m =>
        refine Submodule.Quotient.induction_on _ (u₁ - u₂) fun c => ?_
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
    rw [hcomp, hsk0]
  · intro y
    rcases hnorm_bij.2 y with ⟨z, rfl⟩
    have hex_v : ∃ v : RelSingCohomology (skel S (q + 1)) (skelSub S q) q,
        ∃ hcocyc : normSimpCoboundary S q (skelRelToNorm S q v) = 0,
          (match q with
           | 0 => (⟨skelRelToNorm S 0 v, hcocyc⟩ : NormSimpCohomology S 0)
           | m + 1 => (Submodule.Quotient.mk ⟨skelRelToNorm S (m + 1) v, hcocyc⟩ :
               NormSimpCohomology S (m + 1))) = z := by
      cases q with
      | zero =>
        rcases hrel_bij.2 z.1 with ⟨v, hv⟩
        refine ⟨v, by rw [hv]; exact z.2, Subtype.ext hv⟩
      | succ m =>
        refine Submodule.Quotient.induction_on _ z fun c => ?_
        rcases hrel_bij.2 c.1 with ⟨v, hv⟩
        refine ⟨v, by rw [hv]; exact c.2, congrArg Submodule.Quotient.mk (Subtype.ext hv)⟩
    rcases hex_v with ⟨v, hcocyc, hvz⟩
    have hconn0 : connectingMap (skel S (q + 2)) (skelSub S (q + 1)) q
        (cohomologyMap (skelSubHomeo S (q + 1) : C(skelSub S (q + 1), skel S (q + 1))) q
          (relToAbsMap (skel S (q + 1)) (skelSub S q) q v)) = 0 := by
      apply (skelRelToNorm_bijective hSkelExc hSimplex S (q + 1)).1
      rw [skelRelToNorm_connectingMap, hcocyc, map_zero]
    have hmem : cohomologyMap (skelSubHomeo S (q + 1) : C(skelSub S (q + 1), skel S (q + 1))) q
        (relToAbsMap (skel S (q + 1)) (skelSub S q) q v) ∈
          LinearMap.range (cohomologyMap (subtypeIncl (skelSub S (q + 1))) q) := by
      rw [range_pullback_eq_ker_connectingMap]; exact hconn0
    rcases hmem with ⟨u', hu'⟩
    rcases hstab.2 u' with ⟨u, rfl⟩
    have huv : relToAbsMap (skel S (q + 1)) (skelSub S q) q v =
        cohomologyMap (subtypeIncl (skel S (q + 1))) q u := by
      apply (cohomologyMap_homeo_bijective (skelSubHomeo S (q + 1)) q).1
      rw [← hu']
      cases q with
      | zero => apply Subtype.ext; ext σ; rfl
      | succ m =>
        refine Submodule.Quotient.induction_on _ u fun c => ?_
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
    rcases geomRealUnitCohom_eq_of_rel S q u v huv with ⟨hcocyc', heq⟩
    refine ⟨u, ?_⟩
    rw [← heq]
    congr 1
    cases q with
    | zero => exact hvz
    | succ m => exact hvz

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Assemble
