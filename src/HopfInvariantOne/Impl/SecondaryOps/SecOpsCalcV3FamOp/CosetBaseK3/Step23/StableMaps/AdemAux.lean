import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap

noncomputable section

lemma simpCohomologyMap_comp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T)
    (q : ℕ) (x : SimpCohomology U q) :
    simpCohomologyMap
      ({ toFun := fun d s => ψ.toFun d (φ.toFun d s)
         naturality := fun α s => by dsimp only; rw [φ.naturality, ψ.naturality] } : SimpMap S U) q x =
      simpCohomologyMap φ q (simpCohomologyMap ψ q x) := by
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q => refine Submodule.Quotient.induction_on _ x fun c => rfl

lemma rep_on_emSpace (ι : EMFundClasses) {m q : ℕ} (hq : 1 ≤ q)
    (x : SingCohomology (emSpace m) q) :
    ∃ f : C(emSpace m, emSpace q), cohomologyMap f q (ι.ι q) = x := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep.rep_by_simpMap
      q hq x
  let ψ : SimpMap (emSimpSet m) (emSimpSet q) :=
    { toFun := fun d s => φ.toFun d ((geomRealUnit (emSimpSet m)).toFun d s)
      naturality := fun α s => by
        dsimp only
        rw [(geomRealUnit (emSimpSet m)).naturality, φ.naturality] }
  refine ⟨geomRealMap ψ, ?_⟩
  have hinj :=
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (emSimpSet m) q).1
  apply hinj
  rw [geomRealUnitCohom_natural ψ q (ι.ι q), ι.hι q]
  change simpCohomologyMap ψ q (emFundSimpClass q) =
    simpCohomologyMap (geomRealUnit (emSimpSet m)) q x
  rw [simpCohomologyMap_comp φ (geomRealUnit (emSimpSet m)) q (emFundSimpClass q), hφ]

lemma sixStageBase_exists (S : SteenrodSquareOperations) (ι : EMFundClasses) :
    Nonempty (SixStageBase S ι 24) := by
  have hcoord : ∀ i : Fin 6, ∃ f : C(emSpace 24, emSpace (24 + deg6 i)),
      cohomologyMap f (24 + deg6 i) (ι.ι (24 + deg6 i)) = S.sq (deg6 i) 24 (ι.ι 24) := fun i =>
    rep_on_emSpace ι (by have := deg6_pos i; omega) (S.sq (deg6 i) 24 (ι.ι 24))
  choose f hf using hcoord
  refine ⟨⟨⟨fun x i => f i x, continuous_pi fun i => (f i).continuous⟩, fun i => ?_⟩⟩
  have hcomp : (emSixProdProj 24 i).comp ⟨fun x j => f j x, continuous_pi fun j => (f j).continuous⟩ = f i := by
    ext x; rfl
  rw [hcomp]
  exact hf i

lemma emSpace_add_map (hAdd : EMSpaceAddExists) (ι : EMFundClasses)
    {X : Type} [TopologicalSpace X] {q : ℕ} (hq : 1 ≤ q)
    (f₁ f₂ : C(X, emSpace q)) :
    ∃ f : C(X, emSpace q),
      cohomologyMap f q (ι.ι q) = cohomologyMap f₁ q (ι.ι q) + cohomologyMap f₂ q (ι.ι q) := by
  obtain ⟨add, hadd⟩ := hAdd ι q hq
  refine ⟨add.comp (f₁.prodMk f₂), ?_⟩
  rw [cohomologyMap_comp, LinearMap.comp_apply, hadd, map_add,
    ← LinearMap.comp_apply, ← cohomologyMap_comp, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  rfl

lemma adem_4_8 : Sq 4 * Sq 8 = Sq 12 + Sq 11 * Sq 1 + Sq 10 * Sq 2 := by
  dsimp only [Sq]
  rw [sq_adem (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    sq_zero, mul_one, zmod2_smul_eq]
  norm_num [Nat.choose]

lemma sq_comp_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (a b n : ℕ) (x : SingCohomology X n) :
    S.sq a (n + b) (S.sq b n x) =
      cohomologyCast (by omega : n + (a + b) = (n + b) + a)
        (α.act (a + b) ⟨Sq a * Sq b, mul_mem_degreePiece (sq_mem_degreePiece a) (sq_mem_degreePiece b)⟩ n x) := by
  rw [← hα.act_sq a, ← hα.act_sq b]
  exact (hα.act_mul a b ⟨Sq a, sq_mem_degreePiece a⟩ ⟨Sq b, sq_mem_degreePiece b⟩ n x
    (mul_mem_degreePiece (sq_mem_degreePiece a) (sq_mem_degreePiece b))).symm

lemma mul_sq_mem_of {d k c : ℕ} {a : SteenrodAlgebra}
    (ha : a ∈ steenrodDegreePiece d) (hc : d + k = c) :
    a * Sq k ∈ steenrodDegreePiece c :=
  hc ▸ mul_mem_degreePiece ha (sq_mem_degreePiece k)

lemma act_cast_sq_comp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {d k c n m : ℕ} (a : ↥(steenrodDegreePiece d)) (hc : d + k = c) (hnm : (n + k) + d = m)
    (hnm' : n + c = m) (x : SingCohomology X n) :
    cohomologyCast hnm (α.act d a (n + k) (S.sq k n x)) =
      cohomologyCast hnm'
        (α.act c ⟨a.1 * Sq k, mul_sq_mem_of a.2 hc⟩ n x) := by
  subst hc
  rw [← hα.act_sq k, ← hα.act_mul d k a ⟨Sq k, sq_mem_degreePiece k⟩ n x
    (mul_mem_degreePiece a.2 (sq_mem_degreePiece k)), cohomologyCast_comp]

lemma act_cast_sq_comp_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    {d₁ d₂ k c n m : ℕ} (hd : d₁ = d₂) (hc : d₂ + k = c)
    (hnm₁ : (n + k) + d₁ = m) (hnm' : n + c = m)
    {a : SteenrodAlgebra} (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    (x : SingCohomology X n) :
    cohomologyCast hnm₁ (α.act d₁ ⟨a, ha₁⟩ (n + k) (S.sq k n x)) =
      cohomologyCast hnm' (α.act c ⟨a * Sq k, mul_sq_mem_of ha₂ hc⟩ n x) := by
  subst hd
  exact act_cast_sq_comp hα ⟨a, ha₂⟩ hc hnm₁ hnm' x

lemma sq_cohomologyCast {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    cohomologyCast (by omega : b + k = a + k) (S.sq k b (cohomologyCast h x)) = S.sq k a x := by
  subst h; rfl

lemma sixLoop_pullback_sq {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (b₀ : ∀ j : Fin 6, emSpace (24 + deg6 j))
    (i : Fin 6) (k : ℕ) :
    (σ.susp (24 + deg6 i + k - 1) (by have := deg6_pos i; omega)).symm
      (cohomologyCast (by have := deg6_pos i; omega : 24 + deg6 i + k = (24 + deg6 i + k - 1) + 1)
        (cohomologyMap (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀) (24 + deg6 i + k)
          (S.sq k (24 + deg6 i)
            (cohomologyMap (emSixProdProj 24 i) (24 + deg6 i) (ι.ι (24 + deg6 i)))))) =
    cohomologyCast (by have := deg6_pos i; omega : (24 + deg6 i - 1) + k = 24 + deg6 i + k - 1)
      (S.sq k (24 + deg6 i - 1) (sixLoopClass S σ ι 24 (by omega) b₀ i)) := by
  have hi : 1 ≤ 24 + deg6 i - 1 := by have := deg6_pos i; omega
  have hnat := hS.natural k (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀)
    (24 + deg6 i) (cohomologyMap (emSixProdProj 24 i) (24 + deg6 i) (ι.ι (24 + deg6 i)))
  rw [← hnat]
  have hcomp :
      cohomologyMap (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀) (24 + deg6 i)
        (cohomologyMap (emSixProdProj 24 i) (24 + deg6 i) (ι.ι (24 + deg6 i))) =
      cohomologyMap ((emSixProdProj 24 i).comp (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀))
        (24 + deg6 i) (ι.ι (24 + deg6 i)) := by
    rw [cohomologyMap_comp]; rfl
  rw [hcomp]
  apply (σ.susp (24 + deg6 i + k - 1) (by have := deg6_pos i; omega)).injective
  rw [LinearEquiv.apply_symm_apply]
  rw [susp_cohomologyCast σ (by have := deg6_pos i; omega : (24 + deg6 i - 1) + k = 24 + deg6 i + k - 1)
    (by omega)]
  have hs := hσ.props.susp_sq k (24 + deg6 i - 1) hi (sixLoopClass S σ ι 24 (by omega) b₀ i)
  unfold sixLoopClass at hs
  rw [LinearEquiv.apply_symm_apply] at hs
  have hs' := congrArg
    (cohomologyCast (by have := deg6_pos i; omega : ((24 + deg6 i - 1) + k) + 1 = (24 + deg6 i + k - 1) + 1))
    (congrArg (cohomologyCast (by have := deg6_pos i; omega : (24 + deg6 i - 1) + 1 + k = (24 + deg6 i - 1) + k + 1)) hs.symm)
  rw [cohomologyCast_comp, cohomologyCast_comp, cohomologyCast_comp] at hs'
  have hsq_cast :
      cohomologyCast (by have := deg6_pos i; omega : (24 + deg6 i - 1) + 1 + k = 24 + deg6 i + k)
        (S.sq k ((24 + deg6 i - 1) + 1)
          (cohomologyCast (by have := deg6_pos i; omega : 24 + deg6 i = (24 + deg6 i - 1) + 1)
            (cohomologyMap ((emSixProdProj 24 i).comp (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀))
              (24 + deg6 i) (ι.ι (24 + deg6 i))))) =
      S.sq k (24 + deg6 i)
        (cohomologyMap ((emSixProdProj 24 i).comp (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀))
          (24 + deg6 i) (ι.ι (24 + deg6 i))) :=
    sq_cohomologyCast k (by have := deg6_pos i; omega : 24 + deg6 i = (24 + deg6 i - 1) + 1) _
  rw [← hsq_cast, cohomologyCast_comp]
  exact hs'

lemma sixLoop_pullback_proj {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (ι : EMFundClasses) (b₀ : ∀ j : Fin 6, emSpace (24 + deg6 j)) (i : Fin 6) :
    (σ.susp (24 + deg6 i - 1) (by have := deg6_pos i; omega)).symm
      (cohomologyCast (by have := deg6_pos i; omega : 24 + deg6 i = (24 + deg6 i - 1) + 1)
        (cohomologyMap (evalLoop (∀ j : Fin 6, emSpace (24 + deg6 j)) b₀) (24 + deg6 i)
          (cohomologyMap (emSixProdProj 24 i) (24 + deg6 i) (ι.ι (24 + deg6 i))))) =
    sixLoopClass S σ ι 24 (by omega) b₀ i := by
  unfold sixLoopClass
  rw [cohomologyMap_comp]; rfl

def emSpaceCast {a b : ℕ} (h : a = b) : C(emSpace a, emSpace b) :=
  h ▸ ContinuousMap.id (emSpace a)

lemma emSpaceCast_cohom_comp (ι : EMFundClasses) {X : Type} [TopologicalSpace X]
    {a b : ℕ} (h : a = b) (f : C(X, emSpace a)) :
    cohomologyMap ((emSpaceCast h).comp f) b (ι.ι b) =
      cohomologyCast h (cohomologyMap f a (ι.ι a)) := by
  subst h; rfl

lemma loopClass_pullback_hofib
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {B₁ B₂ K₁ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace K₁]
    {m J : ℕ} (hm : 1 ≤ m)
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)))
    (x₀ : B₁) (y₀ : B₂) (b : C(B₁, B₂))
    (h : C(K₁, ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b)) (p : Path y₀ (b x₀))
    (r : Fin (J + 1)) (q d : ℕ) (hq : 1 ≤ q) (hq' : q = m + 2 ^ r.1 - 1)
    (hd : d = m + 2 ^ r.1)
    (c : C(K₁, emSpace d))
    (hc : (emSpaceCast hd.symm).comp ((emProdProj m J r).comp h) = c) :
    cohomologyMap
      ((loopConj (baseBridge k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_zero k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_one k₁ k₂ x₀ y₀ b h H p)).comp
        (loopMapOf h (k₁ x₀))) q
      (cohomologyCast hq'.symm (loopClass S σ ι m J hm (k₂ y₀) r)) =
    (σ.susp q hq).symm
      (cohomologyCast (by omega : d = q + 1)
        (cohomologyMap (evalLoop K₁ (k₁ x₀)) d (cohomologyMap c d (ι.ι d)))) := by
  subst hq'; subst hd; subst hc
  unfold loopClass
  have hpl := hofibMapOfSquare_pullback_loop hσ k₁ k₂ x₀ y₀ b h H p
    (q := m + 2 ^ r.1 - 1) hq
    (cohomologyCast (by omega : m + 2 ^ r.1 = (m + 2 ^ r.1 - 1) + 1)
      (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))
  have heq :
      cohomologyMap ((emProdProj m J r).comp (evalLoop _ (k₂ y₀))) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
      cohomologyMap (evalLoop _ (k₂ y₀)) (m + 2 ^ r.1)
        (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) := by
    rw [cohomologyMap_comp]; rfl
  change cohomologyMap _ (m + 2 ^ r.1 - 1) ((σ.susp (m + 2 ^ r.1 - 1) hq).symm
    (cohomologyCast (by omega)
      (cohomologyMap ((emProdProj m J r).comp (evalLoop _ (k₂ y₀))) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))) = _
  rw [heq, ← cohomologyMap_cast]
  rw [hpl, cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp, cohomologyMap_cast]
  rfl

def piHomotopy {X : Type} [TopologicalSpace X] {n : ℕ} {Y : Fin n → Type}
    [∀ i, TopologicalSpace (Y i)]
    {f g : C(X, ∀ i, Y i)}
    (h : ∀ i, ContinuousMap.Homotopic ((ContinuousMap.eval i).comp f) ((ContinuousMap.eval i).comp g)) :
    ContinuousMap.Homotopy f g :=
  let H : ∀ i, ContinuousMap.Homotopy ((ContinuousMap.eval i).comp f) ((ContinuousMap.eval i).comp g) :=
    fun i => (h i).some
  { toFun := fun p i => H i p
    continuous_toFun := continuous_pi fun i => (H i).continuous
    map_zero_left := fun x => funext fun i => (H i).apply_zero x
    map_one_left := fun x => funext fun i => (H i).apply_one x }

lemma emSpace_path {m : ℕ} (hm : 1 ≤ m) (x y : emSpace m) : Nonempty (Path x y) := by
  haveI : PathConnectedSpace (emSpace m) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic.emSpacePathConn m hm
  exact PathConnectedSpace.joined x y

lemma mul_sq_mem {a b c : ℕ} (hc : a + b = c) :
    Sq a * Sq b ∈ steenrodDegreePiece c :=
  hc ▸ mul_mem_degreePiece (sq_mem_degreePiece a) (sq_mem_degreePiece b)

lemma act_cast_deg {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X]
    {k₁ k₂ m₁ m₂ d : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂) (hd₁ : m₁ + k₁ = d) (hd₂ : m₂ + k₂ = d)
    {a : SteenrodAlgebra} (ha₁ : a ∈ steenrodDegreePiece k₁) (ha₂ : a ∈ steenrodDegreePiece k₂)
    (x : SingCohomology X m₁) (y : SingCohomology X m₂)
    (hxy : cohomologyCast hm x = y) :
    cohomologyCast hd₁ (α.act k₁ ⟨a, ha₁⟩ m₁ x) =
      cohomologyCast hd₂ (α.act k₂ ⟨a, ha₂⟩ m₂ y) := by
  subst hk; subst hm; subst hxy; rfl

lemma act_cast_deg_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X]
    {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    {a : SteenrodAlgebra} (ha₁ : a ∈ steenrodDegreePiece k₁) (ha₂ : a ∈ steenrodDegreePiece k₂)
    (x : SingCohomology X m₁) (y : SingCohomology X m₂)
    (hxy : cohomologyCast hm x = y) :
    cohomologyCast (by omega : m₁ + k₁ = m₂ + k₂) (α.act k₁ ⟨a, ha₁⟩ m₁ x) =
      α.act k₂ ⟨a, ha₂⟩ m₂ y := by
  subst hk; subst hm; subst hxy; rfl

lemma sq_comp_eq_of_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (a b c n : ℕ) (hc : a + b = c) (x : SingCohomology X n) :
    S.sq a (n + b) (S.sq b n x) =
      cohomologyCast (by omega : n + c = (n + b) + a)
        (α.act c ⟨Sq a * Sq b, mul_sq_mem hc⟩ n x) := by
  subst hc
  exact sq_comp_eq hα a b n x

lemma sq1_sq8_24 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (x : SingCohomology (emSpace 24) 24) :
    S.sq 1 32 (S.sq 8 24 x) = S.sq 9 24 x := by
  rw [sq_comp_eq_of_eq hα 1 8 9 24 rfl x]
  have ha : (⟨Sq 1 * Sq 8, mul_sq_mem (a := 1) (b := 8) (c := 9) rfl⟩ :
      ↥(steenrodDegreePiece 9)) = ⟨Sq 9, sq_mem_degreePiece 9⟩ :=
    Subtype.ext adem_1_8
  rw [ha, hα.act_sq 9]; rfl

lemma sq2_sq8_24 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (x : SingCohomology (emSpace 24) 24) :
    S.sq 2 32 (S.sq 8 24 x) = S.sq 9 25 (S.sq 1 24 x) + S.sq 10 24 x := by
  rw [sq_comp_eq_of_eq hα 2 8 10 24 rfl x, sq_comp_eq_of_eq hα 9 1 10 24 rfl x]
  have h91 : Sq 9 * Sq 1 ∈ steenrodDegreePiece 10 :=
    mul_sq_mem (a := 9) (b := 1) (c := 10) rfl
  have ha : (⟨Sq 2 * Sq 8, mul_sq_mem (a := 2) (b := 8) (c := 10) rfl⟩ :
      ↥(steenrodDegreePiece 10)) =
      ⟨Sq 9 * Sq 1, h91⟩ + ⟨Sq 10, sq_mem_degreePiece 10⟩ := by
    apply Subtype.ext; exact adem_2_8.trans (add_comm _ _)
  rw [ha, hα.act_add, map_add, hα.act_sq 10]; rfl

lemma sq4_sq8_24 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (x : SingCohomology (emSpace 24) 24) :
    S.sq 4 32 (S.sq 8 24 x) =
      S.sq 11 25 (S.sq 1 24 x) + S.sq 10 26 (S.sq 2 24 x) + S.sq 12 24 x := by
  rw [sq_comp_eq_of_eq hα 4 8 12 24 rfl x, sq_comp_eq_of_eq hα 11 1 12 24 rfl x,
    sq_comp_eq_of_eq hα 10 2 12 24 rfl x]
  have h11 : Sq 11 * Sq 1 ∈ steenrodDegreePiece 12 :=
    mul_sq_mem (a := 11) (b := 1) (c := 12) rfl
  have h10 : Sq 10 * Sq 2 ∈ steenrodDegreePiece 12 :=
    mul_sq_mem (a := 10) (b := 2) (c := 12) rfl
  have ha : (⟨Sq 4 * Sq 8, mul_sq_mem (a := 4) (b := 8) (c := 12) rfl⟩ :
      ↥(steenrodDegreePiece 12)) =
      ⟨Sq 11 * Sq 1, h11⟩ + ⟨Sq 10 * Sq 2, h10⟩ + ⟨Sq 12, sq_mem_degreePiece 12⟩ := by
    apply Subtype.ext
    change Sq 4 * Sq 8 = Sq 11 * Sq 1 + Sq 10 * Sq 2 + Sq 12
    rw [adem_4_8]; abel
  rw [ha, hα.act_add, hα.act_add, map_add, map_add, hα.act_sq 12]; rfl

lemma sq8_sq8_24 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (x : SingCohomology (emSpace 24) 24) :
    S.sq 8 32 (S.sq 8 24 x) =
      S.sq 15 25 (S.sq 1 24 x) + S.sq 14 26 (S.sq 2 24 x) + S.sq 12 28 (S.sq 4 24 x) := by
  rw [sq_comp_eq_of_eq hα 8 8 16 24 rfl x, sq_comp_eq_of_eq hα 15 1 16 24 rfl x,
    sq_comp_eq_of_eq hα 14 2 16 24 rfl x, sq_comp_eq_of_eq hα 12 4 16 24 rfl x]
  have h15 : Sq 15 * Sq 1 ∈ steenrodDegreePiece 16 :=
    mul_sq_mem (a := 15) (b := 1) (c := 16) rfl
  have h14 : Sq 14 * Sq 2 ∈ steenrodDegreePiece 16 :=
    mul_sq_mem (a := 14) (b := 2) (c := 16) rfl
  have h12 : Sq 12 * Sq 4 ∈ steenrodDegreePiece 16 :=
    mul_sq_mem (a := 12) (b := 4) (c := 16) rfl
  have ha : (⟨Sq 8 * Sq 8, mul_sq_mem (a := 8) (b := 8) (c := 16) rfl⟩ :
      ↥(steenrodDegreePiece 16)) =
      ⟨Sq 15 * Sq 1, h15⟩ + ⟨Sq 14 * Sq 2, h14⟩ + ⟨Sq 12 * Sq 4, h12⟩ := by
    apply Subtype.ext; exact adem_8_8
  rw [ha, hα.act_add, hα.act_add, map_add, map_add]

lemma kMap_proj_cohom {S : SteenrodSquareOperations} {ι : EMFundClasses}
    (k'' : SixStageBase S ι 24) (i : Fin 6) :
    cohomologyMap k''.kMap (24 + deg6 i) (cohomologyMap (emSixProdProj 24 i) (24 + deg6 i) (ι.ι (24 + deg6 i))) =
      S.sq (deg6 i) 24 (ι.ι 24) := by
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  exact k''.hkMap i

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux
