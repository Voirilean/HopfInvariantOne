import HopfInvariantOne.Impl.SecondaryOps.ActionV2.GradAlg

/-!
# The left action of the mod 2 Steenrod algebra on cohomology (Adams 1960, §3.2–3.5)

Every family `S` of Steenrod squares satisfying the standard axioms gives rise to a
graded left action `α` of `A` on mod 2 cohomology: `Sq^k` acts as `S.sq k`, the action is
additive, multiplicative (`(a * b) · x = a · (b · x)`) and natural.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.ActionV2

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2

/-! ### Concentrated families: closure properties -/

theorem Pt_add {f g : GradAlg} {d : ℕ} (hf : Pt f d) (hg : Pt g d) : Pt (f + g) d := by
  intro k hk
  rw [Pi.add_apply, hf k hk, hg k hk, add_zero]

theorem Pt_smul {f : GradAlg} {d : ℕ} (r : ZMod 2) (hf : Pt f d) : Pt (r • f) d := by
  intro k hk
  rw [Pi.smul_apply, hf k hk, smul_zero]

theorem Pt_sum {ι : Type} (s : Finset ι) (F : ι → GradAlg) {d : ℕ} (h : ∀ i ∈ s, Pt (F i) d) :
    Pt (∑ i ∈ s, F i) d := by
  intro k hk
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

theorem Pt_conv {f g : GradAlg} {d e : ℕ} (hf : Pt f d) (hg : Pt g e) : Pt (f * g) (d + e) := by
  intro k hk
  show conv f g k = 0
  rw [conv_pt hf hg k]
  exact dif_neg (Ne.symm hk)

theorem list_map_id_sum (I : List ℕ) : (I.map id).sum = I.sum := by simp

theorem Pt_prod {ι : Type} (F : ι → GradAlg) (deg : ι → ℕ) (hF : ∀ i, Pt (F i) (deg i)) :
    ∀ l : List ι, Pt (l.map F).prod (l.map deg).sum := by
  intro l
  induction l with
  | nil => simpa using pt_oneAlg
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact Pt_conv (hF i) ih

/-- Two families concentrated in the same degree agree as soon as their values do. -/
theorem GradAlg.ext_pt {f g : GradAlg} {d : ℕ} (hf : Pt f d) (hg : Pt g d) (h : f d = g d) :
    f = g := by
  funext k
  by_cases hk : k = d
  · rw [hk]; exact h
  · rw [hf k hk, hg k hk]

/-! ### The family of Steenrod squares -/

/-- The graded family `Sq^k`, concentrated in degree `k` with value `S.sq k`. -/
noncomputable def sqAlg (S : SteenrodSquareOperations) (k : ℕ) : GradAlg :=
  fun d => if h : k = d then castGradOp h ⟨S.sq k⟩ else 0

theorem one_left_zero : (1 : GradAlg) 0 = idOp := rfl

theorem one_left_succ (d : ℕ) : (1 : GradAlg) (d + 1) = 0 := rfl

theorem sqAlg_pt (S : SteenrodSquareOperations) (k : ℕ) : Pt (sqAlg S k) k := by
  intro j hj
  show (if h : k = j then castGradOp h ⟨S.sq k⟩ else 0) = 0
  exact dif_neg (Ne.symm hj)

theorem sqAlg_at (S : SteenrodSquareOperations) (k : ℕ) : sqAlg S k k = ⟨S.sq k⟩ := by
  show (if h : k = k then castGradOp h ⟨S.sq k⟩ else 0) = _
  rw [dif_pos rfl, castGradOp_rfl]

theorem gradOp_sq_zero (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    (⟨S.sq 0⟩ : GradOp 0) = idOp := by
  apply GradOp.ext
  intro X inst n x
  exact hS.sq_zero n x

theorem sqAlg_zero (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    sqAlg S 0 = 1 := by
  funext d
  rcases d with _ | d
  · rw [sqAlg_at, gradOp_sq_zero S hS]
    exact one_left_zero.symm
  · show (if h : 0 = d + 1 then castGradOp h ⟨S.sq 0⟩ else 0) = (1 : GradAlg) (d + 1)
    rw [dif_neg (by omega)]
    rfl

/-! ### The Adem relations -/

theorem sqAlg_adem (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) {a b : ℕ}
    (ha : 0 < a) (hab : a < 2 * b) :
    sqAlg S a * sqAlg S b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
          (sqAlg S (a + b - c) * sqAlg S c)) := by
  have hPt1 : Pt (sqAlg S a * sqAlg S b) (a + b) :=
    Pt_conv (sqAlg_pt S a) (sqAlg_pt S b)
  have hPt2 : Pt (∑ c ∈ Finset.range (a / 2 + 1),
      ((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
        (sqAlg S (a + b - c) * sqAlg S c))) (a + b) := by
    refine Pt_sum _ _ fun c hc => ?_
    have hclt : c < a / 2 + 1 := Finset.mem_range.mp hc
    have h1 : Pt (((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
        (sqAlg S (a + b - c) * sqAlg S c))) ((a + b - c) + c) :=
      Pt_smul _ (Pt_conv (sqAlg_pt S (a + b - c)) (sqAlg_pt S c))
    have h2 : (a + b - c) + c = a + b := by omega
    rw [h2] at h1
    exact h1
  refine GradAlg.ext_pt hPt1 hPt2 ?_
  have hconv : (sqAlg S a * sqAlg S b) (a + b) = conv (sqAlg S a) (sqAlg S b) (a + b) := rfl
  apply GradOp.ext
  intro X inst n x
  rw [Finset.sum_apply, GradOp.sum_app, hconv,
    conv_pt (sqAlg_pt S a) (sqAlg_pt S b) (a + b), dif_pos rfl, castGradOp_rfl,
    compOp_apply, sqAlg_at, sqAlg_at]
  rw [hS.sq_adem ha hab n x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hclt : c < a / 2 + 1 := Finset.mem_range.mp hc
  have hconv2 : (sqAlg S (a + b - c) * sqAlg S c) (a + b) =
      conv (sqAlg S (a + b - c)) (sqAlg S c) (a + b) := rfl
  have hcp : conv (sqAlg S (a + b - c)) (sqAlg S c) (a + b) =
      castGradOp (by omega : (a + b - c) + c = a + b)
        (compOp (sqAlg S (a + b - c) (a + b - c)) (sqAlg S c c)) := by
    rw [conv_pt (sqAlg_pt S (a + b - c)) (sqAlg_pt S c) (a + b)]
    exact dif_pos (by omega)
  have key : cohomologyCast (by omega : n + b + a = n + (a + b))
        (((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
          cohomologyCast (by omega : (n + c) + (a + b - c) = (n + b) + a)
            (S.sq (a + b - c) (n + c) (S.sq c n x))) =
      ((((Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2)) •
        (sqAlg S (a + b - c) * sqAlg S c)) (a + b)).app n x := by
    rw [map_smul, Pi.smul_apply, hconv2, hcp, GradOp.smul_app, castGradOp_apply,
      sqAlg_at, sqAlg_at, compOp_apply, cohomologyCast_trans, cohomologyCast_trans]
  rw [dif_pos (by omega)]
  exact key

/-! ### The algebra homomorphism from the free algebra -/

noncomputable def sqFreeHom (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] GradAlg :=
  FreeAlgebra.lift (ZMod 2) (sqAlg S)

theorem sqFreeHom_ι (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (k : ℕ) :
    sqFreeHom S hS (FreeAlgebra.ι (ZMod 2) k) = sqAlg S k :=
  FreeAlgebra.lift_ι_apply _ k

theorem sqFreeHom_rel (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    ∀ x y, AdemRel x y → sqFreeHom S hS x = sqFreeHom S hS y := by
  intro x y hxy
  cases hxy with
  | sq_zero =>
    rw [sqFreeHom_ι, sqAlg_zero S hS, map_one]
  | adem a b ha hab =>
    rw [map_mul, map_sum, sqFreeHom_ι, sqFreeHom_ι]
    simp only [map_smul, map_mul, sqFreeHom_ι]
    exact sqAlg_adem S hS ha hab

/-- The action homomorphism `A → GradAlg` induced by `Sq^k ↦ S.sq k`. -/
noncomputable def steenrodAct (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    SteenrodAlgebra →ₐ[ZMod 2] GradAlg :=
  RingQuot.liftAlgHom (ZMod 2) ⟨sqFreeHom S hS, sqFreeHom_rel S hS⟩

theorem sqMonomial_def (I : List ℕ) : sqMonomial I = (I.map sq).prod := rfl

theorem steenrodAct_sq (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (k : ℕ) :
    steenrodAct S hS (sq k) = sqAlg S k := by
  show (RingQuot.liftAlgHom (ZMod 2) ⟨sqFreeHom S hS, sqFreeHom_rel S hS⟩)
      ((RingQuot.mkAlgHom (ZMod 2) AdemRel) (FreeAlgebra.ι (ZMod 2) k)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, sqFreeHom_ι]

theorem steenrodAct_sqMonomial (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (I : List ℕ) : steenrodAct S hS (sqMonomial I) = (I.map (sqAlg S)).prod := by
  rw [sqMonomial_def]
  induction I with
  | nil => simp
  | cons k I ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, ih,
      steenrodAct_sq]

/-- The action of an element of degree `d` is concentrated in degree `d`. -/
theorem steenrodAct_pt (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (d : ℕ)
    {a : SteenrodAlgebra} (ha : a ∈ steenrodDegreePiece d) : Pt (steenrodAct S hS a) d := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hIsum, rfl⟩ := hx
    subst hIsum
    rw [steenrodAct_sqMonomial]
    have h4 : Pt ((I.map (sqAlg S)).prod) (I.map id).sum :=
      Pt_prod _ id (fun i => sqAlg_pt S i) I
    rw [list_map_id_sum] at h4
    exact h4
  | zero => rw [map_zero]; exact pt_zero d
  | add x y _ _ hx hy => rw [map_add]; exact Pt_add hx hy
  | smul c x _ hx => rw [map_smul]; exact Pt_smul c hx

/-! ### Naturality -/

theorem GradOp.natural_idOp : (idOp : GradOp 0).Natural := by
  intro X Y instX instY f n x
  rfl

theorem natural_prod (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    ∀ I : List ℕ, (((I.map (sqAlg S)).prod) I.sum).Natural := by
  intro I
  induction I with
  | nil => exact GradOp.natural_idOp
  | cons k I ih =>
    have hrest : Pt ((I.map (sqAlg S)).prod) I.sum := by
      have h4 := Pt_prod (sqAlg S) id (fun i => sqAlg_pt S i) I
      simpa [List.map_id] using h4
    have h1 : (((k :: I).map (sqAlg S)).prod) (k + I.sum) =
        castGradOp rfl (compOp (sqAlg S k k) ((I.map (sqAlg S)).prod I.sum)) := by
      rw [List.map_cons, List.prod_cons]
      show conv (sqAlg S k) ((I.map (sqAlg S)).prod) (k + I.sum) = _
      rw [conv_pt (sqAlg_pt S k) hrest _, dif_pos rfl]
    rw [List.sum_cons, h1, sqAlg_at]
    have hnat : ((compOp (⟨S.sq k⟩ : GradOp k) ((I.map (sqAlg S)).prod I.sum))).Natural :=
      GradOp.natural_compOp (hS.natural k) ih
    exact @GradOp.natural_castGradOp (k + I.sum) (k + I.sum) rfl _ hnat

theorem steenrodAct_natural (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (d : ℕ)
    {a : SteenrodAlgebra} (ha : a ∈ steenrodDegreePiece d) :
    ((steenrodAct S hS a) d).Natural := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hIsum, rfl⟩ := hx
    subst hIsum
    rw [steenrodAct_sqMonomial]
    exact natural_prod S hS I
  | zero => rw [map_zero]; exact GradOp.natural_zero
  | add x y _ _ hx hy => rw [map_add, Pi.add_apply]; exact GradOp.natural_add hx hy
  | smul c x _ hx => rw [map_smul, Pi.smul_apply]; exact GradOp.natural_smul c hx

/-! ### The action -/

/-- Adams 1960, §3.2–3.5: the graded left action of `A` on mod 2 cohomology. -/
noncomputable def steenrodAction (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    SteenrodAction S where
  act d a := (steenrodAct S hS (a : SteenrodAlgebra) d).app

theorem steenrodAction_sq (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (k : ℕ)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    (steenrodAction S hS).act k ⟨sq k, sq_mem_degreePiece k⟩ n x = S.sq k n x := by
  have h1 : steenrodAct S hS (sq k) = sqAlg S k := steenrodAct_sq S hS k
  show ((steenrodAct S hS (sq k)) k).app n x = S.sq k n x
  rw [h1, sqAlg_at]

theorem steenrodAction_add (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (d : ℕ)
    (a b : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    (steenrodAction S hS).act d (a + b) n x =
      (steenrodAction S hS).act d a n x + (steenrodAction S hS).act d b n x := by
  show ((steenrodAct S hS ((a : SteenrodAlgebra) + (b : SteenrodAlgebra)) d).app n x) =
    ((steenrodAct S hS (a : SteenrodAlgebra) d).app n x) +
      ((steenrodAct S hS (b : SteenrodAlgebra) d).app n x)
  rw [map_add, Pi.add_apply, GradOp.add_app]

theorem steenrodAction_mul (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (d d' : ℕ) (a : ↥(steenrodDegreePiece d)) (b : ↥(steenrodDegreePiece d'))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
    (hab : (a : SteenrodAlgebra) * (b : SteenrodAlgebra) ∈ steenrodDegreePiece (d + d')) :
    cohomologyCast (by omega : n + (d + d') = (n + d') + d)
        ((steenrodAction S hS).act (d + d') ⟨(a : SteenrodAlgebra) * (b : SteenrodAlgebra), hab⟩ n x)
      = (steenrodAction S hS).act d a (n + d') ((steenrodAction S hS).act d' b n x) := by
  have hPtA : Pt (steenrodAct S hS (a : SteenrodAlgebra)) d :=
    steenrodAct_pt S hS d (Submodule.coe_mem a)
  have hPtB : Pt (steenrodAct S hS (b : SteenrodAlgebra)) d' :=
    steenrodAct_pt S hS d' (Submodule.coe_mem b)
  have hmul : steenrodAct S hS ((a : SteenrodAlgebra) * (b : SteenrodAlgebra)) =
      conv (steenrodAct S hS (a : SteenrodAlgebra)) (steenrodAct S hS (b : SteenrodAlgebra)) :=
    map_mul _ _ _
  show cohomologyCast (by omega : n + (d + d') = (n + d') + d)
      (((steenrodAct S hS ((a : SteenrodAlgebra) * (b : SteenrodAlgebra)) (d + d')).app n) x) =
    ((steenrodAct S hS (a : SteenrodAlgebra) d).app (n + d'))
      (((steenrodAct S hS (b : SteenrodAlgebra) d').app n) x)
  rw [hmul, conv_pt hPtA hPtB (d + d'), dif_pos rfl, castGradOp_rfl, compOp_apply]
  rw [cohomologyCast_trans]
  exact cohomologyCast_self (X := X) _ rfl _

theorem steenrodAction_natural (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SingCohomology Y n) :
    (steenrodAction S hS).act d a n (cohomologyMap f n x) =
      cohomologyMap f (n + d) ((steenrodAction S hS).act d a n x) :=
  steenrodAct_natural S hS d (Submodule.coe_mem a) f n x

/-- Adams 1960, §3.2–3.5: every family of Steenrod squares satisfying the standard
axioms admits a compatible graded left action of the mod 2 Steenrod algebra. -/
theorem steenrodActionStatement : SteenrodActionStatement := by
  intro S hS
  exact ⟨steenrodAction S hS,
    ⟨steenrodAction_sq S hS, steenrodAction_add S hS, steenrodAction_mul S hS,
      steenrodAction_natural S hS⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.ActionV2
