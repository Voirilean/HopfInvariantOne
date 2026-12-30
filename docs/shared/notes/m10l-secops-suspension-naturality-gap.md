# `M10L_SECOPS` (Adams §§3.6–4.5, left-action `SecondaryOpsV2`) — status, analysis, recommendation

> Written while holding card `M10L_SECOPS` (session `cd569ebc`).  This note records *why*
> the card cannot be completed along its current reduction and what the mathematical
> obstruction is, so that a later agent (or a maintenance card) can repair the interface.

## 0. 摘要（中文）

* 子卡 `M10L_SECOPS_SYS`（`SecOpsCalcStatement`：存在系统 `sys` 同时满足 `SysLin` 与
  `CPValue`）已被 Lean 4 内核**机器证伪**，原因是 `Specs.SecondaryOpsV2.SuspensionProps`
  只要求 `σ.susp` 与 Steen 平方交换，**没有要求 `σ.susp` 关于空间 `X` 的自然性**；
  在 `W = S¹⁶ ⊕ ℂP¹²` 的 16 次上同调上用 A-模剪切自同构扭转 `σ.susp` 即可破坏
  `Φ_{0,3}` 的 `SecondaryOp.stable`。
* 本卡目标 `Chapter4V2Split.SecOpsLinearityAndEvalStatement` 对**同一个**病态 `σ` 全称量化，
  其非零性条款（见 §2）本质上要求系统的二次运算取到 Adams 的经典值
  `Φ_{0,k}(y^{2^k}) = y^{2^k+2^{k-1}}`；而这一要求恰恰是 `CPValue` 被证伪的部分内容。
* 结论：目标命题**缺少前提**（`σ.susp` 的自然性），其归约链（五个平铺子卡中的
  `M10L_SECOPS_SYS`）已被机器证伪，无法按原拆卡完成。建议用维护卡给
  `SuspensionProps` 补上自然性（或把相关命题改为只对自然悬挂数据成立）后重拆。

## 1. The machine refutation of the child `M10L_SECOPS_SYS`

Feedback `MACHINE_REFUTED` on `M10L_SECOPS_SYS`:

> `SuspensionStructure` / `SuspensionProps` lacks naturality of `σ.susp` in `X`; twisting
> `σ.susp` on `W = S^{16} ⊕ ℂP^{12}` in degree 16 by an A-module shear automorphism breaks
> `SecondaryOp.stable` for `Φ_{0,3}` under `CPValue`.

Concretely: on `W = Sphere 16 ⊕ CPn 12` every positive-degree square kills `y₁₂^8 ∈ H¹⁶`,
so the transvection `T : (a,b) ↦ (a, b + ψ(a)•y₁₂^8)` is an `A`-module automorphism of
`H^*(W)`; composing a natural suspension isomorphism with `T` gives a `σ` that still
satisfies `SuspensionProps` (because `T` commutes with all squares) but for which **no**
system `sys` can realise the values prescribed by `CPValue`.

This is a defect of the *interface*, not of the proof: mathematically, the suspension
isomorphism `H^n(X) ≅ H^{n+1}(ΣX)` is natural in `X`, and Adams's construction of the
secondary operations `Φ_{i,j}` (§3.6, §4.2) uses that naturality.

## 2. What the parent statement actually requires

`SecOpsLinearityAndEvalStatement` reads: for all `S`, `α`, `σ` there is `sys`, and for every
`k ≥ 3` there are cycles `Z_p`, coefficients `a_p`, a class `c ∈ A_{2^{k+1}}` with

* the Theorem 3.7.1 congruence `α.act c (u) - ∑_p linTerm_p(u) ∈ totalIndeterminacy`, and
* non-vanishing `∑_p linTerm_p(y^{2^k}) ∉ totalIndeterminacy` on every model of `ℂP^∞`.

Two reductions (all degrees forced by `ha : a_p ∈ A_{2^{k+1}+1-pairDeg p}`):

1. **Only the pairs `(0,j)` can contribute on `ℂP^∞`.**  For `p = (i,j)` with `i ≥ 1`,
   `pairDeg p = 2^i + 2^j` is even, hence `Φ_p(y^{2^k}) ∈ H^{2·2^k + pairDeg p - 1}` is an
   odd-degree group of `ℂP^∞`, i.e. `0` (`odd_subsingleton`).
2. **Among `(0,j)`, only `j = k` survives.**  For `a ∈ A_{2^{k+1}-2^j}` acting on
   `y^{2^k+2^{j-1}}` the coefficient is `C(2^k + 2^{j-1}, 2^k - 2^{j-1})`, which is even for
   `j < k` by Lucas' theorem (e.g. `k = 3, j = 2`: `C(10,6) = 210`).

Hence the non-vanishing clause is *equivalent* to

```
a_{0,k} · Φ_{0,k}(y^{2^k}) ≠ 0     (totalIndeterminacy = ⊥ on ℂP^∞, see `Final/Basic.lean`)
```

and, by `MilnorActionCP` (coefficient `C(3·2^{k-1}, 2^{k-1}) = 1`) together with
`MilnorNormalized` (`⟨ξ₁^{2^k}, a_{0,k}⟩ = 1`), to the **classical value**

```
Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}.
```

So the parent card is *exactly* the statement "for every suspension structure `σ` (no
naturality required) there is a system of secondary operations realising Adams's value of
Theorem 4.5.1 on `ℂP^∞`" — the very part of `SecOpsCalcStatement` that was refuted for the
sheared `σ`.

## 3. Why no cheap substitute exists

* **Primary operations cannot work.**  If every operation of the system were a primary
  operation `Q_p ∈ A_{pairDeg p - 1}`, then `∑_p a_p Q_p y^{2^k} = ⟨ξ₁^{2^{k+1}}, ∑_p a_p Q_p⟩ y^{2^{k+1}} = 0`,
  because `ξ₁^{2^{k+1}}` is primitive in `A^*` and both factors of every `a_p Q_p` have
  positive degree.  (This is the algebraic reason why secondary operations are needed.)
* **The congruence clause is not the obstruction.**  With the *zero* system it holds
  trivially with `c = 0`; the whole content of the card is the non-vanishing clause.
* **Consistency of the axioms for pathological `σ`.**  Writing `τ_{X,n} := σ.susp_n ∘ canon_n^{-1}`
  for the "defect" of `σ` from the canonical suspension, a computation with Axioms 3 and 4
  gives, for every map `f : X → Y`, every `v ∈ D_m(Y)` and `δ := (Σf)^*σ^Y_m(v) - σ^X_m(f^*v)`,
  the *defect-killing constraint*
  `Φ^X_{m+1}(δ) ∈ indeterminacy + (Σf)^*(indeterminacy) + D'`,
  where `D'` is the naturality defect of `σ` in degree `m+N-1` applied to `Φ^Y_m(v)`.
  For the naive "swap" twist on `Y = ℂP^∞ ⊔ ℂP^∞` this constraint degenerates to a tautology,
  so a one-line counterexample for the *parent* statement is not available either; a genuine
  refutation (or proof) requires the full `A`-module structure of `H^*(ℂP^∞ ⊔ ℂP^∞)`,
  i.e. essentially Adams's §3.6 construction.

## 4. Recommendation

1. **Repair the interface** (needs a `MAINTENANCE` card, i.e. explicit user consent): add to
   `Specs.SecondaryOpsV2.SuspensionProps` the naturality
   `∀ (f : C(X,Y)) (n : ℕ) (hn : 1 ≤ n) (x), σ.susp (n) (cohomologyMap f n x) = cohomologyMap (Suspension.continuous_map f) (n+1) (σ.susp n hn x)`
   (or state the secondary-operation theorems only for suspension data obtained from
   `Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap`, which *is* natural).
2. After the repair, re-split `M10L_SECOPS` with the child `M10L_SECOPS_SYS` replaced by a
   card that constructs Adams's operations `Φ_{i,j}` (§3.6, §4.2) for *natural* suspension
   data; the four completed children (`_ALG`, `_REL`, `_CP`, `_FINAL`) remain valid.
3. Until then, `SecOpsLinearityAndEvalStatement` and `SecOpsCalcStatement` should be treated
   as **unprovable as stated** (missing hypothesis), in the same sense as
   `Chapter2Ext.Theorem262Statement` in the roadmap errata.


## 5. Addendum (session `0229861a`, holding `M10L_SECOPS` after the rollback)

The parent statement `Chapter4V2Split.SecOpsLinearityAndEvalStatement` is itself **false**:
the same sheared suspension `σ` breaks the *non-vanishing clause* of every witness, without
any use of `CPValue` or `SysLin`.  The argument is a short variant of the child refutation and
only uses the axioms of `SecondaryOp` (`additive`, `natural`, `stable`) together with the
(non-formalized but mathematically standard) naturality of the canonical suspension
isomorphism `σ₀ = suspCohomMap`.

### Sketch

Assume the conclusion of `SecOpsLinearityAndEvalStatement` holds for the sheared `σ` with some
`sys`; apply it to `k = 3` and fix a witness `(Z, a, c)`.  For each pair `p ∈ PairIdx 3` write
`Φ_p = sys.op (Z p) (pairDeg p) …` (cutoff `J_p = p.1.2.val ≤ 3`, `N_p = pairDeg p ≥ 2`).

Let `W := Sphere 16 ⊕ CPn 12` (disjoint union), let `a ∈ H¹⁶(W)` be `inl^*(gen)` and
`s := inr^* i^*(y^8)` with `i = cpToInf 12 : CPn 12 → CP^∞`.  On `W`:

* `H^odd(W) = 0`; `H^{15+N_p}(S^16) = 0`; `H^{15+N_p}(ΣS^16) = 0` (for `N_p ≥ 2`);
* `indet_p^W(16) = indet_p^{CPn 12}(16) = indet_p^{ΣW}(17) = 0`:
  the `r ≥ 1` generators live in `H^{15+2^r}(W)` (odd degrees, hence `0`), and the `r = 0`
  generators apply `Z_p 0 ∈ A_{N_p-1}` to `H^16`.  For `p = (0,2)` (`A_4`) and `p = (0,3)`
  (`A_8`) every monomial of positive length applies a square `Sq^{2i} y^8 = C(8,i) y^{8+i} = 0`
  (or `Sq^8 y^8 = 0` mod 2) in `CPn 12` (`y^{16} = 0` as `32 > 24`), and `Sq^k a = 0`; the
  other pairs have `H^{15+N_p}(W) = 0`.
* The shear `T(a) = a + s`, `T(s) = s` on `H¹⁶(W)` is an automorphism commuting with all
  `Sq^k` (in the precise `suspCohomMap` sense: `T` fixes `im(Sq^k → H¹⁶) = ℤ s` for
  `1 ≤ k ≤ 15`, every positive square kills `s` in `CPn 12` by Lucas, and every positive
  square kills all of `H¹⁶(W)`).

Let `σ` be `σ₀` twisted at `(W, 16)` by `T`.  Then for every `p`:

1. naturality on `W` (with `indet_W = 0`) and `indet_{S^16} = 0` gives `Φ_p^W(a) = 0`;
2. naturality along `i : CPn 12 → CP^∞`, `inr : CPn 12 → W` and `indet = 0` gives
   `Φ_p^W(s) = ε_p · y^{12}_W`, where `ε_p ∈ ℤ₂` is defined by
   `Φ_p^{CP^∞}(y^8) = ε_p y^{12}` (`H^{24}(CP^∞) = ℤ₂ y^{12}`);
3. stability at `m = 16` on `W` (output index `15 + N_p ≠ 16`, so untwisted) and additivity
   give `Φ_p^{ΣW}(σ₀ a) = ε_p · σ₀(y^{12}_W)`;
4. naturality of `Φ_p` along `Σr : ΣW → ΣS^16` (`r` the retraction collapsing `CPn 12`) and
   naturality of `σ₀` along `r` give `Φ_p^{ΣW}(σ₀ a) = (Σr)^*(Φ_p^{ΣS^16}(σ₀ gen)) = 0`,
   because `H^{25}(ΣS^16) ≅ H^{24}(S^16) = 0`.

Hence `ε_p σ₀(y^{12}_W) = 0` for every `p`, and since `y^{12}_W ≠ 0` and `σ₀` is injective,
`ε_p = 0` for every `p`.  Therefore on the `ℂP^∞` model
`linSum(y^8) = Σ_p a_p · Φ_p(y^8) = (Σ_p a_p ε_p) · y^{12} = 0 ∉ / ∈ linIndet`,
contradicting the non-vanishing clause (which requires `linSum(y^8) ∉ linIndet`, while
`0 ∈ linIndet` always).

### Consequence for the reduction

* The non-vanishing clause of the parent does **not** need `StandardCycles`,
  `MilnorNormalized` or `CPValue`: the sheared `σ` forces *every* secondary operation
  associated with any minimal cycle of degree `pairDeg p` (`p ∈ PairIdx 3`) to vanish on
  `y^8 ∈ H^{16}(ℂP^∞)`.  So the parent is not merely "unproved", it is refutable by the same
  sheared `σ` that refutes `M10L_SECOPS_SYS`.
* Formalizing this in Lean requires (a) the disjoint-union cohomology splitting for
  `Sum A B` (not yet in the mainline), (b) `CPn 12` `Sq`-vanishing computations
  (`cpn_high_subsingleton`, `cpn_even_finrank`, Lucas), and (c) naturality of a canonical
  suspension isomorphism with respect to suspended maps `Σr`.  The mainline `suspCohomMap`
  (`Impl.SteenrodSquares.Adem` / `Impl.SecondaryOps.SuspensionV2Eq`) exposes no naturality
  lemma and its components (`suspEqProj`, …) are `private`, so (c) cannot be obtained from the
  current public API without re-developing the construction.  This is why the present session
  reports the card as `INVALID_STATEMENT` rather than machine-refuting the parent.

## 6. Addendum (session `477c93ef`, holding `M10L_SECOPS` after the second rollback)

A refinement of §5: the parent refutation does **not** in fact need the (unproved,
private) naturality of the canonical suspension isomorphism `suspCohomMap`.  The
suspension structure `σ` can be chosen directly so that the needed class relation holds
by construction.

Let `W := Sphere 16 ⊔ CPn 12`, let `gen ∈ H^16(S^16; ℤ₂)` be a nonzero class,
`a := inl^* gen`, `s := inr^* y₁₂^8` (with `y₁₂ = i^* y` for `i = cpToInf 12`), let
`r : W → S^16` be the retraction (`r ∘ inl = id`, `r` constant on `CPn 12`), and let
`σ₀` be the canonical suspension structure (`suspCohomMap`).  Put

* `u := (Σr)^*(σ₀^{S^16} gen) ∈ H^17(ΣW)`, which is nonzero because
  `(Σinl)^* u = σ₀^{S^16} gen ≠ 0`;
* `ν := σ₀^W(s) = Sq^2(σ₀^W(inr^* y₁₂^7))` (using `suspCohomMap_sq`).

Then `(Σinl)^*(ν) = Sq^2((Σinl)^*(σ₀^W(inr^* y₁₂^7))) = 0`, because
`H^15(ΣS^16) ≅ H^14(S^16) = 0`; while `(Σinl)^*(u) ≠ 0`.  Since
`dim H^17(ΣW) = dim H^16(W) = 2` and `dim H^17(ΣS^16) = dim H^16(S^16) = 1`, the map
`(Σinl)^*` is surjective (`(Σinl)^* ∘ (Σr)^* = id`) with one-dimensional kernel, so
`(u, ν)` is a basis of `H^17(ΣW)`.

In `CPn 12`, `y₁₂^16 = 0`, hence every positive-degree square kills `H^16(W)` and, by
`suspCohomMap_sq`, also `H^17(ΣW)`.  Therefore the square-compatibility axiom
`SuspensionProps.susp_sq` forces `σ.susp 16 (s) = Sq^2(σ₀(y₁₂^7)) = ν` but imposes no
upper constraint on `σ.susp 16 (a)`.  Define `σ := σ₀` away from `(W, 16)` and

* `σ.susp 16 (a) := u + ν`,
* `σ.susp 16 (s) := ν`.

This is a linear isomorphism (as `{u + ν, ν}` is a basis) and satisfies
`SuspensionProps S σ` (the remaining constraints are the ones already verified for
`σ₀`; for `n ≤ 15, n + k = 16`, `im(Sq^k) ⊆ 𝔽₂·s` and `σ.susp 16 (s) = ν = σ₀(s)`).

Now let `sys` and a `k = 3` witness be given, and let `Φ_p = sys.op (Z p) …`.  Then:

1. `indet^W(16) = 0` and `indet^{CPn 12}(16) = 0` (odd degrees vanish; `z 0 ∈ A_d`,
   `d = pairDeg p - 1 ≤ 15`, kills `y^8` because the only non-vanishing square on `y^8`
   in `CP^∞` is `Sq^16 y^8 = y^16`, which is `0` in `CPn 12`), and
   `indet^{ΣW}(17) = 0` (`H^{15+2^r}(W) = 0` for all `r`).
2. Naturality along `inl`, `inr`, `cpToInf 12` gives `Φ_p^W(a) = 0` and
   `Φ_p^W(s) = inr^*(Φ_p^{CP^∞}(y^8))` (the latter vanishes for all pairs except
   `(0,2)` and `(0,3)`, where it is `ε_p · inr^*(y^{10})`, `ε_p · inr^*(y^{12})`).
3. Stability at `m = 16` on `W` for the class `a` gives
   `Φ_p^{ΣW}(u + ν) = Φ_p^{ΣW}(σ.susp 16 a) = σ₀(Φ_p^W(a)) = 0`.
   Naturality along `Σr` gives `Φ_p^{ΣW}(u) = 0` (because
   `H^{16+N_p}(ΣS^16) ≅ H^{15+N_p}(S^16) = 0`), hence by additivity
   `Φ_p^{ΣW}(ν) = 0`.
4. Stability at `m = 16` on `s` gives `σ₀(Φ_p^W(s)) = Φ_p^{ΣW}(σ.susp 16 s) = Φ_p^{ΣW}(ν) = 0`,
   hence `Φ_p^W(s) = 0` and `ε_p = 0`.

Thus `linSum(y^8) = 0 ∈ linIndet` on the `ℂP^∞` model, contradicting the non-vanishing
clause.  So `SecOpsLinearityAndEvalStatement` is false with the current interface.

The only remaining formalization cost for a machine refutation is the disjoint-union
cohomology splitting `H^n(A ⊔ B) ≅ H^n(A) ⊕ H^n(B)` (with its naturality along
`inl, inr, r`), the `CPn 12` square vanishings (mostly available in
`Impl.ProjectiveSpaces.CPInf`), the Steenrod-algebra vanishing on `y^8` for degrees
`≤ 15`, and the construction of `σ` (including the transport at `W`).  None of the
disjoint-union material exists in the mainline, so this still exceeds a single session
budget and remains the recommended target of a future `MAINTENANCE` fix (add naturality
of `σ.susp` to `SuspensionProps`, then re-split).
