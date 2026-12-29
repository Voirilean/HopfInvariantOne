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
