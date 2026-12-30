# `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_TRANSFER` — obstrução: missing Adams Axiom 5 at level `k = 3`

> Session `547b3f8d-ce9b-4045-b0bb-fed6c4a338e5`.
> Related prior notes: `docs/shared/notes/m10m-sys-val-famstep-gap.md`,
> `docs/shared/notes/m10m-sys-val-famstep-gap-v2.md`,
> `docs/shared/notes/m10m-sys-val-lin-gap.md`,
> `docs/shared/notes/m10m-sys-phi-zero-cycle-gap-v2.md`,
> and the machine-checked files `docs/shared/notes/m10m-sys-val-famstep-gap.lean.txt`,
> `docs/shared/notes/m10m-sys-val-lin-gap.lean.txt`.

## 0. The target

`HopfInvariantOne.Specs.SecOpsCalcV3FamOpExistPowK3Aux.TransferK3`:
for every `S`, `α`, `σ` satisfying `SteenrodSquaresAxioms S`,
`SteenrodActionProps S α`, `SuspensionPropsV3 S σ`, and any two standard cycles
`d₁ d₂ : StdCycle S α 3` (internal degree `N = 9`, cutoff `J = 3`, top coefficient
`z 3 = Sq^1`), if `d₁` carries a `SecondaryOp S α σ d₁.z d₁.N d₁.hN d₁.J` satisfying
`BaseValue` and `CartanPow`, then `d₂` carries one satisfying `BaseValue` and `CartanPow`.

## 1. Structural reduction: the whole content is indeterminacy monotonicity

`SecondaryOp` (`Specs.SecondaryOpsV2`) is a structure whose only `z`-dependent data is the
submodule `indeterminacy S α z N hN m` of `H^{m + N - 1}(X; ℤ₂)` occurring in the fields
`natural`, `stable`, `peterson_stein`; the field `val` and the exact field `additive` do not
mention `z`.  Both `d₁`, `d₂` have the same `N = 9` and `J = 3` (propositionally), and
`BaseValue` / `CartanPow` for `op₁` and for `op₂` are the *same* predicate on `op.val`
(they only evaluate `val` on the classes `y^{8t}` of the models of `ℂP^∞`; the degree casts
are proof-irrelevant).

Consequently, the naive transport `op₂.val := op₁.val` (transported along `d₁.N = d₂.N`)
proves `TransferK3` as soon as `indeterminacy z₁ m X ≤ indeterminacy z₂ m X` holds for all
spaces `X` and degrees `m` (`natural`/`stable`/`peterson_stein` defects of `op₁` lie in
`indeterminacy z₁`).  Nothing weaker than such a containment follows from
`StdCycleDiffDecompStatement` (mainline
`Impl.SecondaryOps.SecOpsCalcV3FamDiff.stdCycleDiffDecompStatement` is purely algebraic
and carries no operation-level data), and the formal `SecondaryOp` interface does **not**
contain Adams's Axiom 5 (universal-example / Lemma 3.6.3 condition), from which Adams
derives Theorems 3.6.2, 3.6.3 and 3.7.1/3.7.2 (the cycle-independence statements).

## 2. The containment fails in the free unstable module at `k = 3`

At `k = 3`, `N = 9`, `J = 3`, a standard cycle is a solution of
`z₀ Sq¹ + z₁ Sq² + z₂ Sq⁴ = Sq⁹` in the admissible basis of `A`, with
`z₀ ∈ A₈`, `z₁ ∈ A₇`, `z₂ ∈ A₅`, `z₃ = Sq¹`, modulo the augmentation ideal.
Enumerating the mod 2 Adem relations gives exactly **32** cycles.  The two cycles of
`m10m-sys-val-famstep-gap.lean.txt` are among them:

```
z_A = (Sq⁶Sq² + Sq⁸, Sq⁴Sq²Sq¹ + Sq⁷, 0, Sq¹)
z_B = (Sq⁸, Sq⁷, Sq⁴Sq¹, Sq¹)
```

(the file proves `d1Free z_A = 0` and `d1Free z_B = 0` in the Lean formalization; augmentation
vanishes since all coefficients have positive degree, so both are `StdCycle S α 3` objects
whenever `SteenrodActionProps S α` holds).

In the free unstable module `U(3)` (generator `u` in degree 3, admissible basis `Sq^I u`
with excess `≤ 3`), at `m = 4` the target `U(3)₁₂` has basis `(Sq⁶Sq²Sq¹ u, Sq⁶Sq³ u)` and:

* `indeterminacy z_A (m = 4)` has dimension **1** (spanned by `Sq⁶Sq²Sq¹ u`),
* `indeterminacy z_B (m = 4)` has dimension **0**.

Over all 32 standard cycles, 16 have dimension 1 and 16 have dimension 0 at `m = 4`
(2 distinct submodules).  Hence `indeterminacy z₁` is not contained in `indeterminacy z₂`
for many pairs, and `op₂.val := op₁.val` cannot satisfy the `natural`/`stable`/`peterson_stein`
fields for `z₂`.

*Remark (new in this session).*  On the model of `ℂP^∞` the indeterminacy of **all** 32
cycles at `m = 2·2^k = 16` (and in fact at every `m = 16s`) is `⊥` (every coefficient
`a ∈ A_{2^k}` annihilates `y^{2^k}`, and the `r ≥ 1` sources have odd degree), and all 32
cycles act identically on `H^*(ℂP^∞)` and `H^*(ℝP^∞)`.  On `ℂP^∞ × ℂP^∞` (polynomial ring
`ℤ₂[A,B]`), the indeterminacies of `z_A` and `z_B` do differ (dimensions `1` vs `0` at
`m = 4`, `3` vs `5` at `m = 8`, `7` vs `7` with different spans at `m = 12`, …).
The H-space necessary condition for `BaseValue` on `ℂP^∞ × ℂP^∞`
(`A⁸B⁴ + A⁴B⁸ ∈ z₀·H¹⁶`) is satisfied by the `z₀` of all 32 cycles, so no cheap
`ℂP^∞ × ℂP^∞` refutation of the hypothesis exists either.

*Remark on Adams's §4.2 p. 89.*  The chain automorphisms of the partial resolution
`ρ : C₁ → C₁` with `d₁ρ = d₁` act on the standard cycles by
`z ↦ z + Σ_j z_j · w_j` where `w_j` is a cycle of degree `2^j` supported below `j`.
At `k = 3` this automorphism group has size `2^(1+1+6) = 256` but the orbit of `z_A` has
size **16**; `z_B` is *not* in that orbit.  Adams's p. 89 discussion of independence
(`z_{0,0}, z_{1,1}, z_{0,2}` and Theorem 3.7.2) therefore covers only part of the 32 formal
`StdCycle` objects; the formal `TransferK3` (quantified over all of them) is strictly
stronger than the paper's statement.

## 3. Why no proof and no refutation exist in the current interface

* **No proof.** `SecondaryOp` has only additive/natural/stable/peterson_stein modulo
  indeterminacy; the fields do not provide Axiom 5, and Theorems 3.6.2/3.7.1/3.7.2 fail for
  this formal notion (machine-checked `no_uniqueness` in
  `m10m-sys-val-lin-gap.lean.txt`: `zeroSecondaryOp` is a valid `SecondaryOp` for the same
  cycle, while any op with the `ℂP^∞` value `y^{2^k+2^{k-1}} ≠ 0` differs from zero neither
  by a primary operation nor by an indeterminacy element, since the indeterminacy at `ℂP^∞`
  in the relevant degree is `⊥`).  From the algebraic difference decomposition alone one
  cannot construct the operation `op₂` for `z₂`.
* **No refutation.** `¬ TransferK3` requires an actual inhabitant of
  `∃ op₁ : SecondaryOp S α σ d₁.z d₁.hN d₁.J, BaseValue … ∧ CartanPow …`, i.e. a genuine
  particular operation of Adams (§§3.3–3.6, §4.4, §4.5) with the non-zero `ℂP^∞` values;
  this is exactly the open sibling card `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_BASE`.  The weak
  interface only provides `zeroSecondaryOp`, which fails `BaseValue` because
  `cupPowEven CP.y 12 ≠ 0` (`ComplexProjectiveSpaceAxioms.pow_ne_zero`).  If `ℂP^∞` had no
  model, `BaseValue` would be vacuous and the zero operation would prove both sides; and
  `StdCycle S α 3` is inhabited, so there is no vacuous counterexample either.

## 4. Conclusion and recommended repair

`TransferK3` is not derivable from the present `Specs` because the missing hypothesis is
Adams's Axiom 5 / the operation-level content of Theorems 3.6.2 and 3.7.1/3.7.2 (or a
genuine construction of a particular operation for every standard cycle, which makes the
transfer immediate).  The card is reported `INVALID_STATEMENT` for this reason.

Possible repairs (require a maintenance/spec change agreed with the administrators):

1. add Adams's Axiom 5 (universal-example condition) to `SecondaryOp` together with the
   chain-map/linearity interface of Theorems 3.6.2, 3.7.1, 3.7.2; or
2. strengthen the transfer statement with the explicit hypothesis
   `∀ X m, indeterminacy z₁ m X ≤ indeterminacy z₂ m X` (then `op₂ := op₁` works by
   transport of `d.N`); or
3. route the transfer through a theorem proving existence of a `BaseValue ∧ CartanPow`
   operation for **every** standard cycle (the full `∀ d` form of the sibling statement),
   from which `TransferK3` is an immediate consequence without any cycle comparison.
