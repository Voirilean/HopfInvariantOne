# `M10M_SYS_VAL_FAMOP_EXIST_POW` — the general-`k` existence half of Adams Theorem 4.5.1 is not derivable from the formal `SecondaryOp` interface

> Session `d214cc4c-2f57-49a5-91f1-e15528814d3a` (2nd `INVALID_STATEMENT` report on this card;
> `invalidStatementStreak` 1 → 2, threshold 3).
> Machine-checked support code: `docs/shared/notes/m10m-sys-val-famop-exist-pow-gap.lean.txt`
> (this session's `scratch/Check.lean`; `vl.sh check --kind LEAN --wait` **PASSED**,
> job `40b6050e-82d3-42b7-a293-3c4b250bc8a0`, no `sorry`/`admit`/`axiom`/`native_decide`).
> Prior records: `m10m-sys-val-famop-exist-pow-k3-pow-gap.md`,
> `m10m-sys-val-famop-exist-pow-k3-pow-coherence.md`, `...-k3-transfer-gap.md`,
> `...-pow-step-gap.md`, `m10m-sys-val-lin-gap.md`, `m10m-sys-phi-zero-cycle-gap-v2.md`.

## 0. The locked target

`src/Targets/M10M_SYS_VAL_FAMOP_EXIST_POW.lean`:

```
∀ S α σ, SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
  ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
    ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J, PowFormula S α σ k hk d op
```

with (Adams 1960, Theorem 4.5.1, `i = 0`, `N = 2^k + 1`, `J = k`, `z k = Sq¹`): on every model
`CP` of `ℂP^∞` (`ComplexProjectiveSpaceAxioms S CP`) and every `t ≥ 1`

* `PowFormula`: `op.val (2 * (2^k * t)) (y^{2^k t}) = (t : ZMod 2) • y^{2^k t + 2^{k-1}}`.

Note the two differences with the already-errored `k = 3` child card
(`M10M_SYS_VAL_FAMOP_EXIST_POW_K3_POW`, 3 strikes → `ERROR`): here `k ≥ 3` is arbitrary and the
statement is required for **every** standard cycle `d : StdCycle S α k`.  This note records
that the same obstruction holds uniformly in `k` and for every `d`.

## 1. Machine-checked facts of this session (namespace `ExistPowGap`, `scratch/Check.lean`)

1. `Target` (the target, verbatim) and `target_iff_existenceStatement`:

   ```
   Target ↔ ExistenceStatement
   ```

   using the two completed mainline theorems
   `Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceCartan.Basic.powFormulaImply`
   (`PowFormula → BaseValue ∧ CartanPow`, card `..._EXIST_CARTAN`) and
   `Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction.cartanInduction`
   (`BaseValue ∧ CartanPow → PowFormula`).  So this card is *exactly* Adams's §4.5 existence
   statement for `Φ_{0,k}` — the value computation of Theorem 4.5.1 — and nothing weaker.
2. `zeroSecondaryOp_not_baseValue`, `zeroSecondaryOp_not_powFormula` (for every `k ≥ 3` and
   every `d : StdCycle S α k`): the zero operation
   `SecOpsCalcV3Aux.zeroSecondaryOp` — which satisfies every field of the
   `Specs.SecondaryOpsV2.SecondaryOp` interface on every cycle — **fails** `BaseValue` and
   hence `PowFormula`: it would force `y^{2^k + 2^{k-1}} = 0` on every model of `ℂP^∞`,
   contradicting `ComplexProjectiveSpaceAxioms.pow_ne_zero`.
3. `powFormula_val_ne_zero`, `powFormula_op_ne_zeroOp`: any witness satisfies
   `op.val (2 * 2^k) (y^{2^k}) = y^{2^k + 2^{k-1}} ≠ 0` on every model of `ℂP^∞`, hence differs
   from `zeroSecondaryOp`.
4. `cp_indeterminacy_bot`, `stdCycle_indeterminacy_bot` (every `k`, every `d`): for a cycle of
   internal degree `2^k + 1` the indeterminacy on `ℂP^∞` in degree `2 * 2^k` is `⊥`
   (Adams 1960, p. 98; `r ≥ 1` terms come from odd-degree groups, `r = 0` term is
   `(z 0) · H^{2·2^k}` which vanishes by item 5).  So the demanded value is pinned exactly.
5. `act_degreePiece_cupPowEven_eq_zero` (Adams 1960, p. 98) and the corollary
   `act_degree_two_pow_cupPowEven_eq_zero`: every homogeneous `b ∈ A_e` with
   `1 ≤ e < 2^{k+1}` annihilates `y^{2^k}`; in particular **every primary operation
   `b ∈ A_{2^k}` — the degree of the required value — annihilates `y^{2^k}`**.  Hence no
   primary operation and no indeterminacy can produce `y^{2^k} ↦ y^{2^k + 2^{k-1}}`.
6. `stdCycle_inhabited` (mainline `SecOpsCalcV3FamCycle.stdCycleExists`, all `k ≥ 3`) and
   `hypotheses_inhabited` (`MilnorPairingProps`, `SteenrodSquaresAxioms`,
   `SteenrodActionProps`, `SuspensionPropsV3`, `ComplexProjectiveSpaceAxioms` all coexist, via
   mainline `pairing_exists`, `steenrodSquaresStatement`, `steenrodActionStatement`,
   `naturalSuspensionStatement`, `projectiveSpacesStatement`): the target is **not** vacuous.

## 2. Mainline inventory (what could possibly produce the operation)

* The only `SecondaryOp` producers in the whole project are
  `Specs.SecOpsCalcV3Aux.zeroSecondaryOp` (interface `SecondaryOpsV2`, `σ`-dependent) and
  `Impl.SecondaryOps.Existence.zeroSecondaryOp` (older `SecondaryOpsBundles` interface);
  `Impl.SecondaryOps.Existence.secondaryExistence` is literally
  `fun z N hN _hz _hrel => ⟨zeroSecondaryOp S α z N hN⟩`.
* `Specs.SecOpsCalcV3Aux.assembleSystem` builds a `SecondarySystem` **from** a `PhiFamily`,
  i.e. only once the family of particular operations `Φ_{0,k}` (the conclusion of this card's
  cluster) is already given; `PhiStatement` / `SecOpsCalcNaturalStatement` are exactly the
  unproved contracts of the blocked cards `M10M_SYS*`.
* There is no universal-example space (`K(ℤ/2, m)`, Postnikov tower, Brown representability),
  no Adams Axiom 5 / Lemma 3.6.3, no Theorems 3.6.2 / 3.7.1 / 3.7.2 / 4.4.1 / Lemma 4.3.3, and
  the `SteenrodSquareOperations` interface is cohomology-level, so Adams's §3.6 cochain /
  universal-example construction of `Φ_{0,k}` cannot even be stated for an abstract `S`.
* Since `Zero` satisfies the interface and `Target` forces a nonzero, exactly pinned value
  (items 2–5), the target needs a **genuine construction of Adams's particular operation
  `Φ_{0,k}`**; nothing in the mainline supplies one.

## 3. Why `refute` is not available either

`¬ Target` would require exhibiting `S, α, σ` satisfying the standing axioms and then showing
that **no** `d : StdCycle S α k` and **no** `op` satisfies `PowFormula`.  Mathematically the
conclusion holds in the standard model (Adams 1960, Theorem 4.5.1), and the mainline's only
models of the axioms come from its own existence theorems (`steenrodSquaresStatement` etc.),
i.e. models in which the theorem is true.  The only conceivable formal refutation would go
through the naturality coherence obstruction recorded in
`m10m-sys-val-famop-exist-pow-k3-pow-coherence.md` §2 (for `k = 3`, `X = ℂP^∞ × ℂP⁴`,
`f^* y = A`, `g^* y = A + B`: `f^*(y^8) = g^*(y^8) = A^8` forces
`A^8 B^4 = f^*(y^{12}) - g^*(y^{12}) ∈ indeterminacy_{16}(X) = (z 0)·H^{16}(X)`), which
requires both `H^*(ℂP^∞ × ℂP⁴; ℤ₂) ≅ ℤ₂[A,B]/(B^5)` (Künneth) and the `K(ℤ,2)` H-space
multiplication `μ^* y = A + B` on the mainline's `ℂP^∞` model — neither exists in the mainline.
So neither a proof nor a machine refutation is within reach of the current `Specs`.

## 4. Conclusion and recommended repair (needs a maintenance card, which agents may not create)

The statement is **true mathematically** (Adams 1960, Theorem 4.5.1) but **not derivable from
the formal `Specs` as they stand**: the `SecondaryOp` interface is so weak that the zero
operation satisfies it on every cycle, while the target demands a nonzero value pinned exactly
by a trivial indeterminacy, and no mainline producer can supply it.  Repair options:

1. extend `Specs.SecondaryOpsV2.SecondaryOp` with Adams's Axiom 5 (universal-example
   condition of Lemma 3.6.3) together with an existence theorem for universal examples, so
   that Theorems 3.6.2 / 3.7.1 / 4.3.3 become available;
2. restate this target **conditionally** on the particular operation (as the completed sibling
   cards `..._EXIST_CARTAN`, `..._CARTAN`, `..._EVAL`, `..._POW_K3_PACK` already do), so that
   the §4.5 value computation becomes an implication;
3. provide `ℂP^∞ × ℂP^∞` cohomology (Künneth) and the `K(ℤ,2)` H-space structure, which would
   decide the coherence obstruction of §3 one way or the other.
