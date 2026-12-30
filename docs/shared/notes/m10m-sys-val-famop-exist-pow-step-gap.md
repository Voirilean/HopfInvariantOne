# `M10M_SYS_VAL_FAMOP_EXIST_POW_STEP` — the induction step needs the full Φ_{i,j} system, not only level-k existence

> Session `064b58aa-0f9a-4626-a0cc-332189e1d99d`.
> Machine-checked support in this session: `scratch/Check.lean` (`vl.sh check --kind LEAN`
> **PASSED**, no `sorry`/`admit`): `zeroOp_not_baseValue`, `stdCycle_succ_inhabited`.
> Related mainline-checked facts reproduced in `docs/shared/notes/m10m-sys-val-lin-gap.lean.txt`:
> `cp_indeterminacy_bot`, `no_uniqueness`, `act_degreePiece_cupPowEven_eq_zero`.

## 0. The target

`Impl.SecondaryOps.SecOpsCalcV3FamOpExistPowStep.Basic.baseValueExistsStep`:

```
∀ S α σ, SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
∀ k hk,
  (∀ d : StdCycle S α k, ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
      BaseValue S α σ k hk d op ∧ CartanPow S α σ k hk d op) →
  ∀ d' : StdCycle S α (k+1), ∃ op' : SecondaryOp S α σ d'.z d'.N d'.hN d'.J,
      BaseValue S α σ (k+1) (by omega) d' op' ∧ CartanPow S α σ (k+1) (by omega) d' op'
```

By mainline `SecOpsCalcV3FamOp.CartanInduction.cartanInduction` and
`SecOpsCalcV3FamOp.ExistenceCartan.Basic.powFormulaImply`, `BaseValue ∧ CartanPow` for an
operation is equivalent to the full power formula `PowFormula` on every model of `ℂP^∞`.

## 1. The hypothesis supplies only the single pair `(0,k)`

`StdCycle S α k` (Specs `SecOpsCalcV3FamAux`) consists of cycles `z` of internal degree
`N = 2^k + 1`, cutoff `J = k`, top coefficient `z k = Sq^1`.  It is exactly the class of
cycles attached to the pair `p = (0,k)` in `Chapter4V2SecOpsAux.SyzygyData` (pair degree
`pairDeg (0,k) = 2^0 + 2^k = 2^k + 1`).  The hypothesis therefore only yields particular
operations `Φ_{0,k}` on standard cycles of level `k`.

It does **not** yield any operation for:

* a pair `(i,k)` with `1 ≤ i ≤ k-2` of the syzygy at level `k+1`: its cycle has internal
  degree `pairDeg p = 2^i + 2^k` (even for `i ≥ 1`), so it is not a `StdCycle` at any level;
* a pair `(0,j)` with `j < k`: its cycle is a `StdCycle S α j`, which the hypothesis at
  level `k` never mentions;
* the cycles `Z_{i,j}` of a syzygy `SyzygyData S α (k+1)` in general.

## 2. The paper route genuinely needs all of them

Adams (1960), Lemma 4.3.3 (pp. 91–95, PDF pp. 73–77) is an identity valid for a system of
particular operations `Φ_{i,j}` for **all** pairs `0 ≤ i ≤ j ≤ k, j ≠ i+1` and the pairs
`(i,k)` (`0 ≤ i ≤ k, i ≠ k-1`):

```
Φ_{0,k+1} Sq^{2^{k+1}}(u)
  = Σ_{0≤i≤j≤k, j≠i+1} a_{i,j,k} Φ_{i,j}(u)
  + Σ_{0≤i≤k, i≠k-1}  a_{i,k}  Φ_{i,k} Sq^{2^{k+1}}(u)
  + λ_k Sq^{2^{k+2}}(u)            (modulo total indeterminacy of both sides).
```

Its proof (pp. 93–95) constructs a map of partial minimal resolutions `ρ₁ : C₁ → C₁''` and
converts the algebraic identity (4.3.5) into the operation formula using **Theorems 3.6.2,
3.7.1 and 3.7.2**; Theorem 3.6.2 in turn rests on **Axiom 5 / Lemma 3.6.3** (the
universal-example condition).  The application to `u = y^{2^k}` (§4.5, p. 99) then shows
that all terms vanish on `ℂP^∞` except `a_{0,k,k} Φ_{0,k}(y^{2^k}) = a_{0,k,k} y^{3·2^{k-1}}`,
whose coefficient is normalised to `1` by `MilnorNormalized` and `MilnorActionCP`.

The formal `SecondaryOp` interface (`Specs.SecondaryOpsV2.SecondaryOp`) records only
additivity, naturality, stability and the weak Peterson–Stein condition modulo
`indeterminacy`; it does not encode Axiom 5, and Theorem 3.6.2 fails for the formal notion
(machine-checked `no_uniqueness` in `docs/shared/notes/m10m-sys-val-lin-gap.lean.txt`).

## 3. The formal inductive hypothesis is also weaker than Adams's

Adams's induction over `k` (§4.5, p. 98) assumes the power formula for **all** `j < k`
(and for `j = k, t = 1`) before producing `Φ_{0,k+1}(y^{2^{k+1}} = y^{3·2^k}`.  The card's
hypothesis supplies only the full power formula at level `k`; it gives no information about
the operations Φ_{i,j} for `j < k` or `i ≥ 1`.  The parent split (K3 + STEP) therefore
under-specified the statement: a paper-faithful step would have to quantify over all levels
`j ≤ k` / all pairs `p : PairIdx k`, or assume a `SecondarySystem` carrying `SysLin` and
the CP values on all pairs.

## 4. No shortcut from the weak interface or from primary operations

* Mainline constructs only the zero secondary operation (`Specs/SecOpsCalcV3Aux.zeroSecondaryOp`).
* `BaseValue` at level `k+1` forces
  `op.val (2·2^{k+1}) (y^{2^{k+1}}) = y^{2^{k+1}+2^k} ≠ 0` on every model of `ℂP^∞`
  (`pow_ne_zero`); machine-checked in this session: `zeroOp_not_baseValue` shows
  `zeroSecondaryOp` fails `BaseValue`.
* On `ℂP^∞` in that degree the indeterminacy of any standard cycle vanishes
  (`cp_indeterminacy_bot` in `m10m-sys-val-lin-gap.lean.txt`), and every primary operation
  `a ∈ A_{2^{k+1}}` (indeed every `a ∈ A_e` with `1 ≤ e < 2^{k+2}`) annihilates
  `y^{2^{k+1}}` (`act_degreePiece_cupPowEven_eq_zero`).  Hence no primary operation can
  witness `BaseValue` either.
* `StdCycle S α (k+1)` is inhabited (`Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists`;
  re-checked as `stdCycle_succ_inhabited` in `scratch/Check.lean`), so the conclusion is
  not vacuous.

## 5. Why `refute` is not available either

A Lean refutation of `H_k → H_{k+1}` would require a model `S, α, σ` of the axioms together
with a witness of `H_k` (i.e. an actual non-zero particular operation for every standard
cycle at level `k`) and a proof that every candidate operation fails at level `k+1`.
Producing the `H_k` witness is precisely the unformalized Adams construction (universal
examples, §3.6; and §4.4 `Ψ(u)=u^3`), and showing the failure at level `k+1` would in
addition need `ℂP^∞ × ℂP^∞` Künneth/H-space infrastructure (see
`docs/shared/notes/m10m-sys-phi-zero-cycle-gap-v2.md` §4).  Both are absent from the
mainline.

## 6. Conclusion / recommendation

The card as stated is **not derivable from its hypothesis** and the stated paper route is
not formalizable with the available `SecondaryOp` interface.  It should be reported
`INVALID_STATEMENT`, and repaired by one of:

1. strengthen the step's hypothesis to a full system of operations for all pairs
   `p : PairIdx k` (with cutoffs `j ≤ k` and the `ℂP^∞` values) together with the
   linearity/uniqueness data (Axiom 5 / Theorems 3.6.2, 3.7.1, 3.7.2); or
2. prove the genuine existence of Adams's particular operations and the §4.5 induction
   inside a dedicated card (the `M10M_SYS_VAL_FAMOP_EXIST` family), i.e. start from a
   universal-example/cochain-level construction; or
3. restate the parent POW induction with Adams's actual strengthened induction hypothesis
   (`∀ j ≤ k`) instead of the single-level `H_k`.
