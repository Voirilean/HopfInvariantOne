# `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_BASE` — interface gap (same obstruction as `..._POW_K3_POW`)

> Session `f79bcf77-aaf8-4409-8f10-30541e878ca0`.
> Independent machine re-verification in this session: `scratch/PowGap.lean`
> (409 lines, `vl.sh check --kind LEAN --wait` **PASSED**, job
> `411e40a0-2050-4598-a673-47304fdfb65f`, archived source
> `docs/shared/notes/m10m-sys-val-famop-exist-pow-k3-pow-gap.lean.txt`; no
> `sorry`/`admit`/`axiom`/`native_decide`).

## Target

`HopfInvariantOne.Specs.SecOpsCalcV3FamOpExistPowK3Aux.BaseExistsK3`:

```
∀ S α σ, SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
  ∃ d : StdCycle S α 3,
    ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
      BaseValue S α σ 3 (le_refl 3) d op ∧ CartanPow S α σ 3 (le_refl 3) d op
```

This is *equivalent in the mainline* to the already-ERROR card
`M10M_SYS_VAL_FAMOP_EXIST_POW_K3_POW` (`invalidStatementStreak = 3`):

* `SecOpsCalcV3FamOp.ExistenceCartan.Basic.powFormulaImply`
  (`..._POW_K3_PACK`) gives `PowFormula → BaseValue ∧ CartanPow`;
* `SecOpsCalcV3FamOp.CartanInduction.cartanInduction`
  (`M10M_SYS_VAL_FAMOP_CARTAN`) gives `BaseValue → CartanPow → PowFormula`.

So both cards demand the same unformalized Adams construction of `Φ_{0,3}` and the
same evaluation `op.val 16 (y^8) = y^{12} ≠ 0` on every model of `ℂP^∞`.

## Machine-checked obstruction facts (re-verified this session)

1. `SecOpsCalcV3Aux.zeroSecondaryOp` satisfies every field of
   `SecondaryOp S α σ z N hN J` on every cycle, but it **fails** `BaseValue` at
   `k = 3`: it forces `y^{12} = 0`, contradicting
   `ComplexProjectiveSpaceAxioms.pow_ne_zero`.
2. Any witness must satisfy `op.val 16 (y^8) = y^{12} ≠ 0` on every CP model, hence
   cannot be the zero secondary operation nor any primary operation: every
   `a ∈ A_8` annihilates `y^8` (`act_degreePiece_cupPowEven_eq_zero`).
3. For every `d : StdCycle S α 3` and every CP model,
   `indeterminacy S α d.z d.N d.hN (X := CP.space) 16 = ⊥`
   (`stdCycle_indeterminacy_bot_k3`), so the value is pinned exactly, not absorbed
   by indeterminacy.
4. The standing hypotheses are inhabited: `pairing_exists`,
   `steenrodSquaresStatement`, `steenrodActionStatement`,
   `naturalSuspensionStatement`, `projectiveSpacesStatement`, and
   `SecOpsCalcV3FamCycle.stdCycleExists` give `P, S, α, σ, CP` and
   `StdCycle S α 3` simultaneously. The target is non-vacuous.

## Why the statement is not derivable from the current `Specs`

`Specs.SecondaryOpsV2.SecondaryOp` records only additivity on `InDomain` and
naturality/stability/Peterson–Stein modulo `indeterminacy`. It omits Adams's Axiom 5
(universal-example condition, Lemma 3.6.3), and the mainline has no producer of a
non-trivial secondary operation: the only `SecondaryOp` producers are
`SecOpsCalcV3Aux.zeroSecondaryOp` and the older `Existence.zeroSecondaryOp`; there is
no `K(ℤ₂,m)`/Postnikov/universal-example space and no cochain-level `S.q` lift for an
abstract `S`. Adams 1960, §§3.6, 3.9, 4.4, 4.5 (universal examples, `Ψ(u)=u^3`,
Lemma 4.3.3, Theorem 4.5.1) are entirely absent. The natural-suspension shear
counterexample that refuted the earlier V2 statement is excluded by V3
(`SuspensionNatural`), but this does not supply the missing existence construction.

Machine refutation (`¬ BaseExistsK3`) is also unavailable in the current mainline: the
standard model satisfies the statement mathematically (Adams Theorem 4.5.1, `k = 3`),
and the coherence obstruction `A^8 B^4` on `ℂP^∞ × ℂP^4` would require the missing
Künneth computation `H^*(ℂP^∞ × ℂP^4)` and the `K(ℤ,2)` H-space multiplication
`μ^* y = A + B`. The coherence necessary condition on `ℂP^∞ × ℂP^∞` is in fact
satisfied by the `z_0` component of all 32 standard cycles at `k = 3`
(see `m10m-sys-val-famop-exist-pow-k3-transfer-gap.md`), so no cheap product-space
refutation exists either.

## Conclusion

The card carries the same `INVALID_STATEMENT` / missing-interface defect already
confirmed three times on its sibling `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_POW` (and on the
whole `M10M_SYS_VAL_*` subtree). Repair requires a maintenance card adding Adams's
Axiom 5 / universal-example infrastructure (or restating the target conditionally on
the particular operation). Per the protocol, agents must not create such a maintenance
card on their own.
