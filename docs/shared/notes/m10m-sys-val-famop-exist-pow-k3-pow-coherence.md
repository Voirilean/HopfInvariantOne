# `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_POW` — second independent confirmation of `INVALID_STATEMENT`, with the naturality coherence obstruction machine-checked

> Session `c1e7f7da-3e3e-4882-a3a9-cb8423cf5c84` (2nd `INVALID_STATEMENT` strike on this card,
> `invalidStatementStreak` 1 → 2; threshold 3).
> Machine-checked support code: `docs/shared/notes/m10m-sys-val-famop-exist-pow-k3-pow-coherence.lean.txt`
> (`scratch/Coherence.lean` of this session, `vl.sh check --kind LEAN` **PASSED**, no
> `sorry`/`admit`/`axiom`/`native_decide`).  Re-verified in this session:
> `docs/shared/notes/m10m-sys-val-famop-exist-pow-k3-pow-gap.lean.txt` (PASSED again, current
> mainline head `headLeanRevisionSeq = 289`).
> Prior record: `docs/shared/notes/m10m-sys-val-famop-exist-pow-k3-pow-gap.md`.

## 0. Target (unchanged, `src/Targets/M10M_SYS_VAL_FAMOP_EXIST_POW_K3_POW.lean`)

```
∀ S α σ, SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
  ∃ d : StdCycle S α 3, ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
    PowFormula S α σ 3 (le_refl 3) d op
```

i.e. Adams 1960, Theorem 4.5.1 at `k = 3` (`N = 9`, `J = 3`, `z 3 = Sq^1`):
`op.val (2·8t) (y^{8t}) = t · y^{8t+4}` on every model `CP` of `ℂP^∞` and every `t ≥ 1`.

## 1. What is re-verified in this session (all machine-checked, no axioms)

* `PowK3Gap.*` (`...-gap.lean.txt`, replayed and PASSED): the zero secondary operation
  `SecOpsCalcV3Aux.zeroSecondaryOp` satisfies every field of `Specs.SecondaryOpsV2.SecondaryOp`
  on every cycle yet **fails** `BaseValue`/`PowFormula` at `k = 3` (it would force `y^{12} = 0`,
  contradicting `ComplexProjectiveSpaceAxioms.pow_ne_zero`); any witness must satisfy
  `op.val 16 (y^8) = y^{12} ≠ 0`; every primary operation `a ∈ A_8` annihilates `y^8`
  (`act_degreePiece_cupPowEven_eq_zero`, Adams p. 98); the indeterminacy of *every* standard
  cycle on `ℂP^∞` in degree `16` is `⊥` (`stdCycle_indeterminacy_bot_k3`); and the standing
  hypotheses are inhabited (`hypotheses_inhabited`), so the target is neither vacuous nor
  satisfiable by the inhabitants the mainline provides.
* Search of the mainline (`vl.sh search`): the **only** producer of a `SecondaryOp` in the
  whole project is `Specs.SecOpsCalcV3Aux.zeroSecondaryOp`
  (plus `Impl.SecondaryOps.Existence.zeroSecondaryOp` for the older `SecondaryOpsBundles`
  interface).  `secondaryExistence` in mainline is literally
  `fun z N hN _hz _hrel => ⟨zeroSecondaryOp S α z N hN⟩`.  There is no universal-example
  `K(ℤ₂,m)`/Postnikov space, no Adams Axiom 5, and no cochain-level Steenrod square
  (the `SteenrodSquareOperations` interface is cohomology-level), so Adams's §3.6/§4.4/§4.5
  construction of `Φ_{0,3}` cannot be stated, let alone proved.

## 2. New in this session: the naturality coherence obstruction (`scratch/Coherence.lean`, PASSED)

`PowK3Coherence.powFormula_coherence`:

```
op : SecondaryOp S α σ d.z d.N d.hN d.J,  hCP : ComplexProjectiveSpaceAxioms S CP,
f g : C(X, CP.space),  f^*(y^8) = g^*(y^8)  (in H^{16}(X)),  PowFormula S α σ 3 _ d op
  ⟹ cohomologyCast (cast24 d) (f^*(y^{12}) - g^*(y^{12})) ∈ indeterminacy S α d.z d.N d.hN (X := X) 16
```

and the corollary `PowK3Coherence.not_exists_powFormula_of_separating_maps`: the target is
refuted as soon as one exhibits a model `CP` of `ℂP^∞`, a space `X` and maps
`f, g : C(X, CP.space)` with `f^*(y^8) = g^*(y^8)` such that
`f^*(y^{12}) - g^*(y^{12}) ∉ indeterminacy S α d.z d.N d.hN 16` for **every**
`d : StdCycle S α 3`.

Supporting lemma `PowK3Coherence.inDomain_y8`: on every `ℂP^∞` model,
`InDomain S 3 16 (y^8)` holds (`Sq^1 y^8 = Sq^2 y^8 = Sq^4 y^8 = Sq^8 y^8 = 0`, since
`C(8,1) = 8`, `C(8,2) = 28`, `C(8,4) = 70` are even), so the naturality axiom really does
apply to `u = y^8`.

**Mathematically** the separating pair exists — `X = ℂP^∞ × ℂP^4`, `f = pr₁`,
`g = μ ∘ (id × i)` with `μ : ℂP^∞ × ℂP^∞ → ℂP^∞` the `K(ℤ,2)` multiplication
(`μ^* y = A + B`, `i : ℂP^4 ↪ ℂP^∞`).  Then `f^* y = A`, `g^* y = A + B`, `B^5 = 0`, so

* `f^*(y^8) = A^8 = A^8 + B^8 = (A+B)^8 = g^*(y^8)` (Frobenius in characteristic 2),
* `f^*(y^{12}) - g^*(y^{12}) = A^{12} - (A+B)^{12} = A^8 B^4 ≠ 0` in
  `H^{24}(ℂP^∞ × ℂP^4; ℤ₂) = ℤ₂[A,B]/(B^5)`, while on `X` the indeterminacy in degree `16`
  is only `z 0 · H^{16}(X)` (all odd groups of `X` vanish), which does not contain `A^8B^4`
  for Adams's standard cycle.

So the target is **true** in the standard model (Adams 1960, Thm 4.5.1) and is **not
refutable** in the current mainline either: a machine refutation would need the Künneth
computation `H^*(ℂP^∞ × ℂP^4; ℤ₂) ≅ ℤ₂[A,B]/(B^5)` **and** the `K(ℤ,2)` H-space structure
`μ^* y = A + B` on the mainline's concrete `ℂP^∞` model — neither exists (cf.
`m10m-sys-phi-zero-cycle-gap-v2.md` §4).

## 3. Conclusion

The statement is *not derivable* from the recorded `Specs`:

1. the `SecondaryOp` interface is so weak that the zero operation satisfies it on every
   cycle (machine-checked), and every `A_8`-primary operation annihilates `y^8`;
2. the target demands a value `y^8 ↦ y^{12} ≠ 0` pinned exactly (`indeterminacy = ⊥` in
   degree `16` on `ℂP^∞`), which no mainline producer can supply;
3. a genuine construction of Adams's particular operation `Φ_{0,3}` (universal examples,
   Axiom 5, Theorems 3.6.1/3.6.2/3.7.1, Theorem 4.4.1 `Ψ(u) = u^3`, Lemma 4.3.3,
   Theorem 4.5.1) is required and is entirely absent from the mainline;
4. the only conceivable machine refutation reduces (via `powFormula_coherence`) to
   `H^*(ℂP^∞ × ℂP^4) = ℤ₂[A,B]/(B^5)` plus the `K(ℤ,2)` H-space multiplication on `ℂP^∞`,
   both absent.

**Recommended repair (needs a maintenance card, which agents may not create themselves):**
either extend `Specs.SecondaryOpsV2.SecondaryOp` with Adams's Axiom 5 (universal-example
condition, Lemma 3.6.3) together with its existence theorem, or restate this target
*conditionally* on the particular operation (as the completed sibling cards
`..._POW_K3_PACK`, `..._EXIST_CARTAN`, `..._CARTAN` already do).  Note that the sibling card
`M10M_SYS_VAL_FAMOP_EXIST_POW_STEP` was errored by the same diagnosis after 3 strikes, and
the whole `M10M_SYS_VAL_*` cluster is blocked behind this card.
