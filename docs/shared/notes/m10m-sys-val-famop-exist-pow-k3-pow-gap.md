# `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_POW` — the `k = 3` base case of Adams Theorem 4.5.1 is not derivable from the formal `SecondaryOp` interface

> Session `7f2a3406-5fc7-428d-805b-78c00e162d49`.
> Machine-checked support code: `docs/shared/notes/m10m-sys-val-famop-exist-pow-k3-pow-gap.lean.txt`
> (this session's `scratch/PowGap.lean`, `vl.sh check --kind LEAN` **PASSED**, no
> `sorry`/`admit`/`axiom`/`native_decide`).  Prior related records:
> `docs/shared/notes/m10m-sys-val-lin-gap.md` (`m10m-sys-val-lin-gap.lean.txt`),
> `docs/shared/notes/m10m-sys-val-famop-exist-pow-k3-transfer-gap.md`,
> `docs/shared/notes/m10m-sys-val-famop-exist-pow-step-gap.md`,
> `docs/shared/notes/m10m-sys-phi-zero-cycle-gap-v2.md`.

## 0. The target

`Impl.SecondaryOps.SecOpsCalcV3FamOpExistPowK3.Pow.k3PowExistence`:

```
∀ S α σ, SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
  ∃ d : StdCycle S α 3,
    ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
      PowFormula S α σ 3 (le_refl 3) d op
```

i.e. (Adams 1960, Theorem 4.5.1 with `k = 3`, `N = 2^3 + 1 = 9`, `J = 3`, top coefficient
`z 3 = Sq^1`) there is a standard minimal cycle `d` and a particular stable secondary
operation `op` with, on every model `CP` of `ℂP^∞` (`ComplexProjectiveSpaceAxioms S CP`) and
every `t ≥ 1`,

* `PowFormula`: `op.val (2 * (8 * t)) (y^{8t}) = (t : ZMod 2) • y^{8t + 4}`.

In particular at `t = 1`: `op.val 16 (y^8) = y^{12} ≠ 0` (`pow_ne_zero`), and at `t = 2`:
`op.val 32 (y^16) = 0`.

Mainline equivalences (completed cards):
`SecOpsCalcV3FamOp.ExistenceCartan.Basic.powFormulaImply` (`PowFormula → BaseValue ∧ CartanPow`,
card `..._POW_K3_PACK`) and `SecOpsCalcV3FamOp.CartanInduction.cartanInduction`
(`BaseValue ∧ CartanPow → PowFormula`, card `M10M_SYS_VAL_FAMOP_CARTAN`).  Hence the target is
exactly the existence half of the `k = 3` base case of Theorem 4.5.1; the sibling card
`..._POW_K3_PACK` only supplies the (trivial) packaging direction.

## 1. What the weak `SecondaryOp` interface provides — and what it does not

`Specs.SecondaryOpsV2.SecondaryOp S α σ z N hN J` consists of

* `val : ∀ {X} (m), H^m(X) → H^{m + (N-1)}(X)`;
* `additive` on `InDomain S J m` (`Sq^{2^r} u = 0` for `r ≤ J`);
* `natural`, `stable`, `peterson_stein`, all **modulo** `indeterminacy S α z N hN m`
  `= ∑_{r ≤ J} (z r) · H^{m + 2^r - 1}(X)`.

Adams's Axiom 5 of §3.6 (the universal-example condition `zθ₁ ∈ (Φ^l(ε_E))i*`,
Lemma 3.6.3, the basis of Theorems 3.6.2, 3.7.1 and 4.3.3) is **not** encoded.  The file
`m10m-sys-val-lin-gap.md` already recorded the consequence (machine-checked there):
`no_uniqueness` — for a cycle of internal degree `2^k + 1` the indeterminacy on `ℂP^∞` in
degree `2·2^k` is `⊥` and every primary operation `c ∈ A_{2^k}` annihilates `y^{2^k}`, so an
operation with `Φ(y^{2^k}) ≠ 0` differs from `zeroSecondaryOp` neither by a primary operation
nor by an indeterminacy.

## 2. Machine-checked facts of this session (`scratch/PowGap.lean`, PASSED)

1. `zeroSecondaryOp_not_baseValue_k3`, `zeroSecondaryOp_not_powFormula_k3`:
   the trivial operation `SecOpsCalcV3Aux.zeroSecondaryOp` — a legitimate `SecondaryOp` on
   *every* cycle — **fails** `BaseValue` (hence `PowFormula`) at `k = 3`: it would force
   `y^{12} = 0` on every `ℂP^∞` model, contradicting `ComplexProjectiveSpaceAxioms.pow_ne_zero`.
   (Repaired version of last session's `scratch/PowGap.lean`, whose `simpa only
   [Nat.cast_one, one_smul]` step failed on the `(1 : ℕ) : ZMod 2` scalar; the proof now goes
   through `powFormulaImply` → `BaseValue`, which carries no scalar coefficient.)
2. `powFormula_val_ne_zero`, `powFormula_op_ne_zeroOp`: any witness of the target takes a
   **non-zero** value `op.val 16 (y^8) = y^{12} ≠ 0` on every model of `ℂP^∞` and therefore
   differs from `zeroSecondaryOp`; the target cannot be proved by exhibiting a trivial operation.
3. `act_degreePiece_cupPowEven_eq_zero` (Adams 1960, p. 98): every homogeneous element
   `b ∈ A_e` with `1 ≤ e < 2^{k+1}` annihilates `y^{2^k}`; at `k = 3`, every primary operation
   `a ∈ A_8` annihilates `y^8`.  Hence **no** primary operation `a·(−)` (`a ∈ A_8`) can witness
   the value `y^8 ↦ y^12`, and no `z r · (−)` (`r ≤ 3`) either.
4. `stdCycle_indeterminacy_bot_k3` (`cp_indeterminacy_bot`): for every `d : StdCycle S α 3`
   and every `ℂP^∞` model, `indeterminacy S α d.z d.N d.hN (X := CP.space) (2 * 2 ^ 3) = ⊥`.
   So the value `op.val 16 (y^8) ∈ H^{24}(ℂP^∞) ≅ ℤ₂·y^{12}` is pinned **exactly** by
   `PowFormula`; it is not absorbed by an indeterminacy subgroup.
5. `stdCycle_k3_inhabited` (mainline `SecOpsCalcV3FamCycle.stdCycleExists`) and
   `hypotheses_inhabited` (Milnor pairing + Steenrod squares + action + natural suspension +
   `ℂP^∞` model from mainline): the target's hypotheses are inhabited, so the statement is
   not vacuous, and `StdCycle S α 3` is non-empty.

## 3. Why a genuine construction is required, and why it is out of reach here

The paper route (`description` of the card) is Adams 1960:

* §3.6 (Theorem 3.6.1, Lemma 3.6.3, canonical fiberings, **Axioms 1–5**) constructs a
  particular stable secondary operation associated with the pair `(d(3), z_{0,3})`;
* §3.7/§3.9 (Theorems 3.7.1, 3.9.4) give the Cartan formula;
* §4.2 (`stdCycleExists`, mainline) constructs `z_{0,3}`;
* §4.4 (Theorem 4.4.1 with the Addendum: the auxiliary operation `Ψ(u) = u^3`) and
  §4.5 (Theorem 4.5.1, starting from `Φ_{0,2}(y^4) = Sq^6 Ψ y + λ Sq^{10} y = y^6` and one
  application of Lemma 4.3.3) compute the value.

Lemma 4.3.3 is an identity for a **system** of particular operations `Φ_{i,j}` for all pairs
`0 ≤ i ≤ j ≤ k`, `j ≠ i+1`, including the lower levels (`k = 2`), and its proof uses
Theorems 3.6.2, 3.7.1, 3.7.2, i.e. Axiom 5.  None of this is in the mainline: the only
`SecondaryOp` producers in mainline are `zeroSecondaryOp` (Specs `SecOpsCalcV3Aux`,
`Impl.SecondaryOps.Existence`) and primary operations `a·(−)`; there is no universal-example
space (`K(ℤ,2)`/Postnikov/`K(ℤ₂,m)` machinery), no Adams Axiom 5, and no cochain-level
Steenrod squares (`S` is an abstract `SteenrodSquareOperations` with cohomology-level
`S.sq k` only, so the classical cochain construction of `Φ_{0,3}` cannot even be stated).

**A second, independent obstruction (naturality coherence).**  A candidate `val` for a fixed
cycle `d` must satisfy `natural` for **all** `f : C(X, Y)` and `u ∈ InDomain_m(Y)`.  Taking
`Y = CP.space` and `u = y^8` gives, for every space `X` and every map `f : X → CP.space`,

```
val 16 (f^* y^8) - f^*(y^{12})  ∈  indeterminacy_{16}(X).
```

Since `indeterminacy` on `ℂP^∞` is `⊥` in degree `16` (fact 4), `val 16(y^8) = y^{12}` is
forced on every model; consequently any two representations `f^* y^8 = g^* y'^8` in the same
group `H^{16}(X)` would have to satisfy `f^* y^{12} ≡ g^* y'^{12}` modulo the indeterminacy of
`X`.  This is a genuine coherence condition on the model `(S, α, CP)`, not a formal consequence
of the axioms: for the real cohomology ring and `X = ℂP^∞ × ℂP^4` one has
`(A + B)^8 = A^8 + B^8` (Frobenius, `B^5 = 0`) but
`(A+B)^{12} = A^{12} + A^8B^4 ≠ A^{12}`, so coherence would require
`A^8B^4 ∈ (z 0)·H^{16}(ℂP^∞ × ℂP^4)` for the chosen cycle `z = d.z` — a product-space /
Künneth computation that the mainline does not contain (and which forces a specific choice of
cycle, i.e. exactly Adams's normalisation of `z_{0,3}`).

## 4. Why `refute` is not available either

A Lean refutation `¬ Target` would have to exhibit `S, α, σ` satisfying the standing axioms and
then show that **no** `d : StdCycle S α 3` and **no** `op` satisfies `PowFormula`.  Since the
standard mod 2 Steenrod squares satisfy the axioms and, on real spaces, Adams's Theorem 4.5.1
does produce such an operation, every model of the axioms that the mainline can build is a
model where the conclusion (mathematically) holds; in addition the counterexample analysis
above needs `H^*(ℂP^∞ × ℂP^4)` (Künneth / cross product, nonvanishing of `A^8B^4`) and the
H-space multiplication `μ^* y = A + B` on `ℂP^∞ = K(ℤ,2)` — both absent from the mainline (see
`m10m-sys-phi-zero-cycle-gap-v2.md` §4).  So neither a proof nor a machine refutation is
within reach of the current `Specs`.

## 5. Conclusion / recommendation

* The card's statement is **true mathematically** (Adams 1960, Theorem 4.5.1, `k = 3`) but it
  is **not derivable from the formal `Specs` as they stand**: the `SecondaryOp` interface is
  satisfied by the zero operation on every cycle (machine-checked fact 1), every primary
  operation of degree `8` annihilates `y^8` (fact 3), the indeterminacy on `ℂP^∞` in the
  critical degree is trivial (fact 4), and no construction of Adams's particular operation
  exists in the mainline.  The missing ingredient is a **hypothesis/construction**, not a
  proof step: Adams's Axiom 5 / universal-example condition (Lemma 3.6.3) together with the
  §3.6, §4.4, §4.5 machinery.
* Suggested repair (requires a maintenance card, which agents may not create on their own):
  1. extend `Specs.SecondaryOpsV2.SecondaryOp` with Adams's Axiom 5 (universal example) so
     that Theorems 3.6.2 / 3.7.1 / 4.3.3 become available in the interface, and add a
     universal-example existence theorem for the partial minimal resolution; or
  2. state the target **conditionally** on an explicit particular-operation hypothesis
     (as `M10M_SYS_VAL_FAMSTEP_CUR` and `..._POW_K3_PACK` already do) so that the `k = 3`
     value computation becomes an implication rather than an existence claim; or
  3. provide `ℂP^∞ × ℂP^∞` cohomology (Künneth) plus the `K(ℤ,2)` H-space structure, which
     would at least allow the coherence obstruction of §3 to be resolved one way or the other.
