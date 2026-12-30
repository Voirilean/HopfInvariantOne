# `M10M_SYS_VAL_FAMSTEP` — second analysis: why the transfer is neither provable nor refutable from the present `Specs`

> Session `77228146-12b2-431d-8372-02cf9ca54923`.
> Predecessor note: `docs/shared/notes/m10m-sys-val-famstep-gap.md` (session `1465c9cf-…`),
> whose conclusion (missing Adams Axiom 5) is confirmed and sharpened here.
> No `sorry`/`admit` was used in any file of this session; the only scratch file
> (`scratch/Indet.lean`) was a partial exploration and is **not** part of any claim below.

## 0. Target

```
∀ S α σ, StdCycleDiffDecompStatement S α → TransferStatement S α σ
```

`TransferStatement S α σ` says: for every `k ≥ 3`, every `d₁ : StdOpData S α σ k hk`
(a standard cycle `z₁` of internal degree `2^k+1`, cutoff `J = k`, together with a
`SecondaryOp` satisfying the Theorem 4.5.1 `ℂP^∞` evaluations `OpEvalStd`) and **every**
standard cycle `d₂ : StdCycle S α k`, there is a `SecondaryOp` for `d₂.z` satisfying `OpEvalStd`.

## 1. Structural reduction: only the *indeterminacy* distinguishes `z₁` from `z₂`

`SecondaryOp` is a structure whose only `z`-dependent data is the submodule
`indeterminacy S α z N hN m` appearing in the three congruences `natural`, `stable`,
`peterson_stein`; the field `val` and the (exact) field `additive` do not mention `z` at all.
Both `z₁` and `z₂` are standard cycles of the same level, hence have the **same** `N = 2^k+1`
and the **same** `J = k`, and `OpEvalStd` is a condition on `val` alone. Therefore:

* the `ℂP^∞`-evaluations demanded of `op₁` and of `op₂` are *literally the same condition*;
* the two cycles differ only through the submodules `indet(z₁,m,X)` and `indet(z₂,m,X)`.

So the whole content of the card is: *from defects of `op₁.val` lying in `indet(z₁,m,X)`,
produce a rule whose defects lie in `indet(z₂,m,X)`*. This is exactly the paper's
Theorems 3.6.2 / 3.7.1–3.7.2 step, and those theorems are proved by Adams using Axiom 5
of §3.6 (the universal-example / Lemma 3.6.3 condition), which `Specs.SecondaryOpsV2.SecondaryOp`
does not carry.

## 2. New observation: the `ℂP^∞` part of the constraints is *exact* and *z-independent*

For a standard cycle `z` of level `k` and a model `CP` of `ℂP^∞`, at the degrees `m` that
occur in `OpEvalStd`, the indeterminacy of *every* standard cycle vanishes:

* for `r ≥ 1` the source degree `m + 2^r - 1` is odd (as `m = 2·2^s` is even and `2^r` is
  even), and `H^{odd}(ℂP^∞;ℤ₂) = 0` by `ComplexProjectiveSpaceAxioms.odd_subsingleton`;
* for `r = 0` the source degree is `m` itself and the coefficient is `(z 0) ∈ A_{2^k}`; but
  **every** `a ∈ A_{2^k}` annihilates `y^{2^k}`. Indeed `Sq^{2k}(y^t) = C(t,k)·y^{t+k}`
  (axiom `sq_even`) and `Sq^{2k+1}(y^t) = 0` (axiom `sq_odd`), so for a word
  `I = (2m₁,…,2m_r)` with `Σ m_j = 2^{k-1}` the value on `y^{2^k}` is
  `∏_j C(2^k + s_j, m_j) · y^{2^k+2^{k-1}}` with `s_j = Σ_{l>j} m_l`; the last factor is
  `C(0, m_r)`, which forces `m_r = 0`, then inductively all `m_j = 0`, contradicting
  `Σ m_j = 2^{k-1} ≥ 4`. Hence `(z 0)·y^{2^k} = 0`, so the `r = 0` generator vanishes too
  (e.g. `Sq^{2^k}(y^{2^k}) = C(2^k,2^{k-1})y^{2^k+2^{k-1}} = 0`, the coefficient being even).

Consequences (this is the sharpening with respect to the predecessor note):

1. `indet(z, 2·2^k, CP) = ⊥` for **every** standard cycle `z`; hence `natural`, `stable` and
   `peterson_stein` are *equalities* on `ℂP^∞` at the degrees of `OpEvalStd`, for `z₁` and
   `z₂` alike. The `ℂP^∞`-part of the problem therefore cannot distinguish `z₁` from `z₂`:
   any rule that satisfies `OpEvalStd` for `z₁` already satisfies *all* `ℂP^∞`-level
   constraints for `z₂`.
2. Adding a primary operation to `op₁.val` cannot help: for `a ∈ A_{2^k}` one has
   `a·y^{2^k} = 0` and `a·y^{2^{k'}} = 0` (`k' > k`, same computation), so `val₂ := op₁.val + a·(-)`
   keeps *both* the `ℂP^∞` values *and* the defects unchanged (a primary operation is exactly
   natural by `act_natural`).
3. The obstruction is genuinely "elsewhere": one needs `indet(z₁,m,X) ⊆ indet(z₂,m,X)` for
   **all** spaces `X` and degrees `m`, and this containment is what the paper gets from
   Axiom 5. The predecessor note's dimension computation (`dim I(z_A) = 1 ≠ 0 = dim I(z_B)`
   in the free unstable module `U(3)`) is a *heuristic* in an algebraic module, not a
   statement about the submodules `indeterminacy S α z N hN m (X)` of actual spaces — but
   neither the containment nor its negation is provable from the current `Specs`.

## 3. Why the statement cannot be *refuted* either (so `refute` is unavailable)

`¬(StdCycleDiffDecompStatement S α → TransferStatement S α σ)` requires a concrete
`d₁ : StdOpData S α σ k hk`, i.e. a genuine `SecondaryOp` satisfying `OpEvalStd`:

* if for some `S` (with axioms) **no** `ℂP^∞` model exists, `OpEvalStd` is vacuous, the zero
  operation satisfies it, and then it satisfies it for `d₂` as well — `TransferStatement`
  becomes *true*, not false;
* if a `ℂP^∞` model exists (it does: `Impl.ProjectiveSpaces.Main.projectiveSpacesStatement`),
  an inhabitant of `StdOpData` is exactly the open existence problem of the sibling card
  `M10M_SYS_VAL_FAMOP_EXIST` (Adams §3.3–3.6 universal example / canonical fibering).

Also `StdCycle` is inhabited for every `S`, `α`, `k ≥ 3`
(`Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists`), so there is no vacuity through
`d₂` either. Hence a kernel-checkable `¬ Target` is out of reach without first solving the
existence theorem.

## 4. Why no "strict" rule can be used to bypass the indeterminacy

A rule with *all three* defects equal to zero would be a valid `SecondaryOp` for **every**
cycle and would prove the card (and the whole `M10M_SYS_VAL` branch) with no reference to
`d₁`. Such a rule is exactly what the zero-cycle interface demanded, and it is incompatible
with the `H`-space multiplication of `ℂP^∞ = K(ℤ,2)`
(`docs/shared/notes/m10m-sys-phi-zero-cycle-gap-v2.md`, §2): with `indet = ⊥` on
`ℂP^∞ × ℂP^∞` (only even degrees) additivity plus exact naturality for `μ^*y = A + B` force
`A^{2^k}B^{2^{k-1}} + A^{2^{k-1}}B^{2^k} = 0` in `H^{3·2^{k+1}}(ℂP^∞×ℂP^∞)`, which is false.
So the transfer *must* use the indeterminacy of `z₂` — precisely the data the interface does
not provide. (This obstruction is not machine-checkable in mainline: it needs Künneth for
`ℂP^∞×ℂP^∞` and the `H`-space multiplication, both absent.)

## 5. Conclusion

`TransferStatement` is a true mathematical statement, but its proof is the content of
Adams's Axiom 5 (Theorems 3.6.2, 3.7.1/3.7.2 and Lemma 4.3.2), which the formal
`SecondaryOp` interface does not record. From `StdCycleDiffDecompStatement` — a purely
algebraic statement, proved unconditionally in mainline and carrying no operation-level
data — no proof can proceed, and no counterexample can be built without first constructing
a genuine particular operation. The card is therefore reported `INVALID_STATEMENT`, with the
missing hypothesis being Adams's Axiom 5 (or, equivalently, the interface data of
Theorems 3.6.2/3.7.1/3.7.2 for `SecondaryOp`, or the existence theorem
`M10M_SYS_VAL_FAMOP_EXIST` from which the transfer would follow immediately).
