# Hopf construction, Hopf invariant, and cup squares — literature index

Primary source for the project remains Adams 1960. Adams §1.1 p. 21 records implication (1)
(“`S^{n-1}` is an H-space ⇒ there is an element of Hopf invariant one in `π_{2n-1}(S^n)`”)
and attributes it to G. W. Whitehead [36], without repeating the cohomological computation.
The cards under `M3H` / `M3H3` follow the standard relative-diagonal proof of that computation.

## Local copies

| File | Role |
| --- | --- |
| `docs/shared/papers/Adams1960-HopfInvariantOne.pdf` | Adams, Ann. of Math. 72 (1960). Paper page `p` = PDF page `p-18`. §1.1 pp. 20–21. |
| `docs/shared/papers/Hatcher-AT-ch3.2-CupProduct.pdf` | Hatcher, *Algebraic Topology*, §3.2: Alexander–Whitney cup product. |
| `docs/shared/papers/Miller-VectorFieldsHopf.pdf` | H. Miller, *Vector Fields on Spheres, etc.* Join `X * Y`, Hopf construction `h(μ) : X * Y → ΣZ`, projective plane as mapping cone, Hopf invariant via `x_n ⌣ x_n = H(α) x_{2n}`. |
| `docs/shared/papers/HaynesMiller-HopfConstructionNotes.pdf` | Course notes, Lecture 15, Lemma 15.6: Hopf invariant of `H(μ)` is `± ab`. Relative diagonal diagram; step 2 is `H^{2n}(C(j), S^n) ≅ H^{2n}(C(j))`; step 3 uses the two axial restrictions of `μ`. |
| `docs/shared/papers/Kirsche2015-HopfInvariantKTheory.pdf` | Z. Kirsche, *Topological K-theory* (UChicago REU 2015), Claim 2.6: if `μ` has a two-sided unit then the Hopf construction has Hopf invariant `±1`, via the commutative diagram of quotients of `C_f ∧ C_f`. |

## Lemma correspondence for card `M3H3`

Goal: for `n ≥ 2`, a unital multiplication `μ` on `S^{n-1}`, a Hopf construction `f` of `μ`, and a class `u ∈ H^n(M_f; ℤ₂)` with nonzero restriction to the bottom cell, one has `u ⌣ u ≠ 0`.

1. **Bottom-cell collapse on `H^{2n}`.** Haynes notes, Lecture 15, proof of Lemma 15.6, item 2: the inclusion `C(j) ↪ (C(j), S^n)` is an isomorphism on `H^{2n}`. Over `ℤ₂` this is the statement that `relToAbsMap` is bijective in degree `2n`, using the long exact sequence of the pair, `H^{2n}(S^n) = H^{2n-1}(S^n) = 0` (`n ≥ 2`), and `H^{2n-1}(M_f) = 0`.
2. **Disk / join model of the Hopf construction.** Miller, pp. 5–6: `S^{p-1} * S^{q-1} ≅ S^{p+q-1}` and `h(μ)[x,t,y] = [μ(x,y), t]`. Haynes Lecture 15: `C(X * Y) ≅ C₊X × C₋Y`, and the characteristic map `k : (C(X * Y), X * Y) → (C(j), ΣZ)` is a relative homeomorphism.
3. **Relative diagonal detects the cup square.** Haynes Lecture 15, items 1 and 4: the relative diagonal `(W, A ∪ B) → (W, A) × (W, B)` induces the cup product; the smash comparison induces the cross/cup square on the top cell. Kirsche Claim 2.6, left column of the diagram.
4. **Unital slices have degree one.** Haynes Lemma 15.6: the axial restrictions of `μ` have degrees `a` and `b`; for a two-sided unit both degrees are `1`. Kirsche Claim 2.6: `Φ` restricts to a homeomorphism on `D^n × {e}` and `{e} × D^n`, so the two projections are homotopy equivalences.
5. **Assembly.** Combining 1–4, the generator of `H^n(M_f; ℤ₂)` squares to the generator of `H^{2n}(M_f; ℤ₂)`, hence `u ⌣ u ≠ 0`.

Whitehead [36] (*A generalization of the Hopf invariant*, Ann. of Math. 51 (1950)) is the citation in Adams; the freely available notes above record the same computation.
