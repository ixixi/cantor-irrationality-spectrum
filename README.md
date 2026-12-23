# Irrationality exponents on a Cantor set

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

Lean 4 results on signed floor series and a partial formalization of *Algebraically independent Cantor sets with prescribed irrationality exponents of linear combinations* by Yuri Odagiri.

For a fixed finite real $\tau\ge2$, the goal is one Cantor set $K\subset\mathbb R$, algebraically independent over $\overline{\mathbb Q}$, with the following law. For every finite tuple of pairwise distinct points $x_i\in K$ and every nonzero rational vector $c$, put $S=\sum_i c_i$. The irrationality exponent of $\sum_i c_i x_i$ should equal

- $\infty$ if $S=0$,
- $\tau$ if $S\ne0$ and $2c_i=S$ for some $i$,
- $2$ otherwise.

Thus every point has exponent two, sums of two distinct points have exponent $\tau$, and differences are Liouville. **For $\tau=6$ the explicit construction and the full law are proved in Lean.** The probabilistic proof for arbitrary $\tau$ is partially formalized.

## An explicit solution at six

For every nonintegral rational $A>1$ and every bijective listing of nonempty binary words, [`CantorSpectrum.explicit_six`](adelic/ExplicitSix.lean) proves the full statement for the image of the map

$$
\omega\longmapsto\sum_{j\ge1}\frac{\epsilon_j(\omega)}{\lfloor A^{3^j}\rfloor}.
$$

The sign is negative exactly when $j=2^t$ for $t\ge1$ and word number $t is a prefix of $\omega$. The image is homeomorphic to Cantor space and algebraically independent over $\overline{\mathbb Q}$. The same set works for all rational linear combinations simultaneously. In particular, for distinct points $x,y$ in this set,

$$
\mu(x)=2,\qquad \mu(x+y)=6,\qquad \mu(x-y)=+\infty.
$$

[`CantorSpectrum.spectrum_six`](adelic/ExplicitSix.lean) takes $A=3/2$ and proves `∃ K : Set ℝ, Spectrum 6 K` with no parameters. The [combined build](#combined-build-for-the-exact-spectrum) uses [reciprocal-floor-series at 125b88e](https://github.com/ixixi/reciprocal-floor-series/tree/125b88e19fcfa4151bc0c9b956a789a16b0fe75c) for both finite estimates.

## The ratio and results including integer bases

[`CantorCertificate.prefix_spectrum`](CantorSpectrum/Certificate.lean) states the full ratio calculation without project-specific definitions. Enumerate all nonempty binary words starting at $t=1$. At stage $j=2^t$ change the sign of a path to $-1$ when the word is a prefix of that path. All other signs are positive. Retain a stage if the dot product of its sign row with $c$ is nonzero.

For every tuple of distinct paths and nonzero $c$ the retained stages $j_1<j_2<\cdots$ are infinite, and

$$
\limsup_{\ell\to\infty}
\frac{3^{j_{\ell+1}}}{\sum_{k=1}^{\ell}3^{j_k}}
$$

obeys the law above with $\tau=6$. The proof works for any bijective listing. Lean stores stage $j$ at index $j-1$.

[`CantorSpectrum.floor_cantor_lower`](CantorSpectrum/FloorLower.lean) proves that for every rational $A>1$ the signed series with denominators $\lfloor A^{3^j}\rfloor$ gives a Cantor set. Every nontrivial rational linear combination of distinct points is irrational. Its exponent is at least the value of the law with $\tau=6$, so the zero-sum case is exact. In particular, differences of distinct points are Liouville, and sums of distinct pairs have exponent at least six.

[`CantorSpectrum.floor_differences_independent`](CantorSpectrum/FloorFamily.lean) proves a further unconditional result. Fix any point $y$ of this explicit set. The family $(x-y)_{x\ne y}$ is algebraically independent over $\overline{\mathbb Q}$. Away from powers of two the common sign cancels. On any finite tuple of the remaining paths, a flip that affects only one path occurs infinitely often for each coordinate. These are precisely the sparsity and spanning conditions needed for the differences.

The elementary build uses [reciprocal-floor-series at 116ef21](https://github.com/ixixi/reciprocal-floor-series/tree/116ef21c8f075cf27ebd1a1631ef859798f33038). The exponent bound uses the product of the preceding denominators as a common denominator. The library also proves that the lower bound can be strict at integer bases.

## Scope of the verification

| Declaration in `CantorSpectrum` | What is proved |
|---|---|
| [`exponent_eq`](CantorSpectrum/Exponent.lean) | The supremum for infinitely many reduced fractions agrees with the supremum from `LiouvilleWith`. Rational scaling by a nonzero factor preserves it. |
| [`Random.lower`](CantorSpectrum/Random.lean) | For any shared bit sequence, the prescribed lower bound follows from irrationality of the integer linear combination. |
| [`Blocks.fiber_bound`](CantorSpectrum/Counting.lean) | For $u$ runs, coefficient bound $C\ge1$ and $Z$ zero-coefficient digits, at most $C^u2^Z$ strings yield a prescribed integer. |
| [`determinant_count`](CantorSpectrum/Determinant.lean) | For $0\le b<D$ at most $2H$ pairs $(b,p)$ satisfy $0<\lvert qb-Dp\rvert\le H$. |
| [`Random.ae_increment_pos`](CantorSpectrum/FairBits.lean) | For the fair product measure, almost surely every sufficiently late block has positive increment. |
| [`Random.summableTests_iff`](CantorSpectrum/FairBits.lean) | The probability tests are equivalent to summability of the exact proportions of excluded finite strings. |
| [`Random.exists_of_estimates`](CantorSpectrum/Metric.lean) | For any finite $\tau\ge2$, existence follows from two measure estimates for one common sample space. |
| [`floor_sum` and `floor_difference`](CantorSpectrum/FloorLower.lean) | For any rational base greater than one, distinct pairs have sum exponent at least six and difference exponent infinity. |
| [`explicit_six`](adelic/ExplicitSix.lean) | For every nonintegral rational $A>1$, the image has spectrum six, including algebraic independence. |
| [`explicit_of_finite_estimates`](CantorSpectrum/FloorFamily.lean) | The finite block separation and prefix estimates in the arithmetic library suffice for the full law at six. |
| [`B6.classify`](CantorSpectrum/Series.lean) | At a rational base $A>1$, B6 transfers the ratio computation to the actual signed series. |
| [`explicit_cantor`](CantorSpectrum/Explicit.lean) | For a nonintegral rational $A>1$, B2 and B6 give the full law at six for the image of the signed reciprocal-floor series. |

**Common binary expansion.** Each path changes the signs of whole blocks of one sequence of bits. The two unformalized inputs for the fair-bit measure are almost sure algebraic independence and the summability of the probabilities of `Random.badPrefix`. These tests quantify over all tuples at a finite digit cutoff. `Random.fairBits` is the product measure of independent fair coins. For this measure, `Random.badPrefix_probability` gives the exact probability of each test, including when the cutoff splits a block. `Random.ae_upper` intersects full-measure events only over countable test data.

**Explicit construction.** For a fixed tuple, the sign rows form a finite alphabet. `CantorSpectrum.coeff_frequent` ensures that every nonzero rational linear form detects infinitely many rows. Thus `FloorAdelic.prefix_estimate_rat` gives algebraic independence via `B2_of_prefix_estimate`. The same support calculation and `FloorAdelic.separation_rat` give the exact exponent via `B6_of_separation`. The two arguments meet in `explicit_of_finite_estimates`.

## Reproduction

### Combined build for the exact spectrum

From the repository root run

```bash
cd adelic
lake resolve-deps
lake exe cache get
lake build
lake env lean Verify.lean
```

This build uses Lean 4.35.0-rc3 for the Cantor sources, the floor-series library and the Subspace Theorem. The [manifest](adelic/lake-manifest.json) pins all dependencies. The [check](adelic/Verify.lean) prints the types and axiom lists of both theorems and verifies the three displayed exponents at $A=3/2$. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. A local con-ron replay accepted 85,132 declarations including dependencies.

With `leanexport` and `con-ron` installed, replay the proofs from `adelic/` with

```bash
out=$(mktemp)
lake env leanexport ExplicitSix -- CantorSpectrum.explicit_six CantorSpectrum.spectrum_six > "$out"
lake env con-ron --jobs=6 "$out"
rm "$out"
```

### Elementary build from the repository root

Use Git and elan. The toolchain selects Lean 4.35.0. The manifest pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies.

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Cases.lean
lake env lean checks/Verify.lean
```

[The audit](checks/Verify.lean) prints the types, definitions of the hypotheses and axiom lists. All 59 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. Inspect the hypotheses in the types as well. The independent comparison below covers the ratio theorem.

For the independent statement comparison on Linux with bubblewrap, run

```bash
lake build SpectrumReview.Challenge CantorSpectrum.Certificate
lake comparator
```

The [standalone challenge](SpectrumReview/Challenge.lean) has one deliberate proof placeholder. Neither the main library nor the solution imports it. Comparator targets only the unconditional ratio theorem. Local checks included a sandboxed run from a fresh source archive and a separate replay of the solution export with con-ron.

## Use of AI

OpenAI Codex developed the Lean proofs, drafted the English manuscript and revised the upper bound in Section 5. No independent peer review or priority claim is implied.
