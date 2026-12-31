# Irrationality exponents on a Cantor set

[Algebraically independent Cantor sets with prescribed irrationality exponents of linear combinations (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · Yuri Odagiri

**Lean 4 formalization.** Every theorem, lemma and proposition in this paper has a Lean 4 proof. For the explicit construction at $\tau=6$, [`explicit_six`](adelic/ExplicitSix.lean) supplies both required estimates at the same nonintegral rational base. The proofs assume no unproved external theorem. The [elementary](checks/Verify.lean), [integer-base](checks/IntegerCase.lean) and [combined](adelic/Verify.lean) checks show that the transitive axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

Can two numbers of irrationality exponent two have a Liouville difference and a sum of any prescribed finite exponent $\tau\ge2$? One can arrange this for **every distinct pair in a single Cantor set**.

Write $\mu(z)$ for the supremum of the exponents $\gamma$ for which infinitely many reduced fractions $p/q$ satisfy $0<|z-p/q|<q^{-\gamma}$. For each real $2\le\tau<\infty$, Theorem 1.1 constructs a Cantor set $K_\tau\subset\mathbb R$ algebraically independent over $\overline{\mathbb Q}$. For any distinct $x,y,z\in K_\tau$,

$$
\mu(x)=2,\qquad \mu(x+y)=\tau,\qquad \mu(x-y)=+\infty,
$$

$$
\mu(x+y+z)=2,\qquad \mu(2x+y+z)=\tau.
$$

Why does doubling one coefficient restore $\tau$? The signed binary series for the points share their digits outside sparse blocks. There the common digits cancel when $\sum_i c_i=0$. On each sufficiently late block at most one sign changes, so cancellation can also occur when $\sum_i c_i=2c_i$. These two mechanisms give a rule for **every** finite tuple of pairwise distinct $x_i\in K_\tau$ and nonzero rational vector $c$. With $S=\sum_i c_i$,

$$
\mu\left(\sum_i c_i x_i\right)=
\begin{cases}
+\infty & S=0,\\
\tau & S\ne0\text{ and }2c_i=S\text{ for some }i,\\
2 & \text{otherwise}.
\end{cases}
$$

Sections 2–5 construct a single binary sequence by finite rational comparisons. The same bits work for every $\tau$, although the set may depend on $\tau$. Section 7 asks how much the exponents can vary **within** one set.

## A single set realizing all admissible ratios

Fix a nonintegral rational $A>1$. Let $E$ be the set of irrationality exponents, including infinity, of series with denominators $\lfloor A^{3^j}\rfloor$, a finite rational coefficient alphabet and infinite support.

[Three letters](adelic/JointRatios.lean) suffice for an algebraically independent Cantor set $K$ in which each point and each sum of two distinct points has exponent two and each difference is Liouville. For distinct $x,y\in K$,

$$
\big(\mu(2x-y),\mu(3x-y),\mu(3x-2y)\big)=F(y).
$$

The map $F$ is continuous on $K$ with range $E^3\setminus\lbrace (2,2,2)\rbrace$ and Cantor fibers. For every fixed $x$ and every prescribed pair of exponents in $E$, a Cantor set of $y\ne x$ realizes the first two coordinates.

[Joint.joint_spectrum](adelic/JointRatios.lean) gives the full law for all reduced pairs $1\le v<u\le m$, with coefficients in $\lbrace 1,\ldots,m\rbrace$. The [product representation](adelic/JointSpectrum.lean) includes the formula for every nonzero rational linear combination. The [obstruction](adelic/JointObstruction.lean) proves that the all-two fiber can contain at most one point, even for integer bases.

## General real exponents

The [main theorem](CantorSpectrum/FairSpectrum.lean) takes only the stated lower bound on $\tau$.

```lean
CantorSpectrum.spectrum_exists {τ : ℝ} (hτ : 2 ≤ τ) :
    ∃ K : Set ℝ, Spectrum (ENNReal.ofReal τ) K
```

The stronger [`Random.ae_universal`](CantorSpectrum/Universal.lean) allows the parameters to be chosen **after** sampling the bits. With probability one, the same bit sequence works for every real $\tau\ge2$, every integer $n_1>\tau+2$ and every bijective listing of nonempty binary words. The resulting Cantor set can depend on these choices. For each such set the law holds for all arities, tuples and coefficients simultaneously. Use the [elementary build](#elementary-build-from-the-repository-root) to check these proofs.

## A recursion on finite words

[FiniteBits](CantorSpectrum/FiniteBits.lean) constructs the word of length n from the empty word by comparing two rational scores at each step. `Random.FiniteBits.rule_iff` characterizes the unique path satisfying this recursion. `unique_universal` proves that it works for every admissible exponent, initial index and listing simultaneously. [The checks](checks/FiniteBits.lean) include both the recurrence and the agreement of its output with [`Random.universalBits`](CantorSpectrum/Computable.lean). In [Greedy](CantorSpectrum/Greedy.lean) the next bit minimizes the sum of conditional probabilities of admitted finite tests. These test for blank blocks, [rational approximants](CantorSpectrum/CutScreens.lean) and [isolated approximate polynomial roots](CantorSpectrum/RootScreens.lean). [RootDetection](CantorSpectrum/RootDetection.lean) proves that a genuine relation would be detected. The definition is executable but enumerates very large finite sets. [The first two bits](checks/UniversalBits.lean) are evaluated by Lean. The theorem is stated by the finite score recurrence. It does not use a Turing machine encoding. No computation with the real input is needed to generate the common bits.

## Deterministic constructions

[OrbitSpectrum](adelic/OrbitSpectrum.lean) takes a nonintegral rational $A>1$ and a finite $\tau\ge6$ realized by a series with denominators $\lfloor A^{3^j}\rfloor$, a finite rational alphabet and infinite support. The theorem `Orbit.attainable` gives an explicit Cantor set with the same simultaneous law. The equivalent parameter condition in `Orbit.explicit` is that $t=2/\tau$ belongs to the ternary Cantor set and no shift of its digits $0,2$ is smaller than $t$.

In the block of indices $k^2\le j-1<(k+1)^2$, keep the first $k+1$ signs positive. Read the first $k$ ternary digits of $t$ backwards. A zero gives a minus sign precisely for paths beginning with word $k+1$ of the chosen listing. Theorems `Orbit.eight` and `Orbit.powers` specialize this to eight and to every $2\cdot 3^m$ with $m\ge1$.

### A simpler solution at six

For every nonintegral rational $A>1$ and every bijective listing of nonempty binary words, [`CantorSpectrum.explicit_six`](adelic/ExplicitSix.lean) proves the full statement for the image of the map

$$
\omega\longmapsto\sum_{j\ge1}\frac{\epsilon_j(\omega)}{\lfloor A^{3^j}\rfloor}.
$$

The sign is negative exactly when $j=2^t$ for $t\ge1$ and word number $t$ is a prefix of $\omega$. The image is homeomorphic to Cantor space and algebraically independent over $\overline{\mathbb Q}$. The same set works for all rational linear combinations simultaneously. In particular, for distinct points $x,y$ in this set,

$$
\mu(x)=2,\qquad \mu(x+y)=6,\qquad \mu(x-y)=+\infty.
$$

[`CantorSpectrum.spectrum_six`](adelic/ExplicitSix.lean) takes $A=3/2$ and proves `∃ K : Set ℝ, Spectrum 6 K` with no parameters. The [combined build](#combined-build-for-the-exact-spectrum) uses [reciprocal-floor-series at d343f2d](https://github.com/ixixi/reciprocal-floor-series/tree/d343f2dcde67bc1084c93f54c8e1b5e83f99f6e5) for both finite estimates.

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

The elementary build uses [reciprocal-floor-series at d343f2d](https://github.com/ixixi/reciprocal-floor-series/tree/d343f2dcde67bc1084c93f54c8e1b5e83f99f6e5). The exponent bound uses the product of the preceding denominators as a common denominator. The library also proves that the lower bound can be strict at integer bases.

## Integer bases

For any integer $A\ge2$ keep the signs above and take denominators $A^{d^j}$. For **every integer** $d\ge2$, `integer_spectrum` in [IntegerCase](CantorSpectrum/IntegerCase.lean) proves that the entire image is an algebraically independent Cantor set with exponents $\infty,d^2,d$ in the three cases of the law. In particular `DoublePower.spectrum` gives $\tau=4$ on the entire image for $d=2$.

[Lemma 8.2](CantorSpectrum/IntegerCase.lean) applies to any sequence $a(j)$ in a finite rational alphabet with infinite support. The exponent of $\sum_{j\ge1} a(j) A^{-2^j}$ is

- $2$ when only finitely many coefficients vanish (`DoublePower.full`).
- $4$ when infinitely many coefficients vanish and the zeros are eventually isolated (`DoublePower.isolated`).
- $\infty$ when the gaps between consecutive nonzero coefficients tend to infinity (`DoublePower.sparse`).

The two finite upper bounds use Hankel matrices supported on powers of two. For every $d\ge3$, [`PowerGap.exact_formula`](CantorSpectrum/PowerGap.lean) gives $\limsup_k d^{j_{k+1}-j_k}$ for any finite rational alphabet with infinitely many nonzero terms at positions $j_k$. The proof extends the companion library's argument at $d=3$ by comparing the final nonzero letter with the denominator of a partial sum. The signed construction satisfies the gap formula for all $d\ge2$ by `integer_path_gap`.

For any set of real numbers in which all differences of distinct points have infinite irrationality exponent, [Proposition 1.2](CantorSpectrum/DimensionZero.lean) proves Hausdorff dimension zero. In particular this holds for every set realizing the law.

## Scope of the verification

| Declaration in `CantorSpectrum` | What is proved |
|---|---|
| [`exponent_eq`](CantorSpectrum/Exponent.lean) | The supremum for infinitely many reduced fractions agrees with the supremum from `LiouvilleWith`. Rational scaling by a nonzero factor preserves it. |
| [`Random.lower`](CantorSpectrum/Random.lean) | For any shared bit sequence, the prescribed lower bound follows from irrationality of the integer linear combination. |
| [`Blocks.fiber_bound`](CantorSpectrum/Counting.lean) | For $u$ runs, coefficient bound $C\ge1$ and $Z$ zero-coefficient digits, at most $C^u2^Z$ strings yield a prescribed integer. |
| [`determinant_count`](CantorSpectrum/Determinant.lean) | For $0\le b<D$ at most $2H$ pairs $(b,p)$ satisfy $0<\lvert qb-Dp\rvert\le H$. |
| [`Random.ae_increment_pos`](CantorSpectrum/FairBits.lean) | For the fair product measure, almost surely every sufficiently late block has positive increment. |
| [`Random.summableTests_iff`](CantorSpectrum/FairBits.lean) | The probability tests are equivalent to summability of the exact proportions of excluded finite strings. |
| [`Random.corr_independent_all`](CantorSpectrum/Correction.lean) | Independence of the entire family of sparse corrections under eventual positivity of the block increments. |
| [`Random.ae_independent`](CantorSpectrum/CommonTranslation.lean) | Almost sure algebraic independence of the translated points over the algebraic numbers. |
| [`Random.prefix_estimate` and `Random.fair_summable`](CantorSpectrum/FairSpectrum.lean) | Excluded prefixes have geometrically decaying proportions and their probabilities are summable. |
| [`Random.ae_spectrum` and `spectrum_exists`](CantorSpectrum/FairSpectrum.lean) | The full simultaneous law almost surely for the common-bit model, and the corresponding existence theorem. |
| [`Random.ae_universal` and `Random.universal`](CantorSpectrum/Universal.lean) | Almost every sample works for all choices of $\tau$, initial value and listing at once. In particular, such a sample exists. |
| [`floor_sum` and `floor_difference`](CantorSpectrum/FloorLower.lean) | For any rational base greater than one, distinct pairs have sum exponent at least six and difference exponent infinity. |
| [`explicit_six`](adelic/ExplicitSix.lean) | For every nonintegral rational $A>1$, the image has spectrum six, including algebraic independence. |
| [`explicit_of_finite_estimates`](CantorSpectrum/FloorFamily.lean) | The finite block separation and prefix estimates in the arithmetic library suffice for the full law at six. |
| [`B6.classify`](CantorSpectrum/Series.lean) | At a rational base $A>1$, B6 transfers the ratio computation to the actual signed series. |
| [`explicit_cantor`](CantorSpectrum/Explicit.lean) | For a nonintegral rational $A>1$, B2 and B6 give the full law at six for the image of the signed reciprocal-floor series. |

**Common binary expansion.** Write each point as a common unsigned sum plus a sparse correction. [The corrections](CantorSpectrum/Correction.lean) are algebraically independent whenever all sufficiently late blocks contain a one. [The translation argument](CantorSpectrum/CommonTranslation.lean) then bounds the number of prefixes that can witness a polynomial relation. The [rational approximation count](CantorSpectrum/PrefixCount.lean) uses the last block that starts before the cutoff. It handles a partially observed block and separates exact dyadic matches from nonzero determinants. Both arguments include all possible tuples before taking probabilities.

**Explicit construction.** For a fixed tuple, the sign rows form a finite alphabet. `CantorSpectrum.coeff_frequent` ensures that every nonzero rational linear form detects infinitely many rows. Thus `FloorAdelic.prefix_estimate_rat` gives algebraic independence via `B2_of_prefix_estimate`. The same support calculation and `FloorAdelic.separation_rat` give the exact exponent via `B6_of_separation`. The two arguments meet in `explicit_of_finite_estimates`.

## Reproduction

### Combined build for the exact spectrum

From the repository root run

```bash
cd adelic
lake resolve-deps
lake exe cache get
lake build ExplicitSix JointObstruction SixReview.Challenge SixReview.Solution
lake env lean Verify.lean
```

This build uses Lean 4.35.0-rc3 for the Cantor sources, the floor-series library and the Subspace Theorem. The [manifest](adelic/lake-manifest.json) pins all dependencies. The [check](adelic/Verify.lean) prints the types and axiom lists of 17 declarations and tests the cases of six and eight at $A=3/2$.

With `leanexport` and `con-ron` installed, replay the proofs from `adelic/` with

```bash
out=$(mktemp)
mapfile -t names < <(awk '/^#print axioms/ {print $3}' Verify.lean)
lake env leanexport SixReview.Solution -- "${names[@]}" > "$out"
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
lake env lean checks/UniversalBits.lean
lake env lean -DwarningAsError=true checks/FiniteBits.lean
lake env lean -DwarningAsError=true checks/IntegerCase.lean
lake env lean checks/Verify.lean
```

[The audit](checks/Verify.lean) prints the types, definitions of the hypotheses and axiom lists for 89 declarations. The [integer-base checks](checks/IntegerCase.lean) cover 23 declarations.

For the independent statement comparison on Linux with bubblewrap, run

```bash
lake build SpectrumReview.Challenge SpectrumReview.Solution
lake env lean checks/Certificates.lean
lake comparator
```

The [standalone challenge](SpectrumReview/Challenge.lean) states the complete existence law for every real parameter, the prefix-ratio calculation and the explicit integer-base image for every integer ratio, including four at $d=2$. The [solution](SpectrumReview/Solution.lean) imports the proofs independently.

The [second challenge](adelic/SixReview/Challenge.lean) gives the explicit image at six and the joint spectrum for every integer alphabet size $m\ge2$ and nonintegral rational base above one. Its [solution](adelic/SixReview/Solution.lean) uses the combined build. Run `lake comparator` separately from `adelic/` after building those modules. Each challenge uses only mathlib, and only the statement templates contain proof placeholders.

## Use of AI

OpenAI Codex developed the Lean proofs, drafted the English manuscript and developed the sparse correction and finite counting proofs in Sections 3–5. No independent peer review or priority claim is implied.

## Publication and license

The [paper](https://doi.org/10.5281/zenodo.25584554) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code in this repository is licensed under [Apache-2.0](LICENSE). Dependencies retain their own licenses.
