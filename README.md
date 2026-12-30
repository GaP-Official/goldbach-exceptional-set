# A power saving for the binary Goldbach exceptional set

**Lean 4.36.0** · [中文说明](README.zh.md) · [Proof in Chinese](docs/all-even.zh.md) · [Reproduce](REPRODUCE.md) · [Credits and rights](RIGHTS.md)

An even integer is *exceptional* if it cannot be written as the sum of two primes. The primes may coincide. Write $B_X$ for the exceptional even integers in $[X,2X)$ and $E(X)$ for their count in $[4,X]$.

## Main result

In the pinned Lean environment, [`GoldbachAllEven.simultaneous`](lean/GoldbachCumulative.lean) proves that there are constants $0<\delta<1/9$ and $T$ such that, for every integer $X\ge T$,

$$
\max\{ |B_X|, E(X) \} \le X^{1/9-\delta}.
$$

In particular, $E(x)=o(x^{1/9})$ also holds for real upper limits. The proof gives no numerical value of $\delta$ or $T$. It allows exceptional integers to exist.

## Where the saving comes from

The adjacent-pair problem counts those $m$ for which both $m$ and $m+2$ are exceptional. Its reflection argument only needs the first condition. For a prime $p$ and an exceptional label $m$, the reflected integer $m-p$ cannot be prime. We select labels from **all** exceptional even integers and retain part of the strict inequality $\kappa+2\xi<1/9$ in the ordinary-column estimate. A dyadic induction preserves the exponent when passing to the cumulative count.

| Read or check | Entry point |
| --- | --- |
| Proof of the extension, including both endpoints | [Short mathematical proof](docs/all-even.zh.md) |
| Analytic estimates, sieve weights and finite certificates | [Full mathematical argument](docs/adjacent.zh.md) |
| Dyadic interval and label selection | [GoldbachAllEven.lean](lean/GoldbachAllEven.lean) |
| Cumulative count, joint theorem and real upper limits | [GoldbachCumulative.lean](lean/GoldbachCumulative.lean) |
| Original adjacent-pair statement | [LinnikAdjacentBinaryExceptionCount.lean](lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount.lean) |
| Recovering that statement from the extension | [AuditAllEven.lean](lean/AuditAllEven.lean) |

## What the checks establish

The two extension modules import the supporting results without importing the original adjacent-pair theorem. The [source manifest](proof-lock.json) fixes all 124 local Lean files and the 23 community modules used by the proof. Run `python verify.py` for a source and import check. See [the reproduction instructions](REPRODUCE.md) to run Lean.

The recorded local axiom checks cover [17 declarations for the extension](docs/AuditAllEven.txt) and [8 for the base argument](docs/AuditPackage.txt). They report only `propext`, `Classical.choice` and `Quot.sound`. The mathematical exposition is a separate account of the proofs. These checks do not constitute peer review.

**External analytic input.** Equation (2.9) in [§2.3 of the base argument](docs/adjacent.zh.md#sec-2) is the uniform twisted Mangoldt estimate provided by [FrontierTwistedMangoldtPrefix](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/EmberEdisonNumberTheory/FrontierTwistedMangoldtPrefix.lean). Its dependency chain uses the upstream formalization of GRH for Dirichlet L-functions. We use that result as supplied by the pinned project. The extension adds no GRH hypothesis to its statement.

## Citation and licenses

Please use [CITATION.cff](CITATION.cff) to cite the software and include the commit you used. To cite either paper, use its title, credit **GaP-Official** and link to the version you consulted.

- The original Lean code and Python verification tool are licensed under [Apache-2.0](LICENSE).
- The [base paper](docs/adjacent.zh.md) and [extension paper](docs/all-even.zh.md) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Third-party material retains its existing terms. See [methods, attribution and rights](RIGHTS.md) for details, including the role of AI. Maintained by **GaP-Official**.
