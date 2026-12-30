# Methods, attribution and rights

**Maintainer** · GaP-Official

## Licenses and attribution

These grants apply to the original contributions for which the project can grant rights. Third-party material, including adaptations identified in source comments, retains its own notices and license terms.

| Material | License |
| --- | --- |
| Original code in [lean/](lean/) and [verify.py](verify.py) | [Apache License, Version 2.0](LICENSE) (SPDX `Apache-2.0`) |
| [Adjacent-pair paper](docs/adjacent.zh.md) and [all-exceptions paper](docs/all-even.zh.md) | [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) (SPDX `CC-BY-4.0`, [legal text](licenses/CC-BY-4.0.txt)) |

When sharing a paper or an adaptation, credit **GaP-Official**, link to the original paper and the license, retain applicable notices and indicate any changes. For a software citation, see [CITATION.cff](CITATION.cff). Its license field describes the software. The papers have a separate license.

## 许可范围与署名

本项目有权授权的原创 Lean 代码及 Python 核验工具采用 [Apache-2.0](LICENSE)。[相邻例外原稿](docs/adjacent.zh.md)和[全部例外推广稿](docs/all-even.zh.md)的原创文稿采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。第三方材料保留原有的许可和署名要求，具体来源见下文及源码中的注释。

分享论文或改编稿时，请署名 **GaP-Official**，附上原文与许可链接，保留适用的声明，并注明修改。软件引用元数据见 [CITATION.cff](CITATION.cff)，其中的许可字段适用于软件。

## Reused work

- The adjacent-pair task, statement and Lean environment come from [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da), task `L-goldbach-linnik-adjacent-binary-exception-count` on the `goldbach` desk. Its [license](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/LICENSE) is Apache-2.0. The extension adapts the selection and transfer argument from the adjacent-pair development to a different exceptional set and proves a cumulative bound. The external project and its 23 community modules are referenced by version.
- Portions of the ordinary-column estimates adapt Michał Wroński's [HG-1169-Full, finite1169](https://doi.org/10.5281/zenodo.25476577), developed with ChatGPT (Codex, OpenAI), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Changes concern the number of factors, roughness cutoffs, truncations and integer translations. See the source comments in `BatchOrdClass`, `BatchOrdGram`, `BatchOrdMellin`, `BatchOrdRestore` and `BatchOrdShift`.
- Other portions adapt interval counting, variance and divisor arguments from [Goldbach Frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476), copyright 2026 the Goldbach Frontier authors, including Andrew D. Droll and contributors. See `BatchOrdClass`, `BatchOrdEnergy`, `BatchOrdMellin`, `BatchOrdRestore` and `BatchOrdShift` in the [source directory](lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/). The [Apache-2.0 terms](LICENSE) and [upstream NOTICE](licenses/Goldbach-Frontier-NOTICE.txt) are included. Paths inside that NOTICE refer to the upstream project.
- The analytic input on twisted prime sums uses the [GRH project imported by the pinned environment](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Migrated/lsernau/grh-lean/grh_show_term). See its [NOTICE](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Migrated/lsernau/grh-lean/grh_show_term/NOTICE). Its sources and compiled artifacts are external dependencies.

## Computational methods and AI disclosure

GaP-Official directed the research questions and the scope of the extension. OpenAI GPT-6 working through Codex, including parallel agents, contributed substantially to the mathematical search, design of arguments, Lean implementation, certificate computations, debugging, verification tooling and drafting of the exposition. AI systems are tools and are not listed as authors.

The proof uses finite certificates for the sieve-weight integral. Their data and the Lean procedures that check them are in the source tree. [Appendix A](docs/adjacent.zh.md#app-a) identifies the certificate roots, analytic inputs and adapted lemmas. The integer computation does not infer an asymptotic bound by testing finitely many even numbers.

The formal checks cover Lean declarations in the documented environment. A reader assessing the mathematical argument should distinguish the results proved here from imported results, and the Lean proof terms from the accompanying prose. No endorsement by upstream authors is implied.
