# Methods, attribution and rights

**Maintainer** · GaP-Official

## Permission for new material

No new license is granted here for the original contributions to this repository, including the new exposition and tooling. Existing rights and permissions for upstream material remain in force. The license texts under `licenses/` document third-party terms and do not apply to this repository as a whole.

本仓库暂未对新写的代码、工具和文稿授予新的许可。已有上游内容保留各自的权利声明和许可。`licenses/` 中的文件仅说明相应第三方材料的许可范围。

## Reused work

- The adjacent-pair task, statement and Lean environment come from [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da), task `L-goldbach-linnik-adjacent-binary-exception-count` on the `goldbach` desk. Its [license](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/LICENSE) is Apache-2.0. The extension adapts the selection and transfer argument from the adjacent-pair development to a different exceptional set and proves a cumulative bound. The external project and its 23 community modules are referenced by version.
- Portions of the ordinary-column estimates adapt Michał Wroński's [HG-1169-Full, finite1169](https://doi.org/10.5281/zenodo.25476577), developed with ChatGPT (Codex, OpenAI), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Changes concern the number of factors, roughness cutoffs, truncations and integer translations. See the source comments in `BatchOrdClass`, `BatchOrdGram`, `BatchOrdMellin`, `BatchOrdRestore` and `BatchOrdShift`.
- Other portions adapt interval counting, variance and divisor arguments from [Goldbach Frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476), copyright 2026 the Goldbach Frontier authors, including Andrew D. Droll and contributors. See `BatchOrdClass`, `BatchOrdEnergy`, `BatchOrdMellin`, `BatchOrdRestore` and `BatchOrdShift` in the [source directory](lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/). The [Apache-2.0 terms](licenses/Apache-2.0.txt) and [upstream NOTICE](licenses/Goldbach-Frontier-NOTICE.txt) are included. Paths inside that NOTICE refer to the upstream project.
- The analytic input on twisted prime sums uses the [GRH project imported by the pinned environment](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Migrated/lsernau/grh-lean/grh_show_term). See its [NOTICE](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Migrated/lsernau/grh-lean/grh_show_term/NOTICE). Its sources and compiled artifacts are external dependencies.

## Computational methods and AI disclosure

GaP-Official directed the research questions and the scope of the extension. OpenAI GPT-6 working through Codex, including parallel agents, contributed substantially to the mathematical search, design of arguments, Lean implementation, certificate computations, debugging, verification tooling and drafting of the exposition. AI systems are tools and are not listed as authors.

The proof uses finite certificates for the sieve-weight integral. Their data and the Lean procedures that check them are in the source tree. [Appendix A](docs/adjacent.zh.md#app-a) identifies the certificate roots, analytic inputs and adapted lemmas. The integer computation does not infer an asymptotic bound by testing finitely many even numbers.

The formal checks cover Lean declarations in the documented environment. A reader assessing the mathematical argument should distinguish the results proved here from imported results, and the Lean proof terms from the accompanying prose. No endorsement by upstream authors is implied.
