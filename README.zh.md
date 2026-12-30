# 二元哥德巴赫例外集的九次根界与严格节省

[English](README.md) · [推广证明](docs/all-even.zh.md) · [原始论证与证书](docs/adjacent.zh.md) · [复现说明](REPRODUCE.md) · [来源与许可](RIGHTS.md)

称不能写成两个素数之和的偶数为**例外偶数**。这里允许两个素数相同。记 $B_X$ 为区间 $[X,2X)$ 内的例外偶数集合，$E(X)$ 为闭区间 $[4,X]$ 内的例外偶数个数。

## 主定理

存在同一个常数 $0<\delta<1/9$ 和阈值 $T$，对每个整数 $X\ge T$，

$$
\max\{|B_X|,E(X)\}\le X^{1/9-\delta}.
$$

[`GoldbachAllEven.simultaneous`](lean/GoldbachCumulative.lean) 给出了这一命题在锁定环境下的 Lean 证明。取实数上限也有 $E(x)=o(x^{1/9})$。证明没有算出 $\delta$ 和 $T$ 的具体数值。这个上界容许例外存在，不能推出强哥德巴赫猜想。

## 为什么可以推广

原题统计 $m$ 与 $m+2$ 都是例外偶数的起点。证明中的反射只使用了 $m$ 本身的例外性质。对任意素数 $p$，若 $m-p$ 也是素数，就与 $m$ 无两素数表示矛盾。因此可以直接从全部例外偶数中提取标签。

分组选参保留了原估计 $\kappa+2\xi<1/9$ 的一部分严格余量。再把 $[0,X]$ 分为下半段和从 $\lfloor X/2\rfloor+1$ 开始的区间，用强归纳求和，即可得到累计计数的严格节省。

## 阅读和核验

| 内容 | 文件 |
| --- | --- |
| 全部例外偶数的证明 | [中文补充稿](docs/all-even.zh.md) |
| 相邻例外原题的解析估计及有限计算 | [中文原稿](docs/adjacent.zh.md) |
| 标签提取与区间界 | [GoldbachAllEven.lean](lean/GoldbachAllEven.lean) |
| 累计界和同一指数节省 | [GoldbachCumulative.lean](lean/GoldbachCumulative.lean) |
| 原题命题与证明 | [LinnikAdjacentBinaryExceptionCount.lean](lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount.lean) |
| 用推广结果推回原题 | [AuditAllEven.lean](lean/AuditAllEven.lean) |

直接执行 `python verify.py` 可核对 124 个 Lean 文件的内容及导入关系。完整 Lean 检查见[复现说明](REPRODUCE.md)。推广引用了原包 119 个支撑模块，不依赖相邻例外的最终定理。

[原题 8 项](docs/AuditPackage.txt)与[推广 17 项](docs/AuditAllEven.txt)本地公理检查均只列出 `propext`、`Classical.choice`、`Quot.sound`。Lean 核验的是形式化命题与证明项，纸面论证需要读者另行评阅。

**上游输入**　[原稿第 2.3 节](docs/adjacent.zh.md#sec-2) 的式 (2.9) 来自 [FrontierTwistedMangoldtPrefix](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/EmberEdisonNumberTheory/FrontierTwistedMangoldtPrefix.lean)。该估计使用上游工程中关于 Dirichlet $L$ 函数的 GRH 形式化结果。推广沿用这个依赖，主定理的类型没有额外的 GRH 假设。

## 引用与许可

引用软件时，请使用 [CITATION.cff](CITATION.cff) 并注明所用的提交版本。引用论文时，请列出论文标题、署名 **GaP-Official**，并附上所阅版本的链接。

- 原创 Lean 代码和 Python 核验工具采用 [Apache-2.0](LICENSE)。
- [原题论文](docs/adjacent.zh.md)和[推广论文](docs/all-even.zh.md)采用 [知识共享署名 4.0 国际许可协议（CC BY 4.0）](https://creativecommons.org/licenses/by/4.0/deed.zh-hans)。

第三方材料保留原有许可。维护者为 **GaP-Official**。改写来源、许可范围与 AI 参与说明见[来源与许可](RIGHTS.md)。
