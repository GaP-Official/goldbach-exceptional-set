# 全部二元哥德巴赫例外偶数的九次根界

**GaP-Official** · [原文](https://github.com/GaP-Official/goldbach-exceptional-set/blob/main/docs/all-even.zh.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

除另有注明的第三方材料外，本文采用知识共享署名 4.0 国际许可协议。分享或改编时请保留署名、原文及许可链接，并注明所作修改。配套代码的许可与第三方来源见[说明](../RIGHTS.md)。

[《相邻二元哥德巴赫例外集的九次根界》](adjacent.zh.md) 的补充证明

## 1. 结论及其依赖

记 $B(m)$ 表示不存在素数 $p,q$ 使得 $m=p+q$，允许 $p=q$。定义

$$
\begin{aligned}
\mathcal B_X&=\{m\in\mathbb N:X\le m<2X,\ 2\mid m,\ B(m)\},\\
E(x)&=\#\{m\in\mathbb N:4\le m\le x,\ 2\mid m,\ B(m)\}.
\end{aligned}
$$

**定理**　存在固定实数 $0<\delta<1/9$ 和正整数 $T$，使得对所有整数 $X\ge T$，

$$
|\mathcal B_X|\le X^{1/9-\delta},\qquad E(X)\le X^{1/9-\delta}.
$$

因而 $|\mathcal B_X|^9\le X$，$E(X)^9\le X$，且对实数上限也有

$$
E(x)=o(x^{1/9})\qquad (x\to\infty).
$$

这里的 $\delta$ 和 $T$ 都是存在性结论。这个估计允许仍有例外偶数。

原稿的相邻起点集是 $\mathcal B_X$ 的子集。单凭这个子集的上界无法推出本定理。推广依据是原稿第 3 节实际使用的标签条件。若 $h$ 是标签，反射 $x\mapsto h-x$ 不会把素数送到素数，因为否则 $h=x+(h-x)$。这一步只需 $B(h)$。

以下沿用原稿定义 2.1 的普通列及第 3 节的选择与反射引理。普通列的构造见原稿第 4 至 13 节。它用到第 2.3 节的扭曲素数和估计 (2.9)。所用 Lean 工程通过 `FrontierTwistedMangoldtPrefix` 调用上游关于 Dirichlet $L$ 函数零点的结果，详见[原稿第 2 节](adjacent.zh.md#sec-2)。本补充稿不重新证明该上游结果。

## 2. 从全部例外偶数中取标签

普通列给出固定参数，满足 $\kappa,\xi>0$ 和 $\kappa+2\xi<1/9$。记

$$
\Delta=\frac19-\kappa-2\xi,\qquad
\rho=\min\left\{\frac{\xi}{8},\frac18,\frac{\Delta}{20}\right\},
\qquad \theta=\kappa+2\xi+10\rho.
$$

于是 $\rho>0$，$8\rho\le\xi$，$8\rho\le1$，而且

$$
0<\theta\le\frac19-\frac{\Delta}{2}<\frac19.
$$

与原稿第 3.1 节相比，把第三个上限改成 $\Delta/20$，保留了至少一半的指数余量。这不改变后面两次选择所需的正性与上界。

沿用原稿的轮模 $W=W(X)=X^{o(1)}$，置

$$
K=X^\kappa,\quad Y=X^\rho,\quad
R=\lfloor X^{1-2\xi}\rfloor,\quad D=\lfloor X^{1-\xi}\rfloor.
$$

取充分大的 $X$，使得 $W\le Y$，$Y\ge20$，$DW^{10000}\le X$。另由 $8\rho\le\xi$ 和 $8\rho\le1$ 得 $DY^8\le X$ 和 $Y^8\le X$。

假设 $|\mathcal B_X|>X^\theta$。按

$$
h\longmapsto\left(h\bmod W,\left\lfloor\frac h{R+1}\right\rfloor\right)
$$

将 $\mathcal B_X$ 分类。因为 $R+1>X^{1-2\xi}$，类数至多

$$
W\left(\left\lfloor\frac{2X}{R+1}\right\rfloor+1\right)
\le 3YX^{2\xi}\le X^{2\xi}Y^2 .
$$

右端乘以 $KY^8$ 恰为 $X^\theta$，所以某一类 $A$ 满足 $|A|>KY^8$。对任意 $h,h'\in A$，

$$
X\le h<2X,\quad 2\mid h,\quad B(h),\qquad
|h-h'|\le R,\quad W\mid h-h'.
$$

这正是 [`Walk.Labels`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/BatchWalkLabels.lean) 的全部条件。它们对子集仍然成立。

## 3. 反射论证中的量词顺序

为说明缩小 $\rho$ 后仍能使用原稿的反射引理，写出所需的参数顺序。对有限非空整数集 $U$，令 $p_i^U$ 为 $2^i$ 个独立差 $b-a$ 之和的分布，其中各 $a,b$ 在 $U$ 中独立均匀选取。记 $p_i^U$ 的最大值为 $a_i$，支集为 $S_i$。

1. 给定 $\rho$ 后，原稿第 3.1 至 3.2 节的选择引理 `Walk.choose` 先固定上界 $N$。反射估计所用的正整数次数为 $d_i=4\cdot 2^{i+1}$，随 $i$ 不减。取 $r=\min\{s,1,\rho/(2d_N)\}$。于是 $0<r$，$r/4\le s$，$r/4<1$，并且对所有 $i\le N$ 都有 $2rd_i\le\rho$。
2. 原稿第 3.3 至 3.8 节的反射引理 `Walk.reject` 给出整数 $n$。对每个固定的 $i\le N$ 和 $j\ge0$，当 $X$ 充分大时，不存在满足上述标签条件并且同时满足下式的非空 $U$，

$$
|U|\ge KY^6,\qquad
a_i|S_{i+1}|\le Y,\qquad
\big(a_j|S_{j+1}|\big)^\ell\le Y\quad(0\le\ell\le n).
$$

这里排除 $U$ 的矛盾是原稿 (3.17)。其中素数支集的互斥性由每个标签自身的 $B(h)$ 给出。

3. 把这个 $n$ 代回 `Walk.choose`，得到上界 $J$。对充分大的 $X$，从上节的 $A$ 可取得非空子集 $U$ 和 $i\le N,\ j\le J$，恰好满足上式。选取引理所需的直径上界由 $A\subset [X,2X)$ 保证。由于 $(i,j)$ 只在有限集合中取值，第二步的阈值可以统一取最大值。

两步结论矛盾。故对某个正整数 $T_0$ 和所有 $X\ge T_0$ 都有

$$
|\mathcal B_X|\le X^\theta.
$$

## 4. 累计计数和端点

为使小整数的处理统一，令 $F(X)$ 计入 $0\le m\le X$ 的全部例外偶数，包括 $0,2$。显然 $E(X)\le F(X)\le X+1$。置 $q=\lfloor X/2\rfloor$，$Y_0=q+1$。由于 $X<2Y_0$，

$$
F(X)\le F(q)+|\mathcal B_{Y_0}|.
$$

当 $X=2q+1$ 时，第二段恰好覆盖 $q+1$ 至 $X$。当 $X=2q$ 时，第二段还包括 $X+1$，故上界仍然成立。

取

$$
C_*=\max\left\{2T_0+2,\frac{2^\theta}{2^\theta-1}\right\}.
$$

用强归纳证明对每个整数 $X\ge1$ 有 $F(X)\le C_*X^\theta$。若 $X\le2T_0+1$，由 $F(X)\le X+1$ 即得。否则 $1\le q<X$ 且 $T_0\le Y_0\le X$。由 $C_*\le(C_*-1)2^\theta$ 和 $2q\le X$，

$$
\begin{aligned}
F(X)&\le C_*q^\theta+Y_0^\theta\\
&\le (C_*-1)(2q)^\theta+X^\theta\\
&\le C_*X^\theta.
\end{aligned}
$$

最后取 $\theta<b<1/9$。充分大的 $X$ 满足 $C_*\le X^{b-\theta}$，故 $E(X)\le F(X)\le X^b$，同时 $|\mathcal B_X|\le X^\theta\le X^b$。令 $\delta=1/9-b>0$ 即得定理。对实数 $x$，利用 $E(x)=E(\lfloor x\rfloor)$，有 $E(x)/x^{1/9}\le x^{-\delta}\to0$。$\square$

## 5. Lean 对照

| 结论 | 证明文件与定理 |
|---|---|
| 标签提取与区间指数余量 | [GoldbachAllEven.lean](../lean/GoldbachAllEven.lean) 中的 `AdjacentPair.Walk.transfer_all`、`GoldbachAllEven.block_saving` |
| 展开素数条件的区间界 | 同文件的 `GoldbachAllEven.interval` |
| 区间分割和不损失指数的求和 | [GoldbachCumulative.lean](../lean/GoldbachCumulative.lean) 中的 `count_split`、`sum_blocks` |
| 同一指数余量和同一阈值下的两条界 | 同文件的 `joint_saving`、`simultaneous` |
| 固定正指数节省及累计九次方界 | 同文件的 `cumulative_saving`、`E_saving`、`count_ninth`、`cumulative` |
| 整数及实数上限的小量界 | 同文件的 `E_littleO`、`E_real_littleO` |
| 从区间界推出相邻例外原题 | [AuditAllEven.lean](../lean/AuditAllEven.lean) 中的 `recover_adjacent` |

数学记号 $\theta$ 对应 `block_saving` 中的指数 `β`。推广直接导入八个支撑模块，其在原证明包内的依赖包含 119 个模块，不包含相邻例外定理的最终入口。区间与累计界共用一个 $\delta$ 和阈值 $T$，见 `GoldbachAllEven.simultaneous`。

[复现步骤](../REPRODUCE.md) 说明如何在锁定环境中编译源码并重做[公理检查](AuditAllEven.txt)。本稿与原稿均为计算机辅助证明的数学说明。Lean 校验的对象是源文件中的定理与证明项。
