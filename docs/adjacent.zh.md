# 相邻二元哥德巴赫例外集的九次根界

**一份带可复核证书的计算机辅助证明**

**GaP-Official** · [原文](https://github.com/GaP-Official/goldbach-exceptional-set/blob/main/docs/adjacent.zh.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

除另有注明的第三方材料外，本文采用知识共享署名 4.0 国际许可协议。分享或改编时请保留署名、原文及许可链接，并注明所作修改。配套代码的许可与第三方来源见[说明](../RIGHTS.md)。

**摘要**　若偶数 $m$ 和 $m+2$ 都不能写成两个素数之和，就称 $m$ 为一个相邻例外起点。本文证明，在每个充分大的二进区间 $[X,2X)$ 中，这样的起点至多有 $X^{1/9}$ 个。证明构造一个在所用窗口内仅支撑在无小素因子整数上的带符号权。它在素数上取规定值，在合数上的平均绝对质量严格小于一，并且在足够大的平移集上均值稳定。反射 $x\mapsto h-x$ 把一个不能表示为两素数之和的标签 $h$ 变成素数支集之间的互斥条件。迭代反射把这条逐点约束与上述严格不等式联系起来。严格余量由有限个有理数证书给出，平移估计中较长的因子乘积则用 Kloosterman 和与整数矩阵上的二次型处理。

> **阅读说明**　本文按数学依赖重新组织论证。第 2.3 节列明扭曲素数和估计及其与广义黎曼猜想的关系。第 4 节给出有限整数计算的规则，附录 A 列出证书和外部定理的源码位置。完整逐式推导和大规模数据保存在文末索引所指的 Lean 源文件中。

## 目录

**目标与反射论证**

- [1. 定理和证明的组织](#sec-1)
- [2. 三个基本对象](#sec-2)
- [3. 从普通列到漏点界](#sec-3)

**筛权的存在与构造**

- [4. 严格小于一的积分估计](#sec-4)
- [5. 筛权的构造与平移均值](#sec-5)

**长列的方差与换位**

- [6. 从平移方差到 Kloosterman 和](#sec-6)
- [7. 换位、分块与九次根指数](#sec-7)

**射影大筛与换尖点**

- [8. 逐轨道的射影大筛](#sec-8)
- [9. 逐素数迹与换尖点](#sec-9)

**模数和估计与总合并**

- [10. 由两扇实矩阵窗还原模数和](#sec-10)
- [11. 行列式的两次有限变换](#sec-11)
- [12. 约分中心的能量和级平均](#sec-12)
- [13. 两侧合并与原定理的证明](#sec-13)

**核验资料**

- [附录 A　如何核对这份证明](#app-a)

<a id="sec-1"></a>

## 1. 定理和证明的组织

### 1.1 原命题

对 $m\in\mathbb N$，记

$$
 B(m)\quad\Longleftrightarrow\quad
 \nexists\,p,q\in\mathbb P\ \text{使得}\ m=p+q.
$$

允许 $p=q$。对正整数 $X$，定义

$$
 A_X=\{m\in\mathbb N:X\le m<2X,\ 2\mid m,\ B(m),\ B(m+2)\}.
$$

**定理 1**　存在 $T\in\mathbb N$，对每个整数 $X\ge T$ 都有

$$
 \boxed{\quad |A_X|^9\le X.\quad}
 \tag{1.1}
$$

只要求起点 $m$ 落在半开区间里。特别地，$m=2X-2$ 时，第二次检验发生在 $2X$。结论中没有隐含常数，也没有 $X^\varepsilon$ 的损失。

### 1.2 为什么考虑平移和反射

对任何 $h\in A_X$，若 $x$ 和 $h-x$ 都是正整数，则

$$
 \mathbf 1_{\mathbb P}(x)\,\mathbf 1_{\mathbb P}(h-x)=0.
 \tag{1.2}
$$

连续作两次反射，得到

$$
 x\ \longmapsto\ h-x\ \longmapsto\ k-(h-x)=x+(k-h).
$$

因此，一批真实例外同时存在，就给出了许多彼此相关的平移。若直接估计每个标签的素数表示数，会丢掉两次反射之间共用一个端点的信息。下面保留同一批标签，先在它们内部选择两个反射长度，再处理由这些路径定义的平均。

证明的第二个观察涉及归一化后的素数指标 $P$。若带符号权 $V$ 在素数上取值与 $P$ 一致，而合数部分满足 $\mathbb E|V-P|\le 1-\eta$，则在 $\mathbb EP=1+o(1)$ 的区间上，

$$
 \mathbb E V\ \ge\ \mathbb EP-\mathbb E|V-P|
 \ \ge\ \eta-o(1).
$$

这说明为何下文的计算必须给出一个**严格小于一**的上界。仅证明某个积分有界，或者得到 $1+o(1)$，都不能提供反射论证所需的正余量。

### 1.3 两处决定结论的严格不等式

读者可以先核对两个决定证明成败的量。

- **积分余量。** 在截止点 $1/9$，第 4.10 节的有理计算给出理想权的合数积分至多为 $0.999773211$，这里已向上取整。因而仍有空间把分段函数换成有限矩形，并将截止点略向左移。后两步只保留余量为正的结论。
- **指数余量。** 若一列的两个因子组长度为 $X^u,X^v$，记 $j=2(u+v)-1$。第 7.4 节出现的关键指数是 $j+3v-1-\kappa$。长列条件给出 $j+3v-1\le1/9-\delta$。取 $\kappa>1/9-\delta/10$，就能获得负指数。这让平移平均所需的标签数严格低于 $X^{1/9}$，给第 3 节的两次选取留出空间。

两种余量解决不同的问题。前者给出反射论证中的正下界，后者让误差在同一组标签上趋于零。

### 1.4 证明顺序

1. 第 2 节精确定义要构造的权、因子单纯形上的积分和使用的扭曲素数和估计。
2. 第 3 节证明，若能构造这样的权，则 $|A_X|^9>X$ 会导致矛盾。这里从双漏集合选出起点后，只再使用 $B(h)$。所以不用假定另一个端点仍在原区间内。
3. 第 4 节在素因子对数份额的单纯形上构造一族矩形，使所有合数类型的绝对质量之和严格小于一。
4. 第 5 节把这些矩形转成整数上的权，同时建立需要的均值估计。较长的矩形需要一条独立的平移估计。
5. 第 6 节起证明这条平移估计。先把整除条件的方差转成模数平均，再用有限射影空间上的正二次型、换基和指数估计给出幂次节省。最后代回第 5 节和第 3 节。

<a id="sec-2"></a>

## 2. 三个基本对象

下文 $e(t)=\exp(2\pi i t)$，$\log$ 表示自然对数，$\varphi$ 是欧拉函数，$\Lambda$ 是冯·曼戈尔特函数，$\tau(n)$ 是正因子个数。有限非空集合上的 $\mathbb E$ 表示均匀平均，另给概率分布时则按该分布取均值。$\lfloor t\rfloor_+=\max(0,\lfloor t\rfloor)$。区间中的求和变量都取整数。

### 2.1 轮模与普通列

令

$$
 z_X=\left\lfloor\frac{\log X}{(\log\log X)^2}\right\rfloor_+,\qquad
 W=W(X)=\prod_{p\le z_X}p,\qquad
 \lambda_X=\frac{\varphi(W)}{W}\log X.
$$

$W$ 无平方因子，且 $W=X^{o(1)}$。最后一点由 $\log W\le z_X\log z_X$ 即得。置 $P(x)=\lambda_X\mathbf1_{\{|x|\in\mathbb P\}}$。对整数 $a,l,r$，记

$$
 G=G_W(a;l,r)=\{x\in\mathbb Z:l\le x\le r,\ x\equiv a\bmod W\}.
$$

只考虑满足下列条件的窗口

$$
 X\le 4l,\qquad 4r\le 7X,\qquad X\le5(r-l),\qquad (a,W)=1.
 \tag{2.1}
$$

**定义 2.1（普通列）**　存在六个常数 $\kappa,s,C,\eta,\gamma,\xi>0$，其中

$$
 \kappa+2\xi<\frac19,
 \tag{2.2}
$$

使得对每个 $\varepsilon>0$、每个充分大的 $X$ 以及每个满足

$$
 D W^{10000}\le X,\qquad D\le X^{1-\xi}
$$

的非负整数 $D$，存在函数 $V:\mathbb Z\to\mathbb R$，同时满足下面三条。沿用形式化证明中的编号 O2 和 O5，便于查阅。

**支集与上界**　对每个满足 $X/8\le x\le2X$ 的整数 $x$，有 $|V(x)|\le C\lambda_X$，并且若 $V(x)\ne0$，则 $x$ 没有不超过 $X^s$ 的素因子。

**平移均值（O2）**　对每个满足 (2.1) 的窗口和每个集合 $S\subset[-D,D]\cap W\mathbb Z$，只要 $|S|\ge X^\kappa$，就有

$$
 \mathbb E_{x\in G}
 \left|\mathbb E_{d\in S}V(x-d)-\gamma\right|\le\varepsilon.
 \tag{2.3}
$$

**单窗口估计（O5）**　在上述每个窗口上，

$$
 \left|\mathbb E_G P-1\right|\le\varepsilon,\qquad
 \left|\mathbb E_G V-\gamma\right|\le\varepsilon,\qquad
 \mathbb E_G |V-P|\le 1-\eta.
 \tag{2.4}
$$

这里固定六个常数之后才能给出精度 $\varepsilon$。函数 $V$ 可以依赖 $\varepsilon,X,D$，同一个 $V$ 必须适用于全部窗口和全部合格平移集。特别地，选取标签之后不可以重新调整 $\eta$。

### 2.2 标记素因子和积分

设 $n=p_1\cdots p_k$，其中 $p_1<\cdots<p_k$ 为素数。置 $x_i=\log p_i/\log n$。若最小份额大于 $s$，则这些份额组成的向量满足

$$
 s<x_1<\cdots<x_k,\qquad \sum_{i=1}^{k}x_i=1.
$$

用 $\Delta_k(s)$ 表示这个域。积分坐标取 $x_1,\dots,x_{k-1}$，最后一个坐标由总和决定。定义

$$
 d\mu_k(x)=\frac{dx_1\cdots dx_{k-1}}{x_1\cdots x_k}.
 \tag{2.5}
$$

这里取独立坐标上的勒贝格测度。因已固定严格次序，积分前不再乘 $1/k!$。

一列 $c$ 由维数 $1\le n_c\le5$、有理端点的闭矩形 $R_c=\prod_{i=1}^{n_c}[a_i,b_i]$ 和实系数 $\alpha_c$ 组成，其中 $0<a_i<b_i<1$。对有限列族 $\mathcal C$（允许重复），记

$$
 \begin{aligned}
 M_c(x)
 &=\mathbf 1_{\{n_c<k\}}
   \sum_{1\le i_1<\cdots<i_{n_c}\le k}
   \mathbf 1_{R_c}(x_{i_1},\ldots,x_{i_{n_c}}),\\
 F_{\mathcal C}(x)&=1+\sum_{c\in\mathcal C}\alpha_c M_c(x),\\
 \mathcal T(s,\mathcal C)&=\sum_{k=2}^{9}\int_{\Delta_k(s)}
                     |F_{\mathcal C}(x)|\,d\mu_k(x).
 \end{aligned}
 \tag{2.6}
$$

标记必须留下非空补集。于是 $k=1$ 时总有 $F_{\mathcal C}=1$。当 $1/10<s<1/9$ 时，所有份额均大于 $s$ 的向量最多有九项。

**定义 2.2（可用列）**　固定 $\delta>0$。在整个矩形 $R_c$ 上，令 $w=\sum_i x_i$。若恒有 $2w+\delta\le 10/9$，称为短列。长列要求存在一个对整个矩形都有效的非空真子集 $t\subsetneq\{1,\ldots,n_c\}$。置

$$
 v=\sum_{i\in t}x_i,\qquad u=w-v,\qquad j=2w-1,\qquad h=v-j.
$$

长列应在整个矩形上满足

$$
 \begin{aligned}
 &5/9+\delta\le w\le23/36-\delta,\qquad
       \delta\le h\le1/6-\delta,\\
 &v+\delta\le11/36,\qquad j+3v+\delta\le10/9,\\
 &j+\delta\le u,\qquad h+\delta\le x_i\quad(i\in t).
 \end{aligned}
 \tag{2.7}
$$

短列或长列统称可用列。

**命题 2.3（积分证书）**　存在有限列族 $\mathcal C$ 和 $\delta>0$，每个列都对这一 $\delta$ 可用，并且

$$
 1/9-\delta<s<1/9\quad\Longrightarrow\quad
 \mathcal T(s,\mathcal C)<1.
 \tag{2.8}
$$

第 4 节给出证明。这里必须用同一族列覆盖靠近 $1/9$ 的整个左邻域。这样，构造列之后还可以根据长列估计选择 $s$。

### 2.3 扭曲的素数和

使用下述已在所引模块中证明的结果。存在绝对常数 $K_0>0$，对每个 $q\ge1$、模 $q$ 的 Dirichlet 特征 $\chi$、实数 $\tau$ 以及 $y\ge2$，

$$
 \left|
 \sum_{n\le y}\Lambda(n)\chi(n)n^{-i\tau}
 -\mathbf1_{\{\chi=\chi_0\}}
       \frac{y^{1-i\tau}}{1-i\tau}
 \right|
 \le K_0\sqrt y\,\log^2\!\bigl(2qy(|\tau|+2)\bigr).
 \tag{2.9}
$$

$\chi_0$ 是主特征。求和从 $1$ 到 $\lfloor y\rfloor$，右侧主项使用实数 $y$。估计对非本原特征同样成立，且常数对模数与高度一致。在 Lean 版本中，(2.9) 由 `Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix` 提供。这一输入的强度需要特别说明。在 [`TwistedMangoldtReal.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/EmberEdisonNumberTheory/FrontierTwistedMangoldtPrefix/Goldbach/TwistedMangoldtReal.lean) 中，`real_primitive` 调用了仓库所附 [`Main.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean) 的 `LFunction_eq_zero_re`，即 Dirichlet $L$ 函数临界带内的零点实部均为 $1/2$。本文把它作为外部工程提供的定理使用。只阅读本文而不核对该上游工程时，应把以下论证理解为从 (2.9) 及所列外部结果推出定理 1。

<a id="sec-3"></a>

## 3. 从普通列到漏点界

假设定义 2.1 的普通列存在。以下简写 $E_S=\mathbb E_S$，无下标时由上下文指定平均的范围。我们将从相邻例外起点集 $A_X$ 中选出一个标签集 $U$，在两个互为反射的等差数列上考察随机反射 $x\mapsto h-x$，其中 $h$ 在 $U$ 上均匀抽取。每个 $h$ 都无两素数表示，所以反射把素数送到素数集之外。由此将构造一个取值在 $[0,1]$ 的函数，它保留几乎全部素数质量，平均值却至多略大于 $1/2$。关键是证明普通列在这个函数下仍有预期的平均值。这一步要用两个可以分别选取的反射步数。

### 3.1 漏点和两种位移分布

固定 第 2 节 的 $\kappa,s,C,\eta,\gamma,\xi$，取

$$
\rho=\min\left\{\frac{\xi}{8},\frac18,\frac{1/9-\kappa-2\xi}{10}\right\}>0,
\qquad Y=X^\rho,\qquad K=X^\kappa,
$$

$$
R=\lfloor X^{1-2\xi}\rfloor,\qquad D=\lfloor X^{1-\xi}\rfloor.
$$

这里及下文只考虑充分大的整数 $X$。由 $W=X^{o(1)}$ 有

$$
W\le Y,\qquad DW^{10000}\le X,\qquad DY^8\le X,\qquad Y^8\le X.
\tag{3.1}
$$

对任意预先固定的 $u$ 都有 $2^{u+1}R\le D$。

假设 $|A_X|^9>X$。按起点 $h$ 的两个整数

$$
h\bmod W,\qquad \left\lfloor\frac{h}{R+1}\right\rfloor
$$

分类。类数至多 $W(2X/(R+1)+1)\le X^{2\xi}Y^2$。由于 $\kappa+2\xi+10\rho\le1/9$，存在一类 $A$ 满足

$$
|A|\ge KY^8,\qquad |h-h'|\le R,\qquad W\mid h-h'\quad(h,h'\in A).
\tag{3.2}
$$

$A$ 中各数都在 $[X,2X)$ 内。下文只需每个 $h\in A$ 本身无两素数表示，这由 $h\in A_X$ 直接给出。

对有限非空整数集 $S$，令 $p_u^S$ 为下列随机整数的分布，所有 $a_t,b_t$ 独立且在 $S$ 上均匀分布，

$$
\sum_{t=1}^{2^u}(b_t-a_t).
$$

记 $D_u^S$ 为其支集，$A_u^S=\max_z p_u^S(z)$。上标明确时省去。则 $p_{u+1}=p_u*p_u$，$D_{u+1}=D_u+D_u=D_u-D_u$，且

$$
A_{u+1}\le A_u\le A_0=1/|S|.
$$

这里 $mG$ 表示 $m$ 个 $G$ 的和集。

我们需要如下选择结论。先给定 $\rho$ 即可固定整数 $N$。以后任给正整数 $d$，可再固定整数 $J$，使充分大 $X$ 时能从 (3.2) 取出 $U\subseteq A$ 和 $i\le N,\ j\le J$，满足

$$
|U|\ge KY^6,\qquad
A_i^U|D_{i+1}^U|\le Y,\qquad
\big(A_j^U|D_{j+1}^U|\big)^l\le Y\quad(0\le l\le d).
\tag{3.3}
$$

第一种分布用来控制筛权所需的矩数。第二种分布要承受次数至多 $d$ 的乘积。这个次数会依赖筛权，所以 $N$ 必须先于 $d$ 确定。

### 3.2 容器选择

我们先证明一个分布集中时的提取引理。设 $p$ 是有限支集上的概率分布，$a=\max_x p(x)$，$0<t\le1$。若四个独立样本之和有某个取值 $z$ 的概率至少为 $9ta$，则存在整数集 $G$ 满足

$$
p(G)\ge t,\qquad |G-G|t^{13}a\le1.
\tag{3.4}
$$

令 $M$ 为使 $(p*p)(z-u)\ge ta$ 的 $u$ 的集合，限制在两样本和的支集上。显然 $|M|ta\le1$。以下期望的变量独立服从 $p$。记

$$
L(x,y)=1_{\{x+y\in M\}},\qquad c(x,w)=E_y L(x,y)L(w,y).
$$

因为 $(p*p)(v)\le a$，把四样本和的概率按前两项的和是否属于 $M$ 分开，得到 $9ta\le a E_{x,y}L(x,y)+ta$。故 $E_{x,y}L(x,y)\ge8t$。再令

$$
b(x,y)=E_w L(w,y)1_{\{c(x,w)<t^4\}} .
$$

换序得 $E_{x,y}L(x,y)b(x,y)\le t^4$，于是满足 $L(x,y)=1$ 且 $b(x,y)>t$ 的样本质量至多 $t^3$。可以固定 $y$，使

$$
G=\{x\in D_p:L(x,y)=1,\ b(x,y)\le t\},\qquad p(G)\ge6t,
$$

其中 $D_p$ 表示 $p$ 的支集。给定 $x,w\in G$，在 $G$ 中除去 $c(x,v)<t^4$ 或 $c(w,v)<t^4$ 的 $v$，总共至多损失 $2t$。故

$$
E_v c(x,v)c(w,v)\ge t^9 .
$$

置 $r_M(u)=\sum_{y\in M}1_{\{y+u\in M\}}$，$F_M(h)=\sum_u r_M(u)r_M(u+h)$。由 $c(x,v)\le a r_M(v-x)$，上式左边至多 $a^3F_M(x-w)$。每个 $h\in G-G$ 取一对代表，再用 $\sum_h F_M(h)=|M|^4$，得到

$$
|G-G|t^9\le a^3|M|^4\le a^{-1}t^{-4},
$$

即 (3.4)。

在 (3.4) 中，$t\le |G|a$ 且 $|G|\le|G-G|$。于是

$$
|mG-mG|a
\le \left(\frac{|G-G|}{|G|}\right)^{2m}|G|a
\le t^{-(28m+13)}.
\tag{3.5}
$$

第一个不等式是普吕内克–鲁萨不等式的一个特例。这里给出所需的短证。取非空 $B\subseteq G$ 使 $\lambda=|B-G|/|B|$ 最小。对任意有限集 $C'$ 有 $|B-G+C'|\le\lambda|B+C'|$。事实上逐个加入 $c\in C'$，设先前已加入的集合为 $C''$，记 $B'=\{b\in B:b+c\in B+C''\}$。左边新添至多 $|B-G|-|B'-G|$ 项，右边新添 $\lambda(|B|-|B'|)$，由最小性即得。迭代给出 $|B-mG|\le\lambda^m|B|$。对每个 $h\in mG-mG$ 固定 $h=u_h-v_h$，则 $(h,b)\mapsto(b-u_h,b-v_h)$ 为单射，故 $|mG-mG||B|\le |B-mG|^2$，这就证明了 (3.5)。

若 $p=p_u^S$，在样本表达式中保留一个正号项，固定其余各项。由平均原理，可得 $S'\subseteq S$ 和平移量 $c$，使

$$
|S'|\ge t|S|,\qquad S'-c\subseteq G.
\tag{3.6}
$$

于是对任意非空 $V'\subseteq S'$，都有 $D_v^{V'}\subseteq 2^vG-2^vG$。这使 (3.5) 对全部后续子集同时有效。

接下来证明一个对再次取子集稳定的结论。任给 $\lambda_0>0$，存在 $\sigma>0$ 和整数 $N$，使充分大 $X$ 时，每个直径至多 $X$ 的有限非空集 $A$ 都含非空集 $S$，满足 $|A|\le X^{\lambda_0}|S|$，且有一个 $i\le N$ 使

$$
A_i^{V'}|D_{i+1}^{V'}|\le X^{\lambda_0}
\quad\left(V'\subseteq S,\quad |S|\le X^\sigma |V'|\right).
\tag{3.7}
$$

为此固定整数 $b\ge1$，对 $k\ge0$ 归纳。称 $A$ 在 $N$ 层以内有上界 $Q$，若对一切非空 $V'\subseteq A$ 及 $0\le v\le N$ 均有 $|D_{v+1}^{V'}|\le Q$。证明存在 $N_k$，使充分大 $Z$ 时，只要 $A$ 在 $N_k$ 层以内有上界 $Z^{bk}$，即可取 $|A|\le Z^{2k}|S|$ 的非空子集 $S$ 以及 $i\le N_k$，满足

$$
A_i^{V'}|D_{i+1}^{V'}|\le Z^{b+1}
\quad\left(V'\subseteq S,\quad |S|\le Z |V'|\right).
\tag{3.8}
$$

$k=0$ 时取 $N_0=i=0$ 和 $S=A$。从 $k$ 到 $k+1$，置

$$
L_0=28\cdot2^{N_k+1}+13,\qquad
u=4L_0bk,\qquad N_{k+1}=\max(N_k,u),\qquad t=Z^{-1/L_0}.
$$

取 $Z$ 充分大，使 $(9t)^2\le t$。若 (3.8) 对 $S=A,i=u$ 成立，归纳步已证。否则有 $V'\subseteq A$，$|A|\le Z|V'|$，写 $a_v=A_v^{V'}$，由覆盖上界得到

$$
a_u Z^{bk}> Z,\qquad a_u>t^{L_0bk}.
$$

若 $bk=0$ 这已不可能。否则必有某个 $v\le u$ 满足 $a_{v+2}\ge9ta_v$，因为每隔两层都按更小比例下降会给出 $a_u\le(9t)^{2L_0bk}\le t^{L_0bk}$。对 $p_v^{V'}$ 应用 (3.4) 至 (3.6)，得到 $S'\subseteq V'$，且 $|A|\le Z^2|S'|$。任取非空 $T'\subseteq S'$ 和 $w\le N_k$，有

$$
|D_{w+1}^{T'}|a_u\le |2^{w+1}G-2^{w+1}G|a_v\le t^{-L_0}=Z .
$$

故 $S'$ 在 $N_k$ 层以内有上界 $Z^{bk}$。应用归纳假设，大小损失至多再乘 $Z^{2k}$，完成归纳。

现取整数 $k>3/\lambda_0$，$b=2k$，$\sigma=1/k^2$，$Z=X^\sigma$。初始上界 $Z^{bk}=X^2$ 成立，因为所需的每个支集都在 $[-2^{N_k+1}X,2^{N_k+1}X]$ 内，$N_k$ 已固定。又 $\sigma(2k+1)\le\lambda_0$，从而得到 (3.7)。

先以 $\lambda_0=\rho$ 应用 (3.7)，确定 $\sigma,N$。给定 $d$ 后，再以 $\lambda_0=\min(\sigma,\rho/(d+1))$ 对所得的 $S$ 应用一次，确定第二次的层数上限 $J$ 和子集 $U$。第二次取子集仍在第一次保证的范围内，且两次大小损失各至多 $Y$。两次的 (3.7) 合起来就是 (3.3)。

### 3.3 真实反射与矛盾所需的测试函数

写

$$
q_i=4\cdot2^{i+1},\qquad
\alpha=\min\{s,1,\rho/(2q_N)\},\qquad
C_0=1+\exp(-\gamma_E),\qquad
B=2+(C+1)\frac{16C_0}{\alpha}+2\gamma ,
$$

其中 $\gamma_E$ 是欧拉常数。由此 $B\ge2$，且 $2\alpha q_i\le\rho$ 对所有 $i\le N$ 成立。现可取

$$
\tau=\frac{\eta}{4(4+\gamma)},\qquad
k>\frac{4\gamma}{\eta},\qquad n>\frac{8kB}{\eta},\qquad d=n+k ,
\tag{3.9}
$$

其中 $k,n$ 为整数。按 (3.3) 取 $U,i,j$。以下取 $X$ 足够大，使 $2^{u+1}R\le D$ 对 $u\le\max(N,J)$ 同时成立。

固定 $h_0\in U$。取 $a$ 使 $a,h_0-a$ 均与 $W$ 互素。对每个奇素因子 $p\mid W$，避开 $0,h_0$ 所在的至多两个剩余类即可。模 $2$ 时因 $h_0$ 为偶数可取奇数。中国剩余定理给出所需的 $a$。取

$$
l=\lceil X/4\rceil,\qquad r=\lfloor 47X/100\rfloor,\qquad
I_0=\{x\in[l,r]\cap\mathbb Z:x\equiv a\pmod W\},\qquad
I=I_0\cup(h_0-I_0).
$$

两个数列互不相交，因为 $2r<h_0$。二者都在 $[X/4,7X/4]$ 内，区间长度至少 $X/5$，各有至少 $X/(10W)$ 项，均满足 (2.1)。令 $E=E_I$，$\chi=1_I$，取 $\beta=Y^{-4}$。同时去掉两个数列各自离区间端点不足 $D$ 的点，去掉的比例至多

$$
2D\frac{10W}{X}\le\beta .
$$

在剩下的每个 $x$ 上，只要 $W\mid v$ 且 $|v|\le D$，就同时有 $x+v,\ h_0-(x+v)\in I$。这个例外集与随后用到的位移个数无关。

在这个双窗口上定义反射算子

$$
Tf(x)=E_{h\in U}\chi(h-x)f(h-x).
$$

函数都定义在 $\mathbb Z$ 上，内积和二次范数只看它们在 $I$ 上的限制，记 $\langle f,g\rangle=E(fg)$，$\|f\|_2^2=E(f^2)$。每个反射在允许的点对上是对合，故 $T$ 自伴。它保持非负性，$0\le T1\le1$，$E(T1)\ge1-\beta$。点态柯西不等式给出 $(Tf)^2\le T(f^2)$，再取平均即得 $\|Tf\|_2\le\|f\|_2$。它也不增加上确界范数。

将 第 2 节 的归一化素数列和普通列都截在 $[X/8,2X]$ 上，其余点置零，分别记为 $P,V$，令 $F=V-\gamma$。因为 $8D\le X$，在 $x\in I$、$|v|\le D$ 的所有 $x-v$ 上截断不改变列值。于是对给定的普通列精度 $\varepsilon$，由 (2.4) 及 (2.3) 分别有

$$
|EP-1|\le\varepsilon,\qquad |EV-\gamma|\le\varepsilon,\qquad
E|V-P|\le1-\eta,
\tag{3.10}
$$

$$
E\left|E_{v\in S} F(x-v)\right|\le\varepsilon
\quad\left(S\subseteq[-D,D]\cap W\mathbb Z,\quad |S|\ge K\right).
\tag{3.11}
$$

此外 $|F|\le L=C\log X+\gamma\le Y$。若 $P(x)>0$ 且某个 $h\in U$ 使 $P(h-x)>0$，则 $x,h-x$ 均为正素数，与 $h$ 为漏点矛盾。故有严格的逐点等式

$$
P(x)TP(x)=0 .
\tag{3.12}
$$

取

$$
u=\min(1,TP/B),\qquad g=(1-u)^n,\qquad f=g(1-Tg)^k.
\tag{3.13}
$$

$0\le f\le g\le1$。由 (3.12)，在 $P$ 的支集上 $g=1$。对 $0\le t\le1$，由几何级数有 $(1-t)t^v\le1/(v+1)$，另有 $1-(1-t)^v\le vt$。因此

$$
EP-E(Pf)\le kE(P\,Tg)=kE((TP)g)\le\frac{kB}{n+1}.
\tag{3.14}
$$

这里当 $TP\ge B$ 时 $g=0$，其余点取 $t=1-TP/B$。另一方面 $fTf\le fTg\le1/(k+1)$。由

$$
0\le E((1-f)T(1-f))=E(T1)-2E(fT1)+E(fTf)
$$

和 $E(fT1)\ge Ef-1+E(T1)$ 得

$$
2Ef\le2-E(T1)+\frac1{k+1}\le1+\beta+\frac1{k+1}.
\tag{3.15}
$$

所以只需在 $\varepsilon,\beta\le\tau$ 下证明

$$
|E(Ff)|\le\tau .
\tag{3.16}
$$

事实上 $|(2f-1)(P-V)|\le|P-V|$ 给出

$$
2E(Pf)-2E(Vf)\le1-\eta+EP-EV .
$$

由 (3.10)、(3.14)、(3.15) 和 (3.16) 即得

$$
\eta\le(4+\gamma)\tau+\frac{\gamma}{k+1}+\frac{2kB}{n+1}<\frac{3\eta}{4},
\tag{3.17}
$$

这与 $\eta>0$ 矛盾。下面证明 (3.16)。

### 3.4 单位置筛权和互异平移的矩

所需筛权只作用于单个整数。令

$$
z=X^{\alpha/4},\qquad R_0=\lfloor X^\alpha\rfloor,\qquad
\mathcal P=\{p\in\mathbb P:p<z,\ p\nmid W\}.
$$

对 $p\in\mathcal P$ 置

$$
g_p=\frac1{p-1},\qquad e_p(x)=g_p-(1+g_p)1_{\{p\mid x\}} .
$$

在模 $p$ 的完整平均下，$e_p$ 的均值为零，二次矩为 $g_p$，绝对值的均值为 $2/p$，且 $|e_p|\le1$。给定 $Q\subseteq\mathcal P$ 和非负整数截断 $T$，令 $d_S=\prod_{p\in S}p$，定义

$$
S_Q(T,x)=\sum_{S\subseteq Q,\ d_S\le T}\prod_{p\in S}e_p(x),
\qquad H_Q(T)=\sum_{S\subseteq Q,\ d_S\le T}\prod_{p\in S}g_p.
$$

记 $H_0=H_{\mathcal P}(R_0)$，取

$$
\nu(x)=\frac12\left(1+\frac{S_{\mathcal P}(R_0,x)^2}{H_0}\right),\qquad M=R_0^2.
\tag{3.18}
$$

不同子集的 $d_S$ 不同，所以和式至多有 $R_0$ 项。由 $H_0\ge1$ 可知

$$
\nu(-x)=\nu(x),\qquad \frac12\le\nu(x)\le M,\qquad M^{q_i}\le Y.
\tag{3.19}
$$

先证明支配性。设 $G_Q=\prod_{p\in Q}(1+g_p)$。展开乘积并逐个统计 $\log p$ 的系数，得

$$
\sum_{S\subseteq Q}\left(\prod_{p\in S}g_p\right)\log d_S
=G_Q\sum_{p\in Q}\frac{\log p}{p}.
$$

由梅滕斯第一定理，右边在 $Q=\mathcal P$ 时至多 $G_Q(\log z+O(1))\le G_Q\log(X^\alpha)/2$。由此 $d_S>X^\alpha$ 的权重至多占一半，故 $H_0\ge G_{\mathcal P}/2$。梅滕斯第三定理给出 $\log z\le C_0\prod_{p<z}(1-1/p)^{-1}$。去掉 $W$ 的素因子后有

$$
\lambda_X=\frac{\varphi(W)}W\log X\le\frac{8C_0}{\alpha}H_0 .
$$

若 $P(x)$ 或 $V(x)$ 非零，则 $\mathcal P$ 中的素数均不整除 $x$。对 $P$ 这是因为 $z<X/8$，对 $V$ 则用 $\alpha/4\le s$ 和粗糙性条件。此时 $S_{\mathcal P}(R_0,x)=H_0$，故 $\nu(x)=(1+H_0)/2$。结合 (3.19) 和 $B$ 的定义得

$$
0\le P\le B\nu,\qquad |F|\le B\nu .
\tag{3.20}
$$

其次证明对任意 $m\le q_i$ 和互异整数 $c_1,\ldots,c_m$，只要 $|c_v|\le4X$，就有一致估计

$$
\left|E\prod_{v=1}^m\nu(x+c_v)-1\right|\le\varepsilon .
\tag{3.21}
$$

对每个固定正精度 $\varepsilon$，这个结论在充分大的 $X$ 成立。我们先算完整周期，再控制两个数列的端部损失。

对每个位置 $v$ 允许两个不同的截断 $T_v,T'_v$。令 $B_Q$ 为

$$
\prod_{v=1}^m S_Q(T_v,x+c_v)S_Q(T'_v,x+c_v)
$$

在模 $\prod_{p\in Q}p$ 下的完整平均，令 $I_Q=\prod_v H_Q(\min(T_v,T'_v))$。对 $p\in\mathcal P$ 置

$$
b_p=\frac{12}{p^2}+
\sum_{v\ne w}\frac2p\,1_{\{p\mid c_v-c_w\}},\qquad
\Pi_Q=\prod_{p\in Q}(1+4^m b_p).
$$

下面对所有截断同时证明

$$
|B_Q-I_Q|\le(\Pi_Q-1)I_Q .
\tag{3.22}
$$

加入新素数 $p$ 时，用恒等式

$$
S_{Q\cup\{p\}}(T,x)=S_Q(T,x)+e_p(x)S_Q(\lfloor T/p\rfloor,x)
$$

展开。每个位置的两个因子分别选择是否使用第二项，共有 $4^m$ 个选择 $\omega$。以 $r_v\in\{0,1,2\}$ 表示位置 $v$ 选用第二项的次数，按选择降低相应的截断，所得平均与预期值记为 $B_Q^\omega,I_Q^\omega$。由中国剩余定理，

$$
B_{Q\cup\{p\}}=\sum_\omega a_\omega B_Q^\omega,\qquad
a_\omega=E_{x\bmod p}\prod_v e_p(x+c_v)^{r_v}.
$$

同样，记各位置平均的乘积为 $a_\omega^*$，则 $I_{Q\cup\{p\}}=\sum_\omega a_\omega^* I_Q^\omega$，因为次数 $0,1,2$ 的平均分别是 $1,0,g_p$，并且
$H_{Q\cup\{p\}}(T)=H_Q(T)+g_pH_Q(\lfloor T/p\rfloor)$。

若至多一个位置有正次数，则 $a_\omega=a_\omega^*$。否则选两个这样的不同位置 $v,w$。用 $|e_p|\le1$ 去掉其余因子。当两根模 $p$ 不同时，由 $|e_p(x)|\le g_p+1_{\{p\mid x\}}$ 和 $g_p\le2/p$ 得绝对乘积均值至多 $8/p^2$。两根重合时该均值至多 $2/p$。又 $0\le a_\omega^*\le g_p^2\le4/p^2$，故 $|a_\omega-a_\omega^*|\le b_p$。归纳假设给出 $|B_Q^\omega|\le\Pi_Q I_Q^\omega$，而降低截断只使 $I_Q^\omega$ 变小，故 $I_Q^\omega\le I_{Q\cup\{p\}}$。于是误差至多

$$
\sum_\omega a_\omega^*(\Pi_Q-1)I_Q^\omega+
\sum_\omega b_p\Pi_Q I_Q^\omega
\le(\Pi_Q-1+4^mb_p\Pi_Q)I_{Q\cup\{p\}}.
$$

空集时两者相等，归纳证明了 (3.22)。

设 $w_0=\log X/(\log\log X)^2$。$W$ 含所有不超过 $w_0$ 的素数，所以 $\sum_{p\in\mathcal P}p^{-2}=o(1)$。对 $0<|h|\le8X$ 一致地有

$$
\sum_{p>w_0,\ p\mid h}\frac1p
\le
\frac{\log\log X-\log w_0+O(1)}{\log w_0}
+\frac{\log(8X)}{\log X\,\log\log X}=o(1).
$$

第一项由梅滕斯第一定理控制 $w_0<p\le\log X$ 的部分。第二项用大于 $\log X$ 的互异素因子之积不超过 $|h|$。因此固定 $q_i$ 后，$0\le\log\Pi_{\mathcal P}\le4^m\sum_{p\in\mathcal P} b_p=o(1)$，从而 $\Pi_{\mathcal P}-1=o(1)$ 一致成立。此处要求整数位移互异，以保证用到的每个差都非零。

最后把 $T_v,T'_v$ 都取为 $R_0$。将乘积完全展开后至多有 $M^m$ 项，每项绝对值至多 $1$，有一个不超过 $M^m$ 且与 $W$ 互素的周期，即该项全部 $d_S$ 之积。对周期为 $b$ 的一项，在含 $N'$ 个点的任一数列上把变量平移 $0,W,\ldots,(b-1)W$ 并取平均，就得到完整周期均值。各平移至多造成 $2bW/N'$ 的误差。故全部误差至多

$$
\frac{2(M^m)^2W}{N'}\le\frac{20Y^2W^2}{X}\le\frac1Y.
$$

除以 $H_0^m\ge1$ 再用 (3.22)，得到各位置平方项归一化后乘积的平均与 $1$ 相差至多 $1/Y+\Pi_{\mathcal P}-1$。同样的界对位置的每个子集成立。展开 (3.18) 取这些估计的平均，便得 (3.21)。

### 3.5 共用端点的两条反射路径

记 $\langle f,g\rangle_\nu=E(\nu fg)$，$\|f\|_\nu^2=\langle f,f\rangle_\nu$。我们证明对任何固定的 $H,\delta>0$，只要 $\varepsilon$ 充分小、$X$ 充分大，就有

$$
E\nu\le2,\qquad \|T\nu-1\|_\nu^2\le\delta,
\qquad
\|TF'\|_\nu^2\le\|TF'\|_2^2+\delta
\quad (|F'|\le H\nu).
\tag{3.23}
$$

最后一项对所有符合点态上界的实函数 $F'$ 同时成立。

先看前两项。由 (3.21)，$|E\nu-1|\le\varepsilon$。因 $\nu(h-x)=\nu(x-h)$，对 $h\in U$，两位置 $0,-h$ 互异。带上 $\chi(h-x)$ 至多损失 $M^2\beta$，故 $E(\nu T\nu)\ge1-\varepsilon-M^2\beta$。展开 $E(\nu(T\nu)^2)$，标签 $h,h'$ 不等时对三个互异位置 $0,-h,-h'$ 用 (3.21)，上界中可删去指示函数。标签相等的概率为 $1/|U|$，用 $M^3$ 估计。所以

$$
\|T\nu-1\|_\nu^2
\le4\varepsilon+2M^2\beta+\frac{M^3}{|U|}\le7\varepsilon ,
\tag{3.24}
$$

其中取 $1/Y\le\varepsilon\le1$，并用 (3.3) 和 (3.19)。

为处理任意 $F'$，定义

$$
\mathcal L f'=T\big((\nu-1)T(\nu f')\big).
$$

由 $T$ 的自伴性，$\mathcal L$ 对 $\langle\ ,\ \rangle_\nu$ 自伴，且

$$
\langle f',\mathcal L f'\rangle_\nu
=\|T(\nu f')\|_\nu^2-\|T(\nu f')\|_2^2 .
\tag{3.25}
$$

给定 $|F'|\le H\nu$，令 $f'=F'/(2H\nu)$，则 $|f'|\le1/2$ 且 $\|f'\|_\nu^2\le1$。对任意 $v\ge1$，柯西不等式给出

$$
|\langle f',\mathcal L^v f'\rangle_\nu|^2
\le\langle f',\mathcal L^{2v}f'\rangle_\nu .
$$

取 $m=2^{i+1}$。反复平方可得 $|\langle f',\mathcal L f'\rangle_\nu|^m\le\langle f',\mathcal L^m f'\rangle_\nu$。因 $F'=2H\nu f'$，由 (3.25) 知，要得到 (3.23)，只须对所有 $|f'|\le1$ 证明

$$
|\langle f',\mathcal L^m f'\rangle_\nu|^2
\le\left(\frac{\delta}{(2H)^2}\right)^{2m}.
\tag{3.26}
$$

**路径展开。** 令 $\pi=(h_1,\ldots,h_{2m})$ 为在 $U$ 中独立均匀抽取的标签序列。记 $c_0=0$ 及

$$
c_v=c_{v-1}+(-1)^v h_v,\qquad x_v=(-1)^v(x+c_v),\qquad z=c_{2m}.
$$

则 $x_0=x$，$x_v=h_v-x_{v-1}$，终点为 $x+z$，$z$ 服从 $p_{i+1}^U$。偶编号的 $c_v$ 及奇编号的 $c_v+h_0$ 都是 $W$ 的倍数，绝对值至多 $mR\le D$。这是因为两个标签之差的绝对值至多为 $R$，最后剩下的奇编号项可用 $h_0-h_v$ 补成一对。因而 $|c_v|\le4X$，且在 第 3.3 节 的同一内部集合上全部 $\chi(x_v)$ 都等于 $1$。

令

$$
K_\pi(x)=\chi(x+z)\prod_{v=1}^{2m-1}
 \chi(x_v)\big(\nu(x_v)-1_{\{2\nmid v\}}\big),\qquad
W_z(x)=\nu(x)\nu(x+z).
$$

逐次展开 $\mathcal L$ 得

$$
\langle f',\mathcal L^m f'\rangle_\nu
=E_{\pi} E_x\big[W_z(x)f'(x)f'(x+z)K_\pi(x)\big].
\tag{3.27}
$$

这里 $E_x$ 始终在 $I$ 上。每一步 $\mathcal L$ 产生两个反射，奇位置带 $\nu-1$，偶位置带 $\nu$。终点权 $\nu(x+z)$ 已计入 $W_z$。

**固定终点后再用柯西不等式。** 先按原分布抽取 $z$，给定 $z$ 后独立均匀地抽取两条终点位移为 $z$ 的标签序列 $\pi,\pi'$。记这一联合平均为 $E_*$，每条路径的边缘分布仍是原来的均匀分布。用 $W_z(x)$ 作非负权，对 (3.27) 中的条件平均 $E(K_\pi(x)\mid z)$ 应用柯西不等式，得到

$$
|\langle f',\mathcal L^m f'\rangle_\nu|^2
\le (E_\pi E_x W_z(x))\,
 E_* E_x\big[W_z(x) K_\pi(x) K_{\pi'}(x)\big].
\tag{3.28}
$$

第二因子是带权平方的平均。此处抽取终点只用一次 $p_{i+1}^U(z)$，故可以直接代回原来的路径平均。

称一条路径有重复，若 $c_0,\ldots,c_{2m}$ 中有两项相等。称两条共端点路径合格，若各自无重复，且两组内部位移不相交。对于合格路径，在 (3.28) 第二因子内共有 $2+2(2m-1)=q_i$ 个互异位移，首尾各计一次。所有 $\chi$ 的乘积在内部集合上等于 $1$。因 $\nu$ 是偶函数，对任意子集的 $\nu(x_v)$ 乘积，保留全部指示函数的平均与 $1$ 相差至多 $\varepsilon+M^{q_i}\beta$。这里对子集使用 (3.21)，指示函数截去的端部质量至多 $\beta$，在端部用乘积上界 $M^{q_i}$。展开所有奇位置的减一项，由于至少有一个奇位置，常数部分相消。记 $J_0=M^{q_i}$，便得到

$$
\left| E_x W_z K_\pi K_{\pi'}\right|
\le 2^{q_i}(\varepsilon+J_0\beta).
\tag{3.29}
$$

不合格时用 $J_0$ 作绝对上界。对 (3.28) 第一因子，无重复时 $z\ne0$，故 $E_x W_z\le2$，有重复时用 $J_0$。

**重复和交叉的概率。** 对含 $2^{v+1}$ 个反射的单条路径，记

$$
b_0=1,\qquad b_{v+1}=2b_v+(2^{v+1}+1)2^{v+1}.
$$

重复概率至多 $b_v/|U|$。确实，两反射时只有 $h_1=h_2$ 会导致重复，因为标签都非零。一般地，除起点外任一指定位移命中固定整数的概率至多 $1/|U|$，这是固定其余标签、只留一个系数为 $\pm1$ 的自由标签所得。从终点反看也一样，除终点外任一 $c_r-c_{2^{v+1}}$ 命中固定整数的概率至多 $1/|U|$。把路径分为两半，计入两半各自的重复，再把前半全部位移与后半除接合点外的位移逐对比较，就得到递推式。

现在固定整数 $w,z$，在未对终点加条件的一条 $2m$ 步路径上，有

$$
\Pr(c_{2m}=z,\ w\in\{c_1,\ldots,c_{2m-1}\})
\le 2 A_i^U\,\frac{m}{|U|}.
\tag{3.30}
$$

若在前 $m$ 步命中 $w$，概率至多 $m/|U|$，给定前半后，后半总位移还须取指定值，概率至多 $A_i^U$。若在后半内部命中，则从终点反看需命中 $w-z$，先固定后半，再限制前半的总位移，同样得到 $m A_i^U/|U|$。

给定终点 $z$ 及第一条路径，将 (3.30) 对它的至多 $2m$ 个内部位移求和。第二条路径在这一条件下与第一条路径内部相交的概率乘以 $p_{i+1}^U(z)$ 至多为 $4m^2 A_i^U/|U|$。以 $\mathcal B$ 表示路径对不合格的事件。再按 $z$ 求和，由 (3.3) 得

$$
\Pr_*(\mathcal B)
\le \frac{2b_{i+1}+4m^2 A_i^U |D_{i+1}^U|}{|U|}
\le \frac{2b_{i+1}+4m^2Y}{|U|}.
\tag{3.31}
$$

这一步利用了半程分布的最大原子和全程支集的乘积，无需逐点下界控制条件概率的分母。

由 (3.28) 至 (3.31)，(3.26) 的左边至多

$$
\left(2+\frac{J_0 b_{i+1}}{|U|}\right)
\left(2^{q_i}(\varepsilon+J_0\beta)
+\frac{J_0(2b_{i+1}+4m^2Y)}{|U|}\right).
\tag{3.32}
$$

用 $J_0\le Y,\ |U|\ge KY^6,\ \beta=Y^{-4},\ 1/Y\le\varepsilon\le1$，上式至多

$$
(2+b_{i+1})(2^{q_i+1}+2b_{i+1}+4m^2)\varepsilon .
$$

对固定 $i,H,\delta$ 使此量不超过 (3.26) 的右边，并要求 $7\varepsilon\le\delta$，即可得到 (3.23)。

### 3.6 从平移均值到多个长反射平均的乘积

现用 (3.3) 的第二种分布。记

$$
m'=2^j,\qquad p=p_j^U,\qquad S=D_j^U,\qquad
S'=S-S=D_{j+1}^U,\qquad a_*=\max_v p(v).
$$

令 $Q g(x)=\sum_{v\in S}p(v)g(x+v)$。给定 $H\ge1,\delta>0$，只要 $\varepsilon$ 足够小且 $X$ 充分大，对全部 $0\le l\le d$ 和 $|g_t|\le H$ 同时有

$$
\left|E\left(F\prod_{t=1}^l T^{2m'}g_t\right)\right|\le\delta .
\tag{3.33}
$$

空乘积的情形由 (3.10) 与 $\varepsilon\le\delta$ 得到。以下设 $1\le l\le d$，先对 $Q$ 证明相应结论。

设 $|g'|\le B'$，令 $u_v=E_x F(x)g'(x+v)$。对 $v\in S$，有 $|v|\le D$ 且 $W\mid v$。在平均中插入 $\chi(x+v)$，换元 $y=x+v$，再删去 $\chi(y-v)$。由 第 3.3 节 的端部界，两次各损失至多 $B'L\beta$。所以每个 $S_0\subseteq S$，只要 $|S_0|\ge K$，都由 (3.11) 得到

$$
|E_{v\in S_0}u_v|
\le B'(\varepsilon+2L\beta).
$$

记 $\varepsilon'=\varepsilon+2L\beta$。分别考虑 $u_v>B'\varepsilon'$ 和 $-u_v>B'\varepsilon'$ 的集合，每个都少于 $K$ 项。又 $|u_v|\le B'L$，故任给 $0\le w_v\le M'$，均有

$$
\left|\sum_{v\in S}w_v u_v\right|
\le B'\left(\varepsilon'\sum_{v\in S}w_v+KLM'\right).
\tag{3.34}
$$

对正负两种方向分别估计上界即可，右边只计一次例外集的误差。

展开 $\prod_{t=1}^l Qg_t(x)$，取第一位移为 $v$，其余位移写作 $v+r_t$，$r_t\in S'$。固定 $(r_2,\ldots,r_l)$，在 (3.34) 中取

$$
g'(y)=g_1(y)\prod_{t=2}^l g_t(y+r_t),\qquad
w_v=p(v)\prod_{t=2}^l p(v+r_t).
$$

这里在支集外置 $p=0$。所有相对位移和 $v$ 的权重总和恰为 $1$，每组权重的最大项至多 $a_*^l$，相对位移组数至多 $|S'|^{l-1}$。代入便得

$$
\left|E\left(F\prod_{t=1}^l Qg_t\right)\right|
\le H^l\left(\varepsilon'+KLa_*(|S'|a_*)^{l-1}\right).
\tag{3.35}
$$

两次反射产生一次平移。把 $T^{2m'}$ 展开，删去每一步的 $\chi$ 就得到 $Q$，故 $Q-T^{2m'}$ 保持非负性。特别地

$$
|Qg_t-T^{2m'}g_t|\le H(1-T^{2m'}1).
$$

由于 $T$ 自伴且 $0\le T^u1\le1$，有

$$
E(T^u1)-E(T^{u+1}1)=E((1-T1)T^u1)\le\beta .
$$

逐项替换乘积，(3.33) 的左边于是至多

$$
H^l\left(\varepsilon+2L\beta+KLa_*(|S'|a_*)^{l-1}\right)
+2m'lL H^l\beta .
\tag{3.36}
$$

这里 $a_*\le1/|U|$，$(|S'|a_*)^{l-1}\le Y$，故 $KLa_*(|S'|a_*)^{l-1}\le Y^{-4}$。又 $L\beta\le Y^{-3}$，取 $1/Y\le\varepsilon$，则 (3.36) 至多 $(4+2m'l)H^l\varepsilon$。这是对有界函数任意选择的一致估计。

### 3.7 用单个长偶次幂逼近一行

下面说明如何把 (3.23) 和 (3.33) 用于依赖 $P$ 的测试函数。为简便，称实函数 $a$ 满足行条件，若 $0\le a\le1$，且有实函数 $p'$ 满足

$$
|p'|\le B\nu,\qquad \|a-Tp'\|_\nu^2\le\delta .
\tag{3.37}
$$

(3.13) 中的 $u$ 和 $Tg$ 都满足此条件。对 $Tg$ 取 $p'=g$ 即可，因为 $B\nu\ge1$。对 $u$ 取 $p'=P/B$，则 $Tp'\le T\nu$，剪去超过 $1$ 的部分产生的绝对误差至多 $|T\nu-1|$，由 (3.23) 即得。

固定 $0<t\le1$，取正偶数 $b$ 使 $b(t^2)^{m'}\ge1$。假设 (3.23) 中

$$
H\ge B+2\cdot2^b,\qquad \delta\le t^2 .
$$

我们将对每个满足 (3.37) 的 $a$ 找到一个 $g'$，使

$$
|g'|\le2^b,\qquad \|a-T^{2m'}g'\|_\nu^2\le(20+12B)t .
\tag{3.38}
$$

令 $R'=1-T^{2m'}$，这里 $1$ 表示恒等算子。由自伴性和收缩性，

$$
\|R'v\|_2^2+\|T^{m'}v\|_2^2
=\|v\|_2^2-\|T^{m'}v\|_2^2+\|T^{2m'}v\|_2^2\le\|v\|_2^2 .
$$

故 $R'$ 是收缩，且与 $T$ 交换。令 $r'=(R')^b a$，把上式对 $v=(R')^u a$、$0\le u<b$ 相加，利用 $\|T^{m'}(R')^u a\|_2$ 递减，得到

$$
\|r'\|_2^2+b\|T^{m'}r'\|_2^2\le1.
$$

因为 $m'=2^j$，反复使用
$\|T^v r'\|_2^4=\langle r',T^{2v}r'\rangle^2\le\|T^{2v}r'\|_2^2$，可得

$$
(\|Tr'\|_2^2)^{m'}\le\|T^{m'}r'\|_2^2\le 1/b\le(t^2)^{m'} .
$$

又 $|r'|\le2^b\le2\cdot2^b\nu$，由 (3.23) 有 $\|Tr'\|_\nu^2\le2t^2$。

$b$ 为偶数，故 $\|r'\|_2^2\le\|(R')^{b/2}a\|_2^2=\langle a,r'\rangle$。令 $e'=a-Tp'$。由 $\nu\ge1/2$，$\|e'\|_2^2\le2t^2$。柯西不等式给出

$$
\|r'\|_2^2
\le \langle e',r'\rangle+\langle p',Tr'\rangle
\le 2t+B(E\nu)^{1/2}\|Tr'\|_\nu
\le(2+3B)t .
\tag{3.39}
$$

几何级数恒等式给出

$$
r'=a-T^{2m'}g',\qquad g'=\sum_{u=0}^{b-1}(R')^u a,\qquad |g'|\le2^b .
$$

为把 (3.39) 提升到带权范数，令 $v=p'-T^{2m'-1}g'$，则 $Tv=r'-e'$ 且 $|v|\le(B+2\cdot2^b)\nu$。再次应用 (3.23)，得

$$
\|r'\|_\nu^2
\le2\|Tv\|_\nu^2+2\|e'\|_\nu^2
\le4\|r'\|_2^2+4\|e'\|_2^2+4t^2
\le(20+12B)t .
$$

这就证明了 (3.38)。其中 $b$ 可以很大，但逼近项始终只有一个 $T^{2m'}$，所以用到的位移分布没有改变。

### 3.8 逐项替换与参数次序

最后证明 (3.16)。逐项替换时，每步得到的函数的上确界估计都依赖于这一步要求的精度。为避免循环依赖，我们按尚未替换的因子个数归纳。

固定 $j,d,B$。对每个 $v\le d$、$C'\ge1$ 及 $\theta>0$，存在 $H\ge1,\ \delta>0$，使 (3.19)、(3.20)、(3.23) 和 (3.33) 蕴含

$$
\left|E\left(F\prod_{t=1}^l T^{2m'}g_t
                       \prod_{h=1}^v(1-a_h)\right)\right|\le\theta
\tag{3.40}
$$

对一切 $l+v\le d$、$|g_t|\le C'$ 和满足 (3.37) 的 $a_h$ 同时成立。$v=0$ 时直接取 $H=C',\delta=\theta$。

设 $v>0$，先取 $0<t\le1$ 满足

$$
2\big(B(C')^d\big)^2(20+12B)t\le(\theta/3)^2 ,
$$

再如 第 3.7 节 取 $b$。以 $v-1$、上界 $\max(C',2^b)$、误差 $\theta/3$ 应用归纳假设，得到 $H_1,\delta_1$。本步取

$$
H=\max(H_1,B+2\cdot2^b),\qquad \delta=\min(\delta_1,t^2).
$$

由 (3.38) 写 $a_1=T^{2m'}g'+r'$。令 $L'$ 为 (3.40) 中除 $F$ 和 $1-a_1$ 以外各因子的乘积，则 $|L'|\le(C')^d$。因此

$$
|E(FL'r')|^2
\le \big(B(C')^d\big)^2 E\nu\,\|r'\|_\nu^2\le(\theta/3)^2 .
$$

剩余两项 $E(FL')$ 与 $E(FL'T^{2m'}g')$ 由归纳假设分别控制在 $\theta/3$ 以内。因子的总数至多 $d$，归纳完成。

现在令 $v=d,\ l=0,\ C'=1,\ \theta=\tau$，将 $a_h$ 取为 $n$ 份 $u$ 和 $k$ 份 $Tg$。由 第 3.7 节 它们满足行条件，(3.40) 正好是 (3.16)。

为明确各项的一致性，按下列次序固定参数。

1. 由普通列的六个常数固定 $\rho$，由第一次容器选择固定 $N,\sigma$。于是筛指数 $\alpha$ 及支配常数 $B$ 已定。
2. 由 (3.9) 固定 $k,n,d$，再由第二次容器选择固定 $J$。对每个 $j\le J$，用 (3.40) 确定 $H,\delta$，把 $\delta$ 缩小到至多 $\tau$。
3. 对所有 $i\le N,\ j\le J$，令 $\varepsilon\le\min(1,\tau)$ 足够小，使 (3.24) 的 $7\varepsilon\le\delta$，(3.32) 后的上界满足 (3.26)，并且 $(4+2m'l)H^l\varepsilon\le\delta$ 对 $1\le l\le d$ 成立，同时 $\varepsilon\le\delta$。只有有限多组要求，可以取同一个正的 $\varepsilon$。
4. 最后将 $X$ 取到足够大，使普通列在这个精度下存在，(3.1)、(3.3)、(3.19) 至 (3.21) 以及所用的全部端部界同时成立，并使 $1/Y\le\varepsilon$。这些对 $X$ 的下界都与具体的例外起点集无关。

若仍有 $|A_X|^9>X$，则 (3.2) 至 (3.3) 给出的 $U,i,j$ 满足上述全部估计，(3.17) 导出矛盾。故存在 $T$，对所有整数 $X\ge T$ 有 $|A_X|^9\le X$，即 (1.1)。

**证明索引**　本节的总推导对应命名空间 `AdjacentPair.Walk` 中的 `transfer`。`BatchWalkLabels.lean` 的 `choose`、`reject` 给出两层选择及最终量词次序。容器提取与归纳见 `BatchWalkCore.lean` 的 `Family.extract`、`Family.descend`、`Family.select`。筛权见 `BatchWalkPairs.lean` 的 `Selberg.complete`、`Selberg.mass_bound`、`Selberg.premium_small`，以及 `WalkPeriod.lean` 的 `Selberg.weight_mean`。双窗口和截断见 `BatchWalkWindow.lean` 的 `make_sieve`、`make_data`。路径展开、共端点估计和平移转移见 `BatchWalkRoutes.lean` 的 `Reflect.trace`、`Reflect.quad_moments`、`Reflect.long` 和 `BatchWalkPairs.lean` 的 `Kernel.by_twins`。误差下降与逐项逼近见 `BatchWalkBarrier.lean` 的 `Kernel.approx_error`、`Kernel.extend`、`Kernel.obstruction`。

<a id="sec-4"></a>

## 4. 严格小于一的积分估计

本节证明命题 2.3。记 $\alpha=1/9$。关键在于先在截止点 $\alpha$ 上构造一组带符号的分段仿射函数。代入所有标记位置并相加后才取绝对值。最终只需至多四个标记。我们将证得，二至八因子的积分之和严格小于一。余量足以同时把函数换成有限个有理闭盒上的常数，并把截止点略向左移。

### 4.1 有序单纯形上的递推

设 $x=(x_1,\ldots,x_k)$，$\sum_i x_i=1$。记

$$
 \Delta_k(s)=\{s<x_1<\cdots<x_k,\ \textstyle\sum_i x_i=1\},\qquad
 d\lambda_k=dx_1\cdots dx_{k-1},\qquad \Delta_k=\Delta_k(\alpha).
$$

这里以 $x_k=1-\sum_{i<k}x_i$ 消去末坐标。任意重排 $k$ 个坐标都保持 $d\lambda_k$，因为交换前 $k-1$ 个坐标的两项，或把其中一项与末项交换，所得仿射变换的雅可比行列式绝对值都为一。

对长度为 $m$ 的向量 $u$，写 $r(u)=1-\sum u_i$，$\widehat u=(u,r(u))$。记 $U_m$ 为第 2 节可用条件的开集，即 $0<u_i<1$，短列条件 $2\sum u_i<1+1/9$ 成立，或对某个非空真子集 $J$，长列条件在 $\delta=0$ 时各不等式都严格成立。固定 $J$ 后这些条件都是仿射不等式。因而 $U_m$ 正好是具有某一正余量的可用有理闭盒的内部之并。一个方向由严格不等式的连续性及有理数的稠密性得到，另一个方向直接由余量得到。设

$$
 A_m=\{u\in U_m:\widehat u\in \Delta_{m+1}\}.
$$

对于下标集 $I$，$x_I$ 总按原来次序排列。定义 $S_0(x)=1$，对 $m=1,2,3,4$ 依次令

$$
 \begin{aligned}
 c_m(u)&=\mathbf1_{A_m}(u)\bigl(f_m(u)-S_{m-1}(\widehat u)\bigr),\\
 S_m(x)&=S_{m-1}(x)+
   \mathbf1_{m<k}\sum_{\substack{I\subseteq\{1,\ldots,k\}\\ |I|=m}}c_m(x_I).
 \end{aligned}                                                    \tag{4.1}
$$

式中 $S_m$ 对每种长度都由同一规则定义。若 $x\in \Delta_{m+1}$，则 $m$ 个标记要使 $x_I\in A_m$，必须留下最大的那一项。事实上 $\widehat{x_I}$ 的末项正好是未选的项。因此

$$
 S_m(\widehat u)=
 \begin{cases}
 f_m(u),&u\in U_m,\\
 S_{m-1}(\widehat u),&u\notin U_m
 \end{cases}
 \qquad(\widehat u\in \Delta_{m+1}).
 \tag{4.2}
$$

后续各步不再改动这一行。

记 $t_+=\max(t,0)$。所用的目标值为 $f_1(x)=P(x)$，$f_2(x,y)=T(x,y)$，$f_3=f_4=0$，其中

$$
 P(x)=\mathbf1_{x\ge37/100}\left(13x-\frac{21}{5}\right)
       -\frac{19}{2}\left(x-\frac25\right)_+
       -2\left(x-\frac9{20}\right)_+ .
$$

令 $z=1-x-y$，并置

$$
 \begin{aligned}
 L(x,y,z)={}&\frac94-\frac{55}8x-\frac{17}4 y
  +\frac{37}4\left(x-\frac9{40}\right)_+
  +\frac{19}4\left(y-\frac7{20}\right)_+\\
 &+\frac{15}2\left(\frac{47}{100}-z\right)_+
  -\frac92\left(z-\frac{27}{50}\right)_+,\\
 T(x,y)={}&
 \begin{cases}
 5y-5/4,&y\le1/4,\ z<3/5,\\
 L(x,y,z),&7/25\le y<39/100,\ x<7/25,\ z>2/5,\\
 0,&\text{其余情形}.
 \end{cases}
 \end{aligned}
$$

这些公式连同 (4.1) 确定全部系数。记

$$
 I_k=\int_{\Delta_k}|S_4(x)|\,d\mu_k(x)=\int_{\Delta_k}\frac{|S_4(x)|}{x_1\cdots x_k}\,d\lambda_k .
$$

所有被积函数在相应区域上有界且可测。下文计算 $I_k$ 时可略去仿射分界面。更确切地说，限制到 $\sum x_i=1$ 后任一非零整数线性型的零集都是零测集，因为该型在至少一个标准基向量处非零。可以同时删去所有这样的零集。将常数项乘以 $\sum x_i$ 再清分母，所有非平凡的有理仿射判定都归入这一情形。

### 4.2 可用条件的化简

若 $\widehat u\in \Delta_{m+1}$，令 $r=r(u)$，$w=1-r$，$j=1-2r$。短列条件为 $r>4/9$。对长列令 $v=\sum_{i\in J}u_i$，$h=v-j$，并记

$$
 M(r)=\frac{1+18r}{27}.
$$

把第 2 节的不等式逐项代入，长列的严格条件成为

$$
 \frac{13}{36}<r<\frac49,\qquad
 j<v<M(r),\qquad v<\frac{11}{36},\qquad v<r,\qquad
 h<\frac16,\qquad h<u_i\quad(i\in J).
 \tag{4.3}
$$

特别地，$v<M(r)$ 来自 $j+3v-1<1/9$。以下等价判定都在删去分界面后使用。

当 $m=1$ 时总可用。当 $m=2$，写 $u=(x,y)$，$r=z$。此时可用当且仅当

$$
                       27x<1+18z.                                \tag{4.4}
$$

事实上，短列情形有 $x<(1-z)/2<M(z)$。长列情形必有 $x\le v<M(z)$。反过来，设 $z<4/9$ 且 $x<M(z)$。取 $v=x$，则 $x>1-2z=j$ 由 $y<z$ 得到，而 $j<M(z)$ 推出 $z>13/36$。此时

$$
 v\le\min\{M(z),(1-z)/2\}\le 19/63<11/36,\qquad
 v-j\le(3z-1)/2<1/6.
$$

中间的最大值在 $z=25/63$ 处取得。其余条件由 $v<z$ 及 $j>0$ 得到。

当 $m=3,4$ 时，可用当且仅当下列两种情形之一成立。
* $r>2/5$。
* $13/36<r\le2/5$，且有非空真子集 $J$ 满足 $1-2r<v<M(r)$。

在第二种情形下，$v<41/135<11/36$，$v<r$，且 $h<14/135<1/9$，故 (4.3) 的其余限制自动满足。必要性也由 (4.3) 可知。对于第一种情形，只需讨论 $2/5<r<4/9$。这时

$$
 j<1/5,\qquad \frac{w}{2}<\frac3{10}< M(r),\qquad
 \frac{w}{2}-j<\frac16 .
$$

若 $m=3$ 且 $u_2>j$，取 $v=u_2$。若 $u_2<j$，取 $v=\min(u_3,u_1+u_2)$，这里 $u_3>w/3>j$，$u_1+u_2>j$。若 $m=4$ 且 $u_3>j$，取 $v=u_3$，其余情形取 $v=u_1+u_2>2/9>j$。四种选择均满足 $j<v\le w/2$。取一项时 $h<v$，取两项时 $u_1,u_2<j$ 使 $h<\min(u_1,u_2)$。这就证明了判定。

特别地，在有序子列上，单标记项为 $\mathbf1_{x<1/2}(P(x)-1)$。二标记项可按下式求出，其中 $x<y$ 且 $x>\alpha$，

$$
 c_2(x,y)=\mathbf1_{\{y<z,\ 27x<1+18z\}}
 \left(1-P(x)-P(y)+T(x,y)+\mathbf1_{z<1/2}(1-P(z))\right).
 \tag{4.5}
$$

这是因为 $y<z$ 时 $x,y<1/2$。三、四标记项则先检查补项是否大于最后一个标记，再按上述判定决定是否取 $-S_{m-1}(\widehat u)$。这一步也适用于数个份额合成的补项。合成后若补项大于 $1/2$，它在单标记项中的贡献仍为零。

### 4.3 二因子项与单纯形积分公式

在 $\Delta_2$ 上，$S_4(x,1-x)=P(x)$。在 $x<37/100$ 的积分为零。在分点

$$
          37/100,\quad 2/5,\quad 9/20,\quad 1/2
$$

所确定的三个区间上，$P(x)=ax+b\ge0$，$(a,b)$ 依次为 $(13,-21/5)$、$(7/2,-2/5)$、$(3/2,1/2)$。置 $t=1-2x$，则 $11t^2\le1$，从而

$$
 \frac{P(x)}{x(1-x)}
 \le4(ax+b)(1+t^2+t^4+11t^6/10).
$$

将右边乘以 $x(1-x)$ 再减去 $P(x)$，恰得 $(ax+b)t^6(1-11t^2)/10$。右边关于 $x$ 的原函数为

$$
 a\left(\frac{t^2}2+\frac{t^4}4+\frac{t^6}6+\frac{11t^8}{80}\right)
 -(a+2b)\left(t+\frac{t^3}3+\frac{t^5}5+\frac{11t^7}{70}\right).
$$

逐段代入端点相加即得

$$
                       I_2\le\frac{567839}{10^6}.                 \tag{4.6}
$$

其余各项使用同一积分公式。设 $V=(v_1,\ldots,v_n)$ 可逆，各列坐标都为正、和为一。以 $\lambda_i\ge0$、$\sum\lambda_i=1$ 为重心坐标，令 $x=V\lambda$。在该单纯形需要估计的部分，若非负被积函数不超过

$$
        \left(\sum_i \lambda_i a_i\right)
        \left(\sum_i \lambda_i b_i\right),\qquad a_i,b_i\ge0 ,
$$

则其积分不超过

$$
 \boxed{\displaystyle
 \frac{|\det V|}{(n+1)!}
       \sum_i a_i\left(\sum_j b_j+b_i\right).}                   \tag{4.7}
$$

这里使用与 $d\lambda_n$ 相同的消元测度。把 $V$ 的末行换成各行之和，再从前 $n-1$ 列减去末列，可见截面换元的雅可比绝对值为 $|\det V|$。在 $\mathbb R_{>0}^n$ 上积分 $e^{-\sum t_i}t_i t_j$ 得 $1+\mathbf1_{i=j}$。另作 $t=\rho\lambda$，$\rho=\sum t_i$，径向积分为 $\int_0^\infty e^{-\rho}\rho^{n+1}d\rho=(n+1)!$。比较两式就得到 (4.7)。若一族单纯形覆盖积分域，各项上界相加即可，即使覆盖有重叠也成立。

在通常的应用中，有符号分子在单纯形内等于一个仿射函数 $F$，故可取 $a_i=|F(v_i)|$。这里 $F(v_i)$ 表示该片仿射式在顶点的延拓值。分母由

$$
 D(x)=\frac{1}{\prod_j x_j}
       \le\sum_i\lambda_i D(v_i)
 \tag{4.8}
$$

处理，即可取 $b_i=D(v_i)$。对每个坐标用加权算术几何平均不等式，取倒数相乘，再用一次同一不等式即证 (4.8)。若分母再乘一个在全部顶点均为正的仿射函数，同一证明仍成立。

### 4.4 三因子项的三角形证书

设 $(x,y,z)\in\Delta_3$。由 (4.2) 及 (4.4) 得

$$
 S_4(x,y,z)=
 \begin{cases}
 T(x,y),&27x<1+18z,\\
 P(z)-2,&27x\ge1+18z.
 \end{cases}
$$

在第二行，$x\ge M(z)$ 及 $x<y$ 给出 $z<25/63$，又 $y\le\min(z,1-z-M(z))\le13/36$。故三个份额均小于 $1/2$，而 $P(x)=P(y)=0$，正好留下 $P(z)-2$。

以下是完整的二维数据。每行先列编号与公分母 $d$，接着是三个四元组 $(X_i,Y_i,Z_i,A_i)$。顶点为 $v_i=(X_i,Y_i,Z_i)/d$，绝对值的仿射上界在该点取 $A_i/d$。

```
 0   1800       500    650    650   3600      600    600    600   3600      567    567    666   3600
 1   5400      1500   1950   1950  10800     1701   1701   1998  10800     1532   1870   1998  10800
 2  37800     11907  11907  13986  52542    11400  11400  15000  39360    10724  13090  13986  52542
 3     20         3      5     12      0        5      5     10      0        4      4     12      5
 4 107100     11900  37366  57834    357    11900  37450  57750      0    12036  37230  57834      0
 5  61200      6800  21400  33000      0     6800  21420  32980     85    11016  21420  28764  29070
 6 244800     27200  85600 132000      0    44064  85680 115056 116280    55080  74664 115056 145197
 7 244800     27200  85600 132000      0    55080  74664 115056 145197    55080  68544 121176 119187
 8 244800     27200  85600 132000      0    55080  68544 121176 119187    44064  68544 132192  43452
 9 428400     47600 149800 231000      0    77112 119952 231336  76041    48144 148920 231336      0
10   6300       700   2114   3486      0      700   2198   3402     21      708   2190   3402      0
11  12600      1400   3528   7672    175     1400   4228   6972      0     1416   4380   6804      0
12  25200      2800   7056  15344    350     2832   8760  13608      0     4536   7056  13608   4473
13   1600       288    560    752    760      360    560    680    715      360    488    752    949
14 198000     22000  69850 106150      0    22000  77220  98780   3685    22536  77220  98244      0
15 198000     22000  69300 106700    275    22000  69850 106150      0    22536  77220  98244      0
16 198000     22000  69300 106700    275    22536  77220  98244      0    27720  77220  93060  35640
17   3600       400   1260   1940      5      504   1404   1692    648      648   1260   1692   1710
18   1600       224    624    752    288      336    624    640    218      360    600    640    395
19   1600       224    624    752    288      360    600    640    395      360    560    680    715
20   1600       224    624    752    288      360    560    680    715      288    560    752    760
21   1600       400    448    752    684      360    448    792    779      360    488    752    949
22    800       200    280    320    160      224    256    320      1      224    224    352    105
23    800       200    280    320    160      224    224    352    105      200    224    376    342
24   1600       400    560    640    320      400    448    752    684      360    488    752    949
25   1600       400    560    640    320      360    488    752    949      360    560    680    715
26    320        72    120    128     79       80    112    128     64       72    112    136    143
```

为说明覆盖的核对方法，先按下表分片。$L$ 的四位编号依次记录

$$
 x-9/40,\qquad y-7/20,\qquad 47/100-z,\qquad z-27/50
$$

是否非负，非负记为 $1$。另外八种组合或者要求 $z\le47/100$ 且 $z\ge27/50$，或者要求 $x\ge9/40$ 且 $z\ge27/50$、$y\ge7/25$，或者要求 $x\ge9/40$、$y\ge7/20$ 且 $z>47/100$，与总和矛盾。

| 分子所在的片 | 三角形编号 |
|---|---|
| $27x\ge1+18z,\ z<37/100$ | 0，1 |
| $27x\ge1+18z,\ z\ge37/100$ | 2 |
| $5y-5/4$ | 3 |
| $L$ 的 0000 | 4 至 9 |
| 0001 | 10 至 12 |
| 0010 | 13 |
| 0100 | 14 至 17 |
| 0110 | 18 至 20 |
| 1000 | 21 |
| 1010 | 22 至 25 |
| 1110 | 26 |

各组内部按下表选三角形。从最小编号起逐个试验，第一次出现 $a x+b y+c\ge0$ 时即采用该编号。若全未通过，取该组最后一个编号。只有一个三角形的组直接采用。

| 编号 | $(a,b,c)$ | 编号 | $(a,b,c)$ |
|---:|---|---:|---|
| 0 | $(332,268,-189)$ | 14 | $(-550,40,47)$ |
| 4 | $(-55,-34,18)$ | 15 | $(-356400,24120,31158)$ |
| 5 | $(-450,94860,-33120)$ | 16 | $(-99000,71500,-14025)$ |
| 6 | $(136700,348500,-137050)$ | 18 | $(300,1700,-705)$ |
| 7 | $(416,680,-284)$ | 19 | $(320,680,-310)$ |
| 8 | $(106600,105400,-48700)$ | 22 | $(175,75,-70)$ |
| 10 | $(-475,50,36)$ | 23 | $(100,0,-25)$ |
| 11 | $(-47925,900,5073)$ | 24 | $(180,-100,-10)$ |

这里给出核对覆盖的具体步骤。对于每一个编号，将所在片的条件、该组此前的试验均未通过的条件以及本次通过的条件合在一起。组末编号省略最后一个条件。消去 $z=1-x-y$，将严格不等号闭合，所得是有界的凸多边形。在该编号对应的三角形上解 $V\lambda=(x,y,z)^{\mathsf T}$。代入上述多边形的顶点，可逐个核对

$$
     \lambda_1,\lambda_2,\lambda_3\ge0,\qquad
     \pm S_4(x,y,z)\le\sum_i\lambda_i A_i/d ,
$$

其中 $S_4$ 用所在片的仿射式延拓到边界。顶点只需取任意两条不平行边界直线的交点，保留满足所有闭条件者。因所检验的都是仿射不等式，顶点上的核对给出整片的结论。例如第 0 号的三个系数为

$$
 -12x+12y,\qquad (332x+268y-189)/11,\qquad (200-200x-400y)/11.
$$

在第一片上，若第二个系数为负就落入第 1 号。全部重心坐标和分片不等式也可在 `SharesThreeData.lean` 的 `hit0` 至 `hit26` 与 `SharesThree.lean` 的 `hidden`、`first`、`piece0000` 至 `piece1110` 中核对。零分子无需覆盖。

为减小插值损失，对每个三角形用三边中点四等分，连续做两次。中点的四元组由两端的四元组相加而得，公分母加倍，原顶点的四元组亦加倍。第四坐标因此仍表示原仿射上界。共有 $27\cdot4^2=432$ 个小三角形。

以后统一记

$$
             Q=10^{12},\qquad [t]^\uparrow=\lfloor t\rfloor+1
             \quad(t\ge0).
$$

整数输入时也加一。对每个小三角形，设 $D$ 为三个整数坐标列 $(X_i,Y_i,Z_i)^{\mathsf T}$ 的行列式绝对值，$A=\sum_i A_i$。在 (4.7) 取 $a_i=A_i/d$、$b_i=d^3/(X_iY_iZ_i)$，则给 $4!\,Q$ 倍积分的整数上界为

$$
             \sum_{i=1}^{3}
             \left[\frac{Q D(A+A_i)}{d X_iY_iZ_i}\right]^\uparrow .
$$

逐项检查 $X_i+Y_i+Z_i=d$、三坐标为正、$D>0$，并对上式求和，得到

$$
                    I_3\le\frac{5160744000000}{24Q}
                         =\frac{215031}{10^6}.                    \tag{4.9}
$$

### 4.5 四、五因子项的覆盖与整数上界

当 $n=4,5$ 时，初始区域是 $\Delta_n$ 的闭包。把常数 $1$ 写为 $\sigma=\sum_i x_i$，初始非负线性型为

$$
            9x_1-\sigma,\quad x_2-x_1,\quad\ldots,\quad x_n-x_{n-1}.
$$

被积函数的分子按 (4.1) 计算。在 $n=4$ 时，若前三个标记可用则分子为零，否则 $x_4\le2/5$，有符号的分子为

$$
             -3+\sum_{i=1}^4 P(x_i)+\sum_{i<j}c_2(x_i,x_j).
$$

在 $n=5$ 时，若前四个标记可用则分子为零，否则为

$$
             1+\sum_i c_1(x_i)+\sum_{i<j}c_2(x_i,x_j)
                         +\sum_{i<j<l}c_3(x_i,x_j,x_l).
$$

求最后一项时，补项是另两个份额的和，按 第 4.2 节 末段处理。把上述表达式乘 $800$ 后，每片的值都是整数线性型。分支测试只需判断一个整数线性型是否为正。以下给出覆盖所用的检查规则，第 4.8 节 的四维投影也用这些规则。

**分割与仿射式。** 每个内部结点存一个线性型 $f$，两棵子树在当前非负条件表中分别加入 $f$ 和 $-f$。最终区域附有正整数向量表 $p$，各向量代表射线，归一化顶点为 $v=p/d$，$d=\sum_j p_j$。对于表达式中的一次判断 $g>0$，若表中 $g(p)$ 全部非正，就走否分支。若至少有一个为正且其余全非负，就走是分支。若有正有负，检查失败。各次判断成功后，把所选仿射式相加，核对与该区域给出的整数型 $a$ 相同。对于由表中向量非负组合而成且已删去分界面的点，以上规则逐步给出正确分支。特别地，第二种情形的 $g$ 非零，故该点上 $g$ 严格为正。判定只需在各表达式实际访问的分支上进行。

为便于逐项重算，列出会影响上述符号检验的判定次序。每次只在前一条件通过后检验下一条件，除非下文明确进入另一分支。

* $P$ 依次测试自变量是否大于 $37/100,2/5,9/20$，使用 第 4.3 节 的分段式。$T$ 先测 $y<1/4$，通过时由 $z<3/5$ 决定取第一式或零。否则依次测 $y>7/25,\ y<39/100,\ x<7/25,\ z>2/5$，全通过才计算 $L$ 的四个正部。端点差别只在已删去的分界面上。
* (4.5) 先测 $z>y$，再测 $27x<1+18z$。三、四标记的可用性先测 $r>2/5$，未通过才测 $r>13/36$。通过后一项时，按子集大小递增、同一大小按下标字典序，逐个检查 $v>1-2r$ 和 $27v<1+18r$，两者均成立即停止。
* 对已检查过有序性的四份额 $(u_1,u_2,u_3,r)$，计算 $c_3$ 时，若可用，需先求四因子式 $-3+\sum P+\sum c_2$，在 $r\ge1/2$ 时加回 $1-P(r)$，再将整体取负。这样恰好去掉补项上本不应计入的单标记。计算 $c_4$ 时，若可用，直接将五因子式取负。作为子列使用时，两者都先检查补项是否严格居末。

**射线覆盖。** 设当前应为非负的线性型表为 $H$，应为零的表为 $E$，剩余递归深度为 $l$。从 $l=n$、$E=\varnothing$ 开始。每一步给出一条射线 $p$ 和一个非空子表 $B\subseteq H$。核对

$$
      e(p)=0\ (e\in E),\qquad b(p)>0\ (b\in B).
$$

对子表中每个 $b$，子问题的数据是

$$
  H'=B\cup\{f\in H:f(p)\le0\},\qquad
  E'=E\cup\{b\},\qquad l'=l-1.                                   \tag{4.10}
$$

在深度零处终止。核对每一条完整路径的 $n$ 个向量都在该区域的射线表内且行列式不为零。

这套规则足以证明覆盖。给定符合当前条件的 $x$，取

$$
       t=\min_{b\in B}\frac{b(x)}{b(p)}\ge0
$$

并取达到最小值的 $b_0$。则 $x-tp$ 使 $B$ 中各型非负，且不减小 $H$ 中在 $p$ 处非正的各型。它还使 $E$ 中各型及 $b_0$ 为零，故属于 $b_0$ 对应的子问题。由于 $b_0(p)>0$，增加 $b_0$ 后公共零空间的维数至少减一。到深度零，剩下的向量只能是零。于是 $x$ 为某条路径的向量的非负组合。在 $\sigma=1$ 上归一化，即为对应顶点的凸组合。此论证允许略去某些在 $p$ 处为正的约束，因而不要求另外证明每个子锥都包含在原区域内。

**整数上界。** 对一条路径的整数列 $p_i$，写

$$
 d_i=\sum_j p_{ji},\qquad P_i=\prod_j p_{ji},\qquad
 D=|\det(p_1,\ldots,p_n)|,\qquad v_i=p_i/d_i .
$$

此处 $p_{ji}$ 为 $p_i$ 的第 $j$ 个坐标。令

$$
 A_i(a)=\left[\frac{Q\,|a(p_i)|}{800d_i}\right]^\uparrow,\qquad
 B_i=\left[\frac{Qd_i^n}{P_i}\right]^\uparrow.
$$

对于任意非负整数表 $(b_i)$，定义

$$
 \mathcal N(a,b)=
 \left[\frac{D}{\prod_i d_i}
    \sum_i A_i(a)\left(\sum_j b_j+b_i\right)\right]^\uparrow .
 \tag{4.11}
$$

由 (4.7)、(4.8)，在这一单纯形内应计的积分至多为 $\mathcal N(a,B)/((n+1)!\,Q^2)$。每步取整均朝上。对各路径求和，再沿分割树相加。由 第 4.9 节 的数据得到

$$
 \begin{aligned}
 I_4&\le\frac{22112422000347131137809454}{120\,Q^2}
                    \le\frac{184271}{10^6},\\
 I_5&\le\frac{12838226969653068008163745}{720\,Q^2}
                    \le\frac{17831}{10^6}.
 \end{aligned}                                                     \tag{4.12}
$$

### 4.6 将六至八因子项投影到四个份额

令 $k=6,7,8$。给定四元组 $u$，写

$$
 H_j(u)=\sum_{\substack{I\subseteq\{1,2,3,4\}\\|I|=j}} c_j(u_I)
 \quad(1\le j\le4),\qquad H_4(u)=c_4(u).
$$

这里 $H_4$ 也是稍后把 $u$ 放回长向量时所需的四标记系数。另置

$$
 \begin{aligned}
 J(t)&=\frac{18}{5}\mathbf1_{t>37/100}
       -\frac32\mathbf1_{t>44/100}
       +\frac34\mathbf1_{t>50/100},\\
 K(u)&=-\frac{53}{2}(1-3r(u))+
                  \sum_{1\le i<j\le4}J(u_i+u_j)-6J(r(u)),\\
 W_k(u)&=\frac{1}{\binom{k}{4}}
       +\sum_{j=1}^4\frac{H_j(u)}{\binom{k-j}{4-j}}
       +\mathbf1_{k=6}\frac{K(u)}{15}.
 \end{aligned}                                                     \tag{4.13}
$$

按此选取分母就有恒等式

$$
           \sum_{\substack{I\subseteq\{1,\ldots,k\}\\ |I|=4}}
                  W_k(x_I)=S_4(x)\qquad(x\in\Delta_k).
 \tag{4.14}
$$

每个 $j$ 元子集在左边出现 $\binom{k-j}{4-j}$ 次。对于 $k=6$，每个四元子集的补集恰为一对。把 $r(x_I)$ 求和，每个份额出现五次，故 $\sum_I(1-3r(x_I))=15-3\cdot5=0$。每一对又恰在六个四元子集中出现，因此 $J$ 的两部分也相抵。如此可以在每个四元组内先作带符号的调整，再对 (4.14) 用三角不等式。

令

$$
 \begin{aligned}
 \Omega&=\{u:\alpha<u_1<u_2<u_3<u_4,\ r(u)>2\alpha\},\\
 B_m(r)&=\int_{\substack{\alpha<y_1<\cdots<y_m\\
                         y_1+\cdots+y_m=r}}
              \frac{dy_1\cdots dy_{m-1}}{y_1\cdots y_m}.
 \end{aligned}
$$

对 (4.14) 的每一项，按次序把选出的四项放在前面，其余项也按次序放在后面。换元保持测度，分母乘积不变。不同选择所得的有序区域互不相交，因为全体份额互异时重新排序就唯一确定了原来的四个位置。所有这些区域都包含在 $u\in\Omega$、后 $m=k-4$ 项属于 $B_m(r(u))$ 的积分域所给的集合中。于是

$$
                  I_k\le\int_\Omega
                \frac{|W_k(u)|}{u_1u_2u_3u_4}\,B_{k-4}(r(u))\,du .
 \tag{4.15}
$$

此处没有额外的 $\binom{k}{4}$。因所有被积函数有界且支集有界，上述换元和分次积分均合法。

### 4.7 补项的有理上界

置 $y=9r$。对 $y>2$ 定义

$$
 \begin{aligned}
 q(t)&=\frac16\left(1+\frac8{t+2}+\frac1{t+1}\right),\\
 g_2(y)&=(y-2)q(y-2),\\
 g_3(y)&=\frac{y(y-3)_+^2}{12(y-2)},\qquad
 g_4(y)=\frac{(y-4)_+^3}{6}.
 \end{aligned}
$$

我们有

$$
                    rB_m(r)\le g_m(9r)\qquad(m=2,3,4).
 \tag{4.16}
$$

当 $m=2$，部分分式分解给出

$$
 rB_2(r)=\int_{1/9}^{r/2}\left(\frac1t+\frac1{r-t}\right)\,dt
          =\log(9r-1).
$$

函数 $tq(t)-\log(1+t)$ 在 $t=0$ 为零，导数为 $t^4/(6(t+1)^2(t+2)^2)$，所以在 $t\ge0$ 上非负。

当 $m\ge3$ 时，$r\le m/9$ 则区域为空。否则写 $y_i=1/9+z_i$，展开乘积并保留常数项与一次项，得

$$
       \prod_{i=1}^m y_i\ge 9^{-(m-1)}\bigl(r-(m-1)/9\bigr).
$$

对 $m=3$，有序区域的面积为 $(r-3/9)^2/12$。这是平移后的单纯形面积除以 $3!$。对 $m=4$，前三个坐标的上界依次为 $r/4,(r-1/9)/3,(r-2/9)/2$，故体积至多 $(r-4/9)^3/24$。代入分母下界，前者给出 $g_3$。后者给出 $y(y-4)^3/(24(y-3))$，再用 $y/(y-3)\le4$ 即得 $g_4$。

记 $x=\widehat u=(u,r)$。由 (4.15) 和 (4.16)，所需的联合上界化为

$$
 I_6+I_7+I_8
 \le \int_\Omega\sum_{k=6}^8
           |W_k(u)|\,g_{k-4}(9r)\,D(x)\,du .
 \tag{4.17}
$$

这里 $D(x)=1/(u_1u_2u_3u_4r)$，来自 (4.16) 左端的 $r$ 已计入分母。初始非负线性型为

$$
        9u_1-\sigma,\ u_2-u_1,\ u_3-u_2,\ u_4-u_3,\ 9r-2\sigma ,
        \qquad \sigma=u_1+u_2+u_3+u_4+r .
$$

补项 $r$ 与 $u_4$ 之间没有次序限制。只有在计算 $c_4(u)$ 的时候才需检验 $u_4<r$。

### 4.8 三个投影积分共用的单纯形

采用 第 4.5 节 的覆盖规则，向量有五个坐标。在各个最终区域上分别检查五个整数型 $a,b,c,d,e$ 的值是

$$
             800H_1,\quad800H_2,\quad800H_3,\quad-800H_4,\quad800K .
$$

第四个型含有负号。由 (4.13) 直接得到表示 $420\cdot800W_k$ 的三个整数型

$$
 \begin{aligned}
 a_6&=22400\sigma+42a+70b+140c-420d+28e,\\
 a_7&= 9600\sigma+21a+42b+105c-420d,\\
 a_8&= 4800\sigma+12a+28b+84c-420d .
 \end{aligned}                                                     \tag{4.18}
$$

式 (4.11) 中仍用 $A_i(a_k)$，故最后还需除以 $420$。下面给出替换 $B_i$ 的整数 $b_{ki}$，使任意重心坐标下

$$
             g_{k-4}(9r)D(x)\le\sum_i\lambda_i b_{ki}/Q .
 \tag{4.19}
$$

设 $Y_i=9(v_i)_5$。所有投影射线均满足 $Y_i\ge2$。先处理 $k=7,8$。$g_3,g_4$ 延拓到 $2$ 时取零，在 $[2,\infty)$ 上单调不减。对 $g_3$ 可在 $y>3$ 时写成 $(y-3)\bigl((y-2)+1-2/(y-2)\bigr)/12$ 看出。取

$$
 \begin{aligned}
 R&=\max_i[QY_i]^\uparrow,\qquad
 L_3=\left[\frac{R(R-3Q)_+^2}{12Q\max(1,R-2Q)}\right]^\uparrow,\qquad
 L_4=\left[\frac{(R-4Q)_+^3}{6Q^2}\right]^\uparrow,\\
 b_{7i}&=[B_i L_3/Q]^\uparrow,\qquad b_{8i}=[B_i L_4/Q]^\uparrow .
 \end{aligned}
$$

由 $9r=\sum_i\lambda_iY_i\le R/Q$ 及 (4.8)，即得 (4.19)。

对 $k=6$，使用两个因子各自的顶点估计，取

$$
 \begin{aligned}
 U_i&=[Q(Y_i-2)]^\uparrow,\qquad
 V_i=[Qq(Y_i-2)D(v_i)]^\uparrow,\qquad
 U=\sum_i U_i,\quad V=\sum_i V_i,\\
 b_{6i}&=\left[\frac{(U_iV+V_iU)^2}{4QUV}\right]^\uparrow .
 \end{aligned}
$$

因为 $9r-2$ 是仿射函数，$9r-2\le\sum_i\lambda_i U_i/Q$。另一方面，将 $q(9r-2)$ 的三项分别用 (4.8)，后两项各在分母增加一个正仿射因子 $9r$ 或 $9r-1$，得到

$$
                  q(9r-2)D(x)\le\sum_i\lambda_i V_i/Q .
$$

$U,V$ 均严格为正。以 $A=\sum_i\lambda_i U_i$、$B=\sum_i\lambda_i V_i$，则

$$
       AB\le\frac{(AV+BU)^2}{4UV}
            \le\sum_i\lambda_i\frac{(U_iV+V_iU)^2}{4UV}.
$$

第一步来自 $(AV-BU)^2\ge0$，第二步来自平方函数的凸性。两边再除以 $Q^2$ 就证得 (4.19)。此法使这里仍可用二次式积分 (4.7)。

对每条路径求 $\sum_{k=6}^8\mathcal N(a_k,b_k)$，再对所有路径求和。第 4.9 节 所列的整数计算给出

$$
 I_6+I_7+I_8\le
 \frac{4475886192171806164305980087}{720\cdot420\,Q^2}
 <\frac{15028}{10^6}.
 \tag{4.20}
$$

这是对三项和的一次估计，三项不需要各自另定上限。

### 4.9 整数证书的复核方法

以下文件名均相对于随附证明源码的 `Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/`。大表只需提供切割次序、射线、分片上的整数型和 (4.10) 的投影选择。每个符号、行列式和积分上界均可从中重算。下表给出三棵树的根，其中十六进制数表示初始条件表的编码。

| 区域 | 根结点 | 初始条件 | 根处整数和 |
|---|---|---|---:|
| $\Delta_4$ | `Four.section0` | `Four.walls` | 22112422000347131137809454 |
| $\Delta_5$ | `Five.b1356` | `0x165615535f85` | 12838226969653068008163745 |
| $\Omega$ | `Six.b658` | `0x109ad9d76685` | 4475886192171806164305980087 |

四因子树全在 `SharesData4.lean` 中。根处的 `verified` 把显式列出的四个线性型与 第 4.5 节 的初始条件对应起来。另两树的数据如下。

| 树 | 射线与系数表 | 线性型与分支程序 | 结点数据 |
|---|---|---|---|
| 五因子 | `SharesDictionaries5.lean` | `SharesProgram5.lean` | `SharesData5A0.lean` 至 `SharesData5A18.lean` |
| 六至八因子 | `SharesDictionaries6.lean` | `SharesProgram6.lean` | `SharesData6A0.lean` 至 `SharesData6A8.lean` |

五因子树按 `b0` 至 `b1356` 给出，共 8985 个最终区域、109730 条完整射线路径。投影树按 `b0` 至 `b658` 给出，共 4513 个最终区域、53463 条完整射线路径。结点可表示一棵子树，故结点编号数与区域数不同。复核可以直接用任意精度整数，下面详述从这些文件读出数学数据的约定。

**数位与字典。** 从非负整数 $z$ 依次读指定基数 $b$ 的一位，指输出 $z\bmod b$ 并以 $\lfloor z/b\rfloor$ 代替 $z$。编号从零起。带偏置的数位读出后再减去指定偏置。

1. 四坐标射线按每组 64 条储存在 `vertexTable`，每条连续四个 $2^{12}$ 进位。五坐标射线也按每组 64 条存放，在 `vertexTable` 或 `vertexBlock` 中读出该组的基数和编码，按同一基数每条读五位。各坐标都要加一才得到正整数 $p_{ji}$。投影表的 `point` 要求 $d_i<131072$ 且 $2d_i\le9p_{5i}$，若候选不合格就按定义用 $(1,1,1,1,2)$ 代替。所有几何测试均针对实际得到的射线重新进行。
2. 分界型见 `boundary` 或 `raw`，每个系数占七位二进制，偏置 $64$。五因子与投影程序分别有 456、512 个基本型。`rev` 表用 $1024$ 进位，核对反向编号给出的型确为原型的相反数。直接使用整数向量时只需对切割右支取负。
3. 最终区域的第一个整数给出分片系数。四、五因子树各坐标占十八位二进制，偏置 $131072$。投影树先依次按 $4,64,2048,256,32$ 为基数读出五个索引。按 `basis` 查 `block0` 至 `block4`，每条占 $90$ 位，按同一十八位规则得到 (4.18) 中的五个型。

**区域与射线树。** 四因子树的 `cut i` 和另两树的 `t i` 表示沿编号 $i$ 的型切割。`cell 4 z code` 或 `c z code` 给出一个最终区域，$z$ 为上述第一个整数。对第二个整数 `code`，按下表取四个基数。

| 树 | 射线编号 $b_p$ | 面编号 $b_f$ | 局部编号 $b_v$ | 分支数 $b_s$ |
|---|---:|---:|---:|---:|
| 四因子 | 512 | 128 | 16 | 8 |
| 五因子 | 16384 | 256 | 64 | 16 |
| 投影 | 8192 | 256 | 64 | 16 |

先读一个 $b_v$ 进位得局部表长，再按 $b_p$ 读出相应数目的全局射线编号。余数按下列规则从深度 $l=n$ 递归读取。

* $l=0$ 时返回，不再读数。
* 读一个 $b_v$ 进位，选出局部表中的射线。若局部编号越界，按 `SharesCodec.lean` 的约定使用全局第 0 条射线，完整路径仍须通过前述局部表成员检查。
* 若 $l\ge3$，读一个 $b_s$ 进位加一得到分支数。若 $l=1,2$，分支数固定为一。
* 每个分支读一个 $b_f$ 进位为面编号，随即递归读出该分支的深度 $l-1$ 子树，再读下一个分支。各分支的面编号组成 (4.10) 中的表 $B$。

对每个最终区域，先按 第 4.5 节 以全部局部射线判定分片表达式，后按 (4.10) 检查射线树，最后仅对完整路径求 (4.11)。对于投影树，在同一路径上分别使用 (4.18)、(4.19) 的三组数并相加。这样可以逐块复核，完全不需要寻找切割面或构造三角剖分。

**核对合并。** 四因子的 `section` 结点直接写出所用条件表。另两树中，`Win h N` 表示条件表编码为 $h$，该子树的整数和为 $N$。从 $h$ 读一个 $64$ 进位为长度，随后读相应数目的 $256$ 进位为各条件的编号。`join` 的两个子表须分别为母表前加切割型、前加其相反型，两个整数和必须相加为母结点的整数。五因子的最后一步在第 56 号型切割，子结点为 `b0` 和 `b1355`，相应整数满足

$$
 5043820525983+12838226969648024187637762
    =12838226969653068008163745.
$$

投影树最后一步在第 25 号型切割，子结点为 `b0` 和 `b657`。根处分别核对条件表与 第 4.5 节、第 4.7 节 所列初始条件相符。这就排除了只验证若干局部区域而漏掉其余积分域的可能。

**同时检查多个线性型。** 复算时可以逐一取整数内积。随附证明中采用的同时计算法与此等价。对五坐标射线，分界型 $f$ 的各系数在 $[-64,63]$ 中，$d_i<2^{17}$，故 $|f(p_i)|<2^{23}$。以 $2^{24}$ 为基数，将每个测试的 $2^{23}-1\pm f(p_i)$ 放在对应的数位中，两种符号都不会跨位。取每位最高比特就分别判断出正、负，二者都未置位时为零。对局部表的正负比特分别取并，就能实现 第 4.5 节 的分支规则。具体的仿射系数相加则用 $2^{32}$ 进位和 $2^{31}$ 的偏置，每次相加后减去一次零向量的编码。`Program.agrees` 核对分支、原子型和递推表达式一致，原子系数绝对值至多 $131072$，每条求值路径上相加的原子数至多 $4096$，故各中间系数绝对值至多 $2^{29}$，足以保证编码单射。相关检验见 `SharesPacked.lean` 与 `SharesIncidence.lean`。

### 4.10 严格余量与有限列的选取

合并 (4.6)、(4.9)、(4.12)、(4.20)，在端点得到

$$
 \begin{aligned}
 \sum_{k=2}^5 I_k
   &\le\frac{567839+215031+184271+17831}{10^6}
     =\frac{984972}{10^6},\\
 1-\sum_{k=2}^8 I_k
   &\ge \frac{15028}{10^6}
       -\frac{4475886192171806164305980087}{720\cdot420\cdot10^{24}}
       >0.
 \end{aligned}                                                     \tag{4.21}
$$

最后一个严格不等式只需交叉相乘。右端恰好等于

$$
 \frac{68581007828193835694019913}{302400000000000000000000000000}
      >0.000226789 .
$$

九个份额若都大于 $1/9$，总和已大于一，所以 $\Delta_9$ 是空集。

还需把 (4.1) 中的理想系数函数换成第 2 节允许的有限矩形列。这里必须在所有因子数上同时替换同一个函数。以下论证还处理矩形为闭集、长列的划分要在整个矩形上固定等要求。

对每个长度都有定义、每一长度上有界可测的函数族 $G$，记

$$
             \mathcal I(G)=\sum_{k=2}^8\int_{\Delta_k}|G(x)|\,d\mu_k(x).
$$

若 $G_l$ 对每一长度有共同的界且逐点收敛到 $G$，则 $\mathcal I(G_l)\to\mathcal I(G)$。事实上在 $\Delta_k$ 上密度不超过 $9^k$，区域体积有限。此结论在各 $G_l$ 和 $G$ 都加上任意一个固定有界可测函数族后仍成立。

称函数族 $G$ **可实现**，若对于任意固定的有界可测背景 $B$，只要 $\mathcal I(G+B)<1$，就有某个有限列族 $\mathcal C$，各列具有共同正余量，且

$$
                \mathcal I\bigl((F_{\mathcal C}-1)+B\bigr)<1 .
$$

空列族说明零函数可实现。可实现函数族之和仍可实现。先把第二项连同背景固定，替换第一项，再把已经选好的有限列贡献连同背景固定，替换第二项。拼接两个列族并取两个余量的较小者即可。此外，可实现函数族的一致有界逐点极限仍可实现，因为加上固定背景后，只需由严格不等式选取极限序列中足够靠后的一项，再对这一项使用定义。

对 $m$ 元函数 $f$ 定义

$$
             (\mathcal L_m f)(x)=
             \mathbf1_{m<k}\sum_{|I|=m}f(x_I).
$$

若对每个常数 $a$，$\mathcal L_m(af)$ 都可实现，就称 $f$ 可作局部系数。由上段，这类函数对有限线性组合和一致有界逐点极限封闭。确实，若 $|f_l|\le C$，则 $|\mathcal L_m(af_l)|\le\binom{k}{m}|a|C$。

我们证明每个在 $U_m$ 外为零的有界 Borel 函数都可作局部系数。

1. 可用有理闭盒 $R$ 的示性函数可作局部系数，因为 $\mathcal L_m(\mathbf1_R)=M_c$，给这列取系数 $a$ 即可。它的开内部也具有同一性质。对第 $l$ 次逼近，在每个坐标从内部选取两个有理端点，分别距原端点小于 $1/(l+1)$，仍保持下端小于上端。所得闭盒继承原余量和原划分，其示性函数逐点收敛到开内部的示性函数。
2. 上述开盒的有限交为空集或仍是这样一个开盒。故由容斥可处理有限并。对任意开集 $O$，$O\cap U_m$ 是所有包含于 $O$ 的这类开盒之并。每个点先在可用盒的内部取一个邻域，再缩成有理子盒即可。这些盒可数，取有限并的递增极限，知 $\mathbf1_{O\cap U_m}$ 可作局部系数。
3. 使 $\mathbf1_{E\cap U_m}$ 可作局部系数的 Borel 集 $E$ 包含全空间，对取补和两两不交的可数并封闭。取补时从 $\mathbf1_{U_m}$ 中减去，取不交并时有限部分和有共同界一。开集对有限交封闭且生成 Borel 集族，由单调类原理即得每一个 Borel 集都满足要求。最后用有界简单函数逐点逼近，再乘以 $\mathbf1_{U_m}$，便证明了断言。

各 $c_m$ 都满足这一断言的条件。它们在 $A_m$ 外为零，$P,T$ 在对应有序单纯形上有界，(4.1) 每步只对有限个子列求和，故归纳得有界性和 Borel 可测性。于是 $S_4-1=\sum_{m=1}^4\mathcal L_m c_m$ 可实现。以常数 $1$ 为背景应用 (4.21)，得到一个固定有限列族 $\mathcal C$ 及余量 $\delta_0>0$，使

$$
            \mathcal T(1/9,\mathcal C)
                    =\mathcal I(F_{\mathcal C})<1.
$$

这也说明了选取有理列的次序。先在每个极限处保留使总积分仍严格小于一的有限阶段，有限线性组合逐项替换。最后每个闭盒的端点是有理数，系数 $\alpha_c$ 为相应简单函数的值乘上线性组合中的因子，容斥时计入符号。证明只需要存在这样的有限阶段。

固定刚选得的 $\mathcal C$。当 $s\to1/9$ 时，$\Delta_k(s)$ 的示性函数在 $x_1\ne1/9$ 处收敛到 $\Delta_k$ 的示性函数。在 $s>1/18$ 时，积分密度由 $\Delta_k(1/18)$ 上的常数 $18^k\sup |F_{\mathcal C}|$ 控制。该常数有限，因为每列至多计数 $\binom{k}{n_c}$ 次。支配收敛适用于 $2\le k\le9$ 的每一项，包括端点为空的九因子项。故存在 $\eta>0$，使 $1/9-\eta<s<1/9$ 时仍有 $\mathcal T(s,\mathcal C)<1$。取 $\delta=\min(\delta_0,\eta)>0$。由于可用条件在减小余量时保持成立，这就证明了命题 2.3。

**证明索引**　命名空间为 `AdjacentPair.Shares`。下表列出各步的定义、检验及合并位置，数据入口见 第 4.9 节。

| 内容 | 源文件与结点 |
|---|---|
| 截止点连续性及九因子项 | `SharesMass.lean` 的 `continuousAt_total`、`mass_nine`、`witness_of_endpoint` |
| 可实现性、开域逼近与递推 | `SharesLimit.lean` 的 `realizable_limit`、`witness_of_charge`，`SharesRegion.lean` 的 `local_of_measurable`，`SharesRecurrence.lean` 的 `step_current`、`realizable_step` |
| 二因子项与二次式积分 | `SharesPair.lean` 的 `part_one`，`SharesCone.lean` 的 `integral_quad`、`Simplex.cap_integral`、`Simplex.jensen` |
| 三因子覆盖与整数和 | `SharesThreeData.lean` 的 `t0` 至 `t26`、`hit0` 至 `hit26`、`price`，`SharesThree.lean` 的 `cover`、`part_two`，`SharesTile.lean` 的 `triangle_bound` |
| 线性型、锥覆盖与积分 | `SharesFormula.lean`、`SharesFan.lean`、`SharesSheet.lean`、`SharesGrid.lean`、`SharesCodec.lean` |
| 四、五因子项 | `SharesGeometry4.lean`、`SharesScore4.lean`、`SharesFour.lean` 的 `part_three`，`SharesPull.lean`、`SharesGeometry5.lean`、`BatchSharesScore5.lean` 的 `Five.part_four` |
| 四份额投影 | `BatchSharesScore5.lean` 的 `Projection.signed_sum`、`projection_bound`、`high_ge`、`witness_of_ratio` |
| 投影密度与根结点 | `SharesEngine6.lean`，`BatchSharesTails.lean` 的 `high_le`、`weighted_bill`、`cap_six`、`cap_seven`、`cap_eight`，`SharesClosing.lean` 的 `Cone.Six.close` |
| 最终结论 | `SharesFinal.lean` 的 `witness` |

低维积分的源码中还定义了第五个递推步骤。它只在长度至少六时才有贡献，故前四个积分与本节的 $S_4$ 完全相同，见 `Projection.lump_eq`。投影与最后的列逼近使用的均为第四步的结果。

<a id="sec-5"></a>

## 5. 筛权的构造与平移均值

### 5.1 长列输入及参数的次序

本节从 (2.8)、(2.9) 和下面的长列平移估计推出定义 2.1。长列估计的证明从第 6 节开始。这里特意把它写成对整数窗的估计，便于看清它在本节只用一次的地方。

**长列平移估计（LT）**　给定 $\delta>0$，存在 $0<\kappa_0<1/9$，使得对任意 $\kappa_0<\kappa<1/9$ 和 $0<\xi<1/9-\kappa$，存在 $\sigma>0$，对充分大的 $X$ 有以下一致估计。设 $u,v$ 为实数，记 $w=u+v,\ j=2w-1,\ h=v-j$，要求

$$
 \frac59+\delta\le w\le\frac{23}{36}-\delta,\qquad
 v\le\frac{11}{36}-\delta,\qquad
 \delta\le h\le\frac16+\frac{\delta}{100},\qquad
 j+3v\le\frac{10}{9}-\delta .
 \tag{5.1}
$$

取整数 $1\le q\le X^\sigma$，正整数集合 $R\subset[X^u,2X^u]$、$L\subset[X^v,2X^v]$，其中每个元素的素因子都大于 $X^{\kappa_0}$。另要求 $L$ 的每个元素无平方因子，且其素因子都大于 $X^{h+\delta}$。实系数满足 $|b_r|,|c_\ell|\le625$。令 $I=[L_0,L_1]\cap\mathbb Z$，其中 $L_0,L_1\in\mathbb Z,\ X\le16L_0,\ L_1\le4X$，并置

$$
 E_I(n)=\mathbf1_I(n)\sum_{r\in R,\,\ell\in L} b_r c_\ell
 \left(\mathbf1_{qr\ell\mid n}-\frac{\mathbf1_{q\mid n}}{r\ell}\right).
$$

对任意有限集合 $S\subset\mathbb Z$，若 $|S|\ge X^\kappa$ 且 $|d|\le X^{1-\xi}$ 对所有 $d\in S$ 成立，则

$$
 \sum_{-6X\le x\le6X}
 \left|\mathbb E_{d\in S}E_I(x-d)\right|^2\le X^{1-\sigma}.
 \tag{5.2}
$$

这里没有附加的两两互素条件，也没有对 $S$ 的同余限制。允许的 $q$ 的长度和平方和的节省可以使用同一个指数，缩小 $\sigma$ 即可。

取 (2.8) 中的 $\mathcal C,\delta$，必要时把 $\delta$ 换成 $\min(\delta,1)$。按此 $\delta$ 从（LT）取 $\kappa_0$，然后依次固定

$$
 \max\left(\frac1{10},\kappa_0,\frac19-\frac{\delta}{2}\right)
 <s<\kappa<\frac19,\qquad
 \xi=\frac{1/9-\kappa}{3},
 \qquad \sigma\ \text{如（LT）}.
 \tag{5.3}
$$

最后固定一个实数 $\lambda$，使得 $0<\lambda<10^{-6}$，$100\lambda<\min(\delta,\xi,\sigma)$。$\lambda$ 是指数，和第 2 节的归一化因子 $\lambda_X$ 分开使用。本节写 $\mathcal L=\log X,\ Z=X^s$。除另有说明外，常数可以依赖刚才固定的各量、$K_0$ 和列族。所有 $o(1)$ 都对 (2.1) 的窗口以及 (2.3) 允许的平移集一致。特别地，在选定这些常数时没有指定 $\varepsilon$。下文常用

$$
 \mathcal L^B=o(W),\qquad W^B=X^{o(1)}
 \quad\text{对每个固定的 }B>0.
 \tag{5.4}
$$

第二式见第 2 节。第一式由 $\sum_{p\le t}\log p\sim t$ 用于 $t=z_X$ 得到，这个素数和的估计也直接跟随 (2.9) 的平凡特征情形。

### 5.2 按素因子的对数分箱

令 $N=\mathcal L^{12}$，$x_i=s+i/N$，用下列互不相交的区间给素数加上编号 $i$，

$$
 B_i=(X^{x_i},X^{x_{i+1}}],\qquad
 0\le i<\lceil2N\rceil .
$$

只对 $Z<p\le X^2$ 编号。编号也可以直接定义为使 $x_i<(\log p)/\mathcal L\le x_{i+1}$ 的唯一整数 $i$。对递增素数列 $p_1<\dots<p_k$，$2\le k\le9$，在所有编号都存在且 $i_1<\cdots<i_k$ 时给权

$$
 f_X(p_1\cdots p_k)=F_{\mathcal C}(x_{i_1},\dots,x_{i_k}).
 \tag{5.5}
$$

右边用 (2.6) 的有限计数公式，故可在所有坐标向量上求值。素数给权 $1$，其余正整数及 $0$ 给权 $0$。所求的函数是

$$
 V(x)=\lambda_X f_X(|x|).
 \tag{5.6}
$$

素因子分解的唯一性保证 (5.5) 无歧义。每个 $M_c$ 至多为 $\binom{k}{n_c}$，因此存在固定常数 $C$ 控制 $|f_X|$。当 $X/8\le x\le2X$ 时，$V(x)\ne0$ 蕴涵 $p\mid x\Rightarrow p>Z$，这里和下文符号 $p$ 专指素数。支集与上界已经得到。

要注意有两种不同的边界问题。第一种是同箱、盒壁及乘积窗的边界，它们在单窗口极限中由零测集处理。第二种是在频率估计里把 (5.5) 换成整除和时产生的边界。那时需要定量控制误差，尤其要在指定的模 $W$ 剩余类中控制误差。两步所用的分箱始终相同。

### 5.3 由整数上的计数得到单纯形积分

先证一个随模数及区间变化的均值公式。对 $q\mid W,\ (a,q)=1$ 及

$$
 X/16\le A<B\le4X,\qquad B\le2A,\qquad A\le (B-A)X^{1/500},
$$

把在 $(A,B]$ 内与 $a$ 模 $q$ 同余的整数上的求和乘以 $\varphi(q)\mathcal L/(B-A)$，记此运算为 $\mathcal A$。则一致地有

$$
 \begin{aligned}
 \mathcal A(\mathbf1_{\mathbb P})&=1+o(1),\\
 \mathcal A(f_X)&=\gamma+o(1),\qquad
 \gamma=1+\sum_{k=2}^9\int_{\Delta_k(s)}F_{\mathcal C}(x)\,d\mu_k(x),\\
 \mathcal A(|f_X-\mathbf1_{\mathbb P}|)&=\mathcal T(s,\mathcal C)+o(1).
 \end{aligned}
 \tag{5.7}
$$

为此，先在 (2.9) 中取 $\tau=0$。去掉高次素数幂的总费用为 $O(\sqrt y\log^2(2y))$，再用特征正交及分部求和，得到对 $2\le a_0<b_0\le2a_0$ 及既约剩余类 $a'$ 有

$$
 \sum_{\substack{a_0<p\le b_0\\p\equiv a'\bmod q}}1
 =\frac1{\varphi(q)}\int_{a_0}^{b_0}\frac{dt}{\log t}
    +O_{K_0}\big(\sqrt{a_0}\log^2(8qa_0)\big).
 \tag{5.8}
$$

正交展开带有 $1/\varphi(q)$，所以误差没有多出一个模数。由此立即得到 (5.7) 第一式。

固定 $k=d+1\ge2$，先对前 $d$ 个有序位置独立求和，记 $m=p_1\cdots p_d$。所有 $p_i>Z$，所以 $(m,q)=1$。把最后一个素数 $p$ 的条件写为

$$
 A/m<p\le B/m,\qquad p\equiv a\overline m\bmod q .
$$

在这层求和内检验全部编号的严格递增条件，并使用 (5.5) 或其绝对值。条件不满足时权重置零。外层的求和权取 $1/m$，内层的归一化于是为 $\varphi(q)\mathcal L/((B-A)/m)$。只要内层可能非空，便有 $A/m\ge Z/2$。用 (5.8) 对无附加编号条件的整段作上界，主项是 $O_s(1)$，归一化误差至多为

$$
 O\left(\frac{W X^{1/500}\mathcal L^3}{\sqrt{Z/2}}\right)=o(1).
$$

这就给出与前缀无关的支配常数。

下面给出把外层的 $1/m$ 权化成固定测度的一种做法。由 (5.8) 取 $q=1$ 再分部求和，有常数 $B_1$ 使

$$
 \sum_{p\le t}\frac1p=\log\log t+B_1+o(1).
$$

定义 $P_X(t)=\exp(\sum_{p\le t}1/p-\log\mathcal L-B_1)$。在测度 $dz/z$ 下，区间 $(P_X(p-1),P_X(p)]$ 的质量正好是 $1/p$。把 $z$ 落在该区间时所取的素数记为 $p_X(z)$。因为 $P_X(X^b)\to b$ 对每个固定 $b>0$ 成立，固定 $s<z<2$ 时有

$$
 \frac{\log p_X(z)}{\mathcal L}\longrightarrow z .
$$

确实，只需用 $X^{z-\epsilon'}$、$X^{z+\epsilon'}$ 的像从两侧夹住 $z$。区间 $Z<p\le X^2$ 所占的全部质量最终支撑在 $[s/2,3]$ 内，域外取零。对前 $d$ 个位置分别作此代换，得到固定紧盒内相对于 $\prod_{i\le d}dz_i/z_i$ 的积分。

若某 $z_i<s$ 或 $z_i>2$，由 $P_X(X^s)\to s$ 和 $P_X(X^2)\to2$ 可知被积函数最终为零。删去 $z_i=s,2$ 的零测超平面后，只需在 $(s,2)^d$ 内考察极限。记 $z_k=1-\sum_{i\le d}z_i$。内层整个区间中，$\log p/\mathcal L$ 一致趋向 $z_k$，这是由于 $A,B\asymp X$。删去某坐标等于 $s$、两个坐标相等、坐标落在某个 $R_c$ 的端面上等有限个仿射超平面，它们都是零测集。在其余点，编号的先后、是否保留末坐标及各标记是否计入全部最终稳定。若不在 $\Delta_k(s)$ 中，极限为零。若在其中，(5.8) 给出末层的极限因子 $1/z_k$，权重则趋向 $F_{\mathcal C}(z)$ 或 $|F_{\mathcal C}(z)|$。由支配收敛定理就得到 (5.7) 的两种合数积分。此论证可以沿任意满足假设的 $A,B,q,a$ 序列进行，因而给出所说的一致性。这里对 $|f_X-\mathbf1_{\mathbb P}|$ 使用了不同 $k$、不同严格递增素数列不可能表示同一整数这一事实。

对 (2.1) 的窗口，将 $(l-1,r]$ 等分成固定个数的近等长小段，使每段都符合 (5.7)，例如取二十段，端点取整。又 $|G|=(r-l+1)/W+O(1)\ge X/(10W)$。取 $q=W$ 即得 (2.4)，其中可取

$$
 \eta=\frac{1-\mathcal T(s,\mathcal C)}2>0,\qquad
 \gamma\ge1-\mathcal T(s,\mathcal C)>0.
 \tag{5.9}
$$

### 5.4 乘积盒与连续密度

还要证明对任意 $S$ 的平移均值。以下均取满足 (2.1) 的 $G$ 和满足定义 2.1 的 $S,D$。固定

$$
 Q=\lfloor X^\lambda\rfloor,\qquad U=\lfloor X^{10\lambda}\rfloor,\qquad
 M=\lfloor X^{1-100\lambda}\rfloor,\qquad
 H=\lfloor X^{1-110\lambda}\rfloor,\qquad H_0=\lfloor X^{999/1000}\rfloor.
 \tag{5.10}
$$

在 $\mathbb Z$ 上将有限支撑函数的傅里叶和写成 $\widehat b(\alpha)=\sum_n b(n)e(n\alpha)$，$\alpha\in\mathbb T=\mathbb R/\mathbb Z$，积分取质量为 $1$ 的 Haar 测度。平移平均对应的乘子为

$$
 A_S(\alpha)=\mathbb E_{d\in S}e(d\alpha),\qquad
 |A_S|\le1,\qquad \int_{\mathbb T}|A_S|^2=\frac1{|S|}.
 \tag{5.11}
$$

取 $1\le k\le9$ 和严格递增的编号，组成乘积盒 $\mathcal B=\prod_{j=1}^k B_{i_j}=\prod_j(a_j,b_j]$。只保留满足 $\prod b_j\ge X/5$、$\prod a_j\le15X/8$ 的盒。任意至多九个箱的上端点乘积与下端点乘积之比至多为

$$
 \exp(9\mathcal L/N)\le1+\vartheta,\qquad
 \vartheta=18\mathcal L^{-11}.
$$

故保留的盒均有 $\prod a_j>X/6,\ \prod b_j\le2X$。令 $Y=2X$，定义

$$
 \begin{aligned}
 R_{\mathcal B}(n)&=\#\{(p_1,\ldots,p_k)\in\mathcal B:p_1\cdots p_k=n\},\\
 C_{\mathcal B}(y)&=\int_{\mathcal B}\mathbf1_{t_1\cdots t_k\le y}
                         \prod_{j=1}^k\frac{dt_j}{\log t_j},\qquad
 \rho_{\mathcal B}(n)=C_{\mathcal B}(n)-C_{\mathcal B}(n-1),\\
 c_{\mathcal B}&=\mathcal L F_{\mathcal C}(x_{i_1},\ldots,x_{i_k}),\qquad
 R(n)=\sum_{\mathcal B} c_{\mathcal B} R_{\mathcal B}(n),\qquad
 g(n)=\sum_{\mathcal B} c_{\mathcal B}\rho_{\mathcal B}(n).
 \end{aligned}
 \tag{5.12}
$$

两类序列在 $[1,Y]$ 外均取零。记 $B_* = 1+\sum_{\mathcal B}|c_{\mathcal B}|\ll \mathcal L^{109}$。整数 $n$ 最多由一个这样的有序素数列给出。因此 $|R(n)|\ll\mathcal L$，并且

$$
 R(n)=\mathcal L f_X(n)\quad (X/5\le n\le15X/8).
 \tag{5.13}
$$

在此区间以外，$R$ 的支集至多各向外伸出 $2X\vartheta$。对 $x\in G,d\in S$，因 $D=o(X)$，(5.13) 适用于 $x-d$。

连续密度满足一个与盒无关的估计，

$$
 \|\rho_{\mathcal B}\|_\infty+\sum_n|\rho_{\mathcal B}(n+1)-\rho_{\mathcal B}(n)|\ll1.
 \tag{5.14}
$$

事实上，单个因子的密度为 $\mathbf1_{(a,b]}(t)/\log t$，其上界与总变差都为 $O(1)$。若已有的乘积密度为 $f$，加一个因子后密度为 $\int_a^b f(y/t)\,dt/(t\log t)$。伸缩不增加总变差，且 $\int_a^b dt/(t\log t)\le1$，因 $b\le2a,\ a\ge2$。最后在单位区间上积分也保持这一上界。特别地，$\|g\|_\infty+\operatorname{Var}(g)\ll B_*$。

### 5.5 乘法扭曲与加法短窗

为便于同时处理模 $W$ 的类和远离小分母的频率，先逐盒证明一个方差估计。给定 $1\le d\le X$、模 $d$ 的特征 $\chi$，置 $\epsilon_\chi=\mathbf1_{\chi=\chi_0}$。对满足 $1\le h$、$24h\le X$ 的整数 $h$ 有

$$
 \sum_{m\in\mathbb Z}\left|
 \sum_{m-h<n\le m}\big(R_{\mathcal B}(n)\chi(n)-\epsilon_\chi\rho_{\mathcal B}(n)\big)
 \right|^2
 \ll \mathcal L^{36}\left(Xh+\epsilon_\chi\frac{Xh^2}{Z}\right).
 \tag{5.15}
$$

下面推导中保留第二项前面的 $\epsilon_\chi$，因为稍后对所有特征求和时，这项只能出现一次。

将离散测度 $\sum_{p\in(a,b]}\chi(p)\delta_{\log p}$ 与连续测度 $dt/\log t$ 在 $(a,b]$ 上经 $t\mapsto\log t$ 的像分别记为 $\nu$ 和 $\mu$。对 $|\tau|\le X^3$，(2.9) 去掉素数高次幂后用 $1/\log t$ 分部求和，得到

$$
 \widehat\nu(\tau)=\epsilon_\chi\widehat\mu(\tau)+O(\sqrt a\,\mathcal L^2),
 \qquad |\widehat\mu(\tau)|\ll \frac a{1+|\tau|}.
$$

此处实轴变换用 $\exp(-i\tau y)$。在第一式的分部求和中，扭转因子 $p^{-i\tau}$ 已包含在 (2.9) 的前缀和内，需要求导的只有 $1/\log t$。高次幂的扭转因子模长也至多为一，所以不会出现正幂的 $|\tau|$。后一式以 $t^{1-i\tau}/(1-i\tau)$ 为原函数作分部积分即可。令 $\mathcal D=\nu_1*\cdots*\nu_k-\epsilon_\chi\mu_1*\cdots*\mu_k$。展开乘积，全部为误差的项至多为 $O(\sqrt X\mathcal L^{18})$。混合项至少有一个误差因子提供 $Z^{-1/2}$，至少有一个连续因子提供 $(1+|\tau|)^{-1}$。全连续项已经消去，故

$$
 |\widehat{\mathcal D}(\tau)|\ll
 \mathcal L^{18}\left(\sqrt X+
       \epsilon_\chi\frac{X}{\sqrt Z(1+|\tau|)}\right)
 \quad (|\tau|\le X^3).
$$

较高频率用总变差 $O(X)$。对 $0\le t\le5$，长度为 $t$ 的区间指标的变换至多为 $\min(t,2/|\tau|)$，其平方积分为 $2\pi t$。所以由 Plancherel 公式，

$$
 \int_{\mathbb R}|\mathcal D((y,y+t])|^2\,dy
 \ll\mathcal L^{36}\left(Xt+\epsilon_\chi X^2t^2/Z\right)+X^{-1}.
 \tag{5.16}
$$

说明如何由固定对数长度恢复固定加法长度。记 $F(b)=\mathcal D((-\infty,\log b])$，$b\le0$ 时取零。因 $\mathcal D$ 支撑在 $[\log(X/6),\log(2X)]$ 上且 $X/6-h\ge X/8$，差 $F(b)-F(b-h)$ 非零时两个端点都在 $[X/8,3X]$ 内。取中介点 $c$ 在 $[b,b+h]$ 上平均，以

$$
 |F(b)-F(b-h)|^2
 \le2|F(c)-F(b)|^2+2|F(c)-F(b-h)|^2
$$

估计。分别取 $a=b$ 或 $a=b-h$，换元 $y=\log a,\ t=\log(c/a)$。雅可比为 $ac\ll X^2$，且 $0\le t\le16h/X$。因而对 $b$ 积分的结果至多为 (5.16) 右端在此 $t$ 范围上的积分乘 $O(X^2/h)$，恰为 (5.15) 的量级。最后在 $b\in[m,m+1)$ 上，离散部分的两个截点都不变，连续部分的变化由 (5.14) 的密度证明至多为 $O(1)$。总计增加 $O(X)$ 的平方误差，被 (5.15) 吸收。

### 5.6 等差窗的方差

定义

$$
 P_d(n)=\frac d{\varphi(d)}\mathbf1_{(n,d)=1},\qquad
 D_J(\alpha)=\sum_{0\le i<J} e(i\alpha).
$$

对任意 $d,J\ge1,\ 24dJ\le X$，有

$$
 \int_{\mathbb T}|D_J(d\alpha)|^2
 \left|\widehat{R_{\mathcal B}-P_d\rho_{\mathcal B}}(\alpha)\right|^2\,d\alpha
 \ll X\mathcal L^{37}(J+J^2/Z).
 \tag{5.17}
$$

为证此式，令 $b=R_{\mathcal B}-P_d\rho_{\mathcal B}$，$I_m=(m-dJ,m]$。左边由 Parseval 化成 $\sum_n|\sum_{0\le i<J}b(n-id)|^2$。对固定 $m$，将 $I_m$ 分成模 $d$ 的类，各类末项依次取遍 $m-d+1,\ldots,m$，故上式恰为

$$
 \frac1d\sum_m\sum_{a\bmod d}
       \left|\sum_{n\in I_m,\ n\equiv a\bmod d} b(n)\right|^2 .
$$

先看单位类。暂以 $\sum_{I_m}\rho_{\mathcal B}/\varphi(d)$ 代替每类应减去的连续项。由特征正交，变更后的各类平方和是 (5.15) 左端相应窗口内平方的特征平均。代入 $h=dJ$，再除以 $d$，得到

$$
 \ll X\mathcal L^{36}\left(J+\frac d{\varphi(d)}\,\frac{J^2}{Z}\right).
$$

对每一类，$\mathbf1_{n\equiv a\bmod d}-1/d$ 在任意区间内的和至多为 $1$，由 (5.14) 和分部求和，原连续项与替代量的差为 $O(d/\varphi(d))$。恢复时用 $|a+b|^2\le2|a|^2+2|b|^2$，另付 $O(X(d/\varphi(d))^2)$ 即可。由素数倒数和公式有 $d/\varphi(d)\ll\log(2d)$。

非单位类只剩 $R_{\mathcal B}$。每类在窗中有 $J$ 个位置，每个整数只被 $dJ$ 个窗覆盖。柯西不等式给出这一部分至多为 $J^2\sum_{(n,d)>1}|R_{\mathcal B}(n)|^2$。若求和项非零，则某个 $p\mid d,\ p>Z$ 整除 $n$。这样的 $p$ 至多 $O(\mathcal L)$ 个，且 $R_{\mathcal B}(n)\le9!$，故费用 $\ll J^2 X\mathcal L/Z$。三项合起来就是 (5.17)。

### 5.7 局部密度的拼合与恢复

若只用 $g$ 逼近 $R$，固定小模数上的单位类偏差仍然存在。我们把所有需要的局部密度拼成一个函数。记 $\mu$ 为 Möbius 函数，定义

$$
 c_r(n)=\sum_{j\mid r}\mu(r/j)P_{Wj}(n),\qquad
 \mathcal M(n)=\sum_{r\le U}c_r(n),\qquad
 b(n)=g(n)\mathcal M(n).
 \tag{5.18}
$$

这里 $c_r$ 和 (5.12) 中按盒编号的 $c_{\mathcal B}$ 各有自己的下标。写

$$
 d_p(n)=\frac p{p-1}\mathbf1_{p\nmid n}-1,\qquad
 T(n)=\sum_{\substack{m\le U\\\mu^2(m)=1\\(m,W)=1}}
                   \prod_{p\mid m}d_p(n).
$$

则 $\mathcal M=P_W T$。事实上 $P_{Wj}=P_W\prod_{p\mid j,\ p\nmid W}(1+d_p)$，对 $j\mid r$ 反演后，只有 $r$ 无平方因子且 $(r,W)=1$ 时留下 $P_W\prod_{p\mid r}d_p$。空积取 $1$。特别有 $|T|\le U$。

在步长 $Wq$ 的等差数列上，$c_r$ 按步数看有周期 $r$。若 $r\mid q$，它等于出发点上的值。若 $r\nmid q$，周期均值为零，因为非零项中至少有一个 $p\mid r,\ p\nmid Wq$，在该素数上的均值为零，其他因子按中国剩余定理独立。因此当 $q\le U$ 时，所有周期均值之和为 $\sum_{r\mid q}c_r=P_{Wq}$。沿该等差数列任取一段有

$$
 \left|\sum_{n\text{ 在此段}}(\mathcal M(n)-P_{Wq}(n))\right|
 \ll W^2U^4.
 \tag{5.19}
$$

这里逐项丢掉完整周期，余段长度至多 $r$，$|c_r|\le W$，甚至给出 $O(WU^2)$。

另一个需要的结论是

$$
 \mathbb E_{x\in G}\left|\mathbb E_{d\in S}T(x-d)-1\right|^2=o(1).
 \tag{5.20}
$$

展开平方并删去空积。对 $d=e$ 的项用 $O(U^2/|S|)=o(1)$。对 $d\ne e$，每一对 $m,m'\le U$ 的乘积按 $G$ 的步数有周期 $[m,m']\le U^2$，因各自与 $W$ 互素，换成整周期均值的总费用至多为 $O(U^4/|G|)=o(1)$。若 $m\ne m'$，有某个素数只出现一次，故整周期均值为零。若 $m=m'>1$，它等于

$$
 \prod_{p\mid m}
 \begin{cases}
  1/(p-1),&p\mid d-e,\\
  -1/(p-1)^2,&p\nmid d-e .
 \end{cases}
$$

这是分别对 $x\bmod p$ 的一个或两个特殊剩余类直接求均值得到的。取绝对值后，对所有 $m>1$ 的和至多为

$$
 \exp\left(\sum_{p>z_X}\frac1{(p-1)^2}
     +\sum_{\substack{p>z_X\\p\mid d-e}}\frac1{p-1}\right)-1=o(1).
$$

第一项是收敛级数的尾。第二项中 $z_X<p\le\mathcal L$ 的倒数和至多为 $\log\log\mathcal L-\log\log z_X+o(1)=o(1)$。大于 $\mathcal L$ 的素因子至多有 $\log(2X)/\log\mathcal L$ 个，因为 $0<|d-e|\le2X$。这就证明了一致的 (5.20)。

现在只须证一个平方估计，

$$
 W\sum_{x\equiv a\bmod W}
   \left|\mathbb E_{d\in S}(R-b)(x-d)\right|^2=o(X).
 \tag{5.21}
$$

先说明它为何足够。对 $x\in G$ 考虑 $(x-H_0,x]$ 内 $R$ 的平均，因 (5.13) 和 (5.7) 取 $q=1$，这个平均一致为 $\gamma+o(1)$。由 (5.15) 取 $d=1$，把 $R$ 换成 $g$ 造成的平均误差在 $G$ 上的均方至多为

$$
 \ll W B_*^2\mathcal L^{36}(H_0^{-1}+Z^{-1})=o(1).
$$

把 $g$ 的区间平均换为 $g(x)$ 时，按 $x$ 求和，每个相邻差最多出现 $H_0+1$ 次，故均值的绝对误差 $\ll W(H_0+1)B_*/X=o(1)$。因此 $\mathbb E_G|g-\gamma|=o(1)$。同理，用 $|T|\le U$ 和总变差估计，

$$
 \mathbb E_{x\in G}\mathbb E_{d\in S}
       |g(x-d)-g(x)|\,|T(x-d)|
 \ll W(2D+1)B_*U/X=o(1),
$$

末步用了 $10\lambda<\xi$。由 $(a,W)=1,\ W\mid d$，$(\varphi(W)/W)b(x-d)=g(x-d)T(x-d)$。于是 (5.21) 及柯西不等式允许把 $\mathbb E_d V(x-d)$ 在 $G$ 上的平均绝对误差 $o(1)$ 内换成 $g(x)\mathbb E_d T(x-d)$。

为处理最后这个乘积，以上关于 $g$ 的绝对均值估计还可加强到 $\mathbb E_G|g-\gamma|^2=o(1)$。确实，短窗内 $R$ 的平均与 $\gamma$ 一致相差 $o(1)$，替换成 $g$ 的费用本来就是均方界，移动的费用再乘一次 $O(B_*)$ 也仍趋零。故由 (5.20) 和柯西不等式，

$$
 \mathbb E_G\left|g(x)\mathbb E_d T(x-d)-\gamma\right|
 \le\mathbb E_G|g-\gamma|+
       (\mathbb E_G|g|^2)^{1/2}
       \left(\mathbb E_G|\mathbb E_d T(x-d)-1|^2\right)^{1/2}=o(1).
$$

这就从 (5.21) 推出了 (2.3)。

### 5.8 轮模上的频率分解

对可测集 $E\subset\mathbb T$ 写 $\|F\|_E^2=\int_E |F|^2$，省略下标表示全圆。取

$$
 \Pi_a F(\alpha)=\frac1W\sum_{j\bmod W}e(-aj/W)F(\alpha+j/W).
$$

这是在整数变量上只保留 $n\equiv a\bmod W$ 的投影。若 $E$ 在加 $1/W$ 下不变，则 $\|\Pi_a F\|_E\le\|F\|_E$，由平方的凸性及平移不变性即得。因 $W\mid d$ 对 $d\in S$ 成立，$A_S$ 可与 $\Pi_a$ 交换。故 (5.21) 左边正是

$$
 W\|\Pi_a(A_S(\widehat R-\widehat b))\|^2 .
$$

定义近弧及远弧

$$
 \mathfrak N_q=\{\alpha:M|1-e(Wq\alpha)|<4\},\qquad
 \mathfrak N=\bigcup_{1\le q\le U}\mathfrak N_q,\qquad
 \mathfrak F=\mathbb T\setminus\mathfrak N.
$$

这些集合均在加 $1/W$ 下不变。我们先证

$$
 W\|\widehat R-\widehat b\|_{\mathfrak N}^2=o(X),\qquad
 W\|\widehat b\|_{\mathfrak F}^2=o(X).
 \tag{5.22}
$$

在 $\mathfrak N_q$ 上有 $|D_H(Wq\alpha)|\ge H/2$，因为 $|1-e(iWq\alpha)|\le4i/M,\ 8H\le M$。又 $24WUH\le X$。所以 (5.17) 取 $d=Wq,\ J=H$，给出

$$
 \|\widehat{R_{\mathcal B}-P_{Wq}\rho_{\mathcal B}}\|_{\mathfrak N_q}^2
 \ll X\mathcal L^{37}(H^{-1}+Z^{-1}).
$$

在每个模 $Wq$ 的类中用 (5.19) 分部求和。权 $\rho_{\mathcal B}(n)$ 的变差由 (5.14) 控制，指数因子相邻两项之差至多为 $4/M$。各类总共有 $O(Wq+Y)$ 个端点和相邻步，端点只需逐类计一次，故

$$
 \left|\widehat{(\mathcal M-P_{Wq})\rho_{\mathcal B}}(\alpha)\right|
 \ll (WU+Y/M)W^2U^4=X^{140\lambda+o(1)}\qquad(\alpha\in\mathfrak N_q).
$$

现在合并所有盒和 $q$，第一式的左边至多为

$$
 \ll W B_*^2 U
 \big[X\mathcal L^{37}(H^{-1}+Z^{-1})+X^{280\lambda+o(1)}\big]=o(X).
$$

远弧用下述简单事实。若 $|1-e(m\alpha)|\,|F(\alpha)|\le A$，$m$ 为正整数，则

$$
 \int_{M'|1-e(m\alpha)|\ge4}|F(\alpha)|^2\,d\alpha\ll A^2 M'
 \quad(M'\ge1).
 \tag{5.23}
$$

由 $\alpha\mapsto m\alpha$ 保持测度，按到最近整数的距离积分其负二次幂即可。$c_r$ 的周期是 $Wr$，且 $|c_r|\le W$。在 $\widehat{c_r\rho_{\mathcal B}}$ 中平移 $Wr$ 后相减，由 (5.14) 得到 (5.23) 所需的 $A\ll Wr\cdot W$。因此逐项应用 (5.23) 再用三角不等式，甚至用较松的界也得到

$$
 W\|\widehat b\|_{\mathfrak F}^2\ll W B_*^2 W^4 U^8 M
       =X^{1-20\lambda+o(1)}=o(X).
$$

至此剩下的是 $\mathfrak F$ 上的 $A_S\widehat R$。令

$$
 \beta=W^{-8},\qquad \nu=W^{-25},\qquad
 \mathfrak R=\{\alpha:|A_S(\alpha)|^2\ge\beta\}.
 \tag{5.24}
$$

在 $\mathfrak F\setminus\mathfrak R$ 上，使用投影收缩及 Parseval，费用至多 $W\beta\|\widehat R\|^2\ll W^{-7}X\mathcal L^2=o(X)$。只需处理 $\mathfrak F\cap\mathfrak R$。下一步再从中去掉一组行和偏大的频率。

### 5.9 高行在远弧上的质量

下面的行和同时涉及平移集的差、一个中等素因子和一段整指数和。取

$$
 z=W^{1000},\qquad J=W^{100},\qquad R_0=W^{50}.
$$

这里 $z$ 与轮模中用的 $z_X$ 是两个截点。对二进制长度 $B,N_1$，取 $BN_1\le2X$，置

$$
 \mathscr P=\{p:N_1\le p<2N_1,\ z<p\le Z\},\qquad
 \omega(t)=|S|^{-2}\#\{(a',b')\in S^2:a'-b'=t\}.
$$

只需考虑 $\mathscr P$ 非空时的情形，故 $2N_1>z$。记

$$
 L_{N_1}(t,\alpha)=\sum_{N_1\le n<2N_1}e(tn\alpha),\qquad
 \mathfrak H_{B,N_1}=
 \left\{\alpha:
 \sum_{\substack{p\in\mathscr P\\0<|t|<2B}}
       \omega(pt)|L_{N_1}(t,\alpha)|\ge\frac34\nu N_1\right\}.
 \tag{5.25}
$$

设 $\mathfrak H$ 是这些集合的并。若 $\omega(pt)\ne0$，则 $W\mid pt$，且 $p>W$，从而 $W\mid t$。这保证每个高行集合在加 $1/W$ 下不变。我们要证

$$
 W\|\widehat R\|^2_{\mathfrak F\cap\mathfrak H}=o(X).
 \tag{5.26}
$$

关键在于对每个使某个 $p\in\mathscr P$ 满足 $\omega(pt)>0$ 的 $t\ne0$ 和每个盒都有

$$
 \int_{\mathfrak F}|\widehat R_{\mathcal B}(\alpha)|^2 |D_J(t\alpha)|^2\,d\alpha
 \ll X\mathcal L^{37}J .
 \tag{5.27}
$$

事实上，此时 $d=|t|$ 满足 $dz<|pt|\le2D\le2X$，所以 $24dJ\le X$ 且 $J\le Z$。由 (5.17) 即已控制 $R_{\mathcal B}-P_d\rho_{\mathcal B}$。对余下的连续项作反演，

$$
 P_d\rho_{\mathcal B}=\frac d{\varphi(d)}
     \sum_{m\mid d}\mu(m)\mathbf1_{m\mid n}\rho_{\mathcal B}(n).
$$

若 $m\le U$，则在 $\mathfrak F$ 上有 $MW|1-e(m\alpha)|\ge4$，由 $|1-e(Wm\alpha)|\le W|1-e(m\alpha)|$ 得到。按 $m$ 的倍数分部求和，(5.14) 给出 (5.23) 所需的 $A\ll1$，故该项在远弧上的平方积分是 $O(MW)$。若 $m>U$，Parseval 直接给出 $O(Y/U)$。从而连续项乘 $D_J$ 后的平方积分至多为

$$
 \ll J^2\tau(d)^2(d/\varphi(d))^2(MW+Y/U)\ll XJ.
$$

此处用到 $J=X^{o(1)}$ 及 $\max_{d\le2X}\tau(d)=X^{o(1)}$。后者由固定任意 $\epsilon'>0$，对大素数用 $a+1\le2^a\le p^{a\epsilon'}$，对其余有限个素数分别取 $\sup_{a\ge0}(a+1)p^{-a\epsilon'}<\infty$ 得到。由于 $MW+Y/U\ll X^{1-10\lambda+o(1)}$，这些损耗均可吸收。这就证明了 (5.27)。

由 $R_0^2\le J,\ JR_0\le N_1$，把 $[N_1,2N_1)$ 切成长度 $J$ 的段及一段余项，有

$$
 \frac{R_0}{N_1}|L_{N_1}(t,\alpha)|
 \le \frac{R_0}{J}|D_J(t\alpha)|+\frac{R_0J}{N_1}
 \le 2+\frac{|D_J(t\alpha)|^2}{J}.
$$

另外 $\sum_{p,t\ne0}\omega(pt)\ll\mathcal L$，因为 $\sum_m\omega(m)=1$，每个非零差 $m$ 的表示 $m=pt$ 至多有 $\log(2X)/\log 2$ 个。将 (5.25) 的不等式乘以 $|\widehat R_{\mathcal B}|^2$ 在 $\mathfrak F\cap\mathfrak H_{B,N_1}$ 上积分，用 (5.27) 与 Parseval 得到

$$
 \|\widehat R_{\mathcal B}\|^2_{\mathfrak F\cap\mathfrak H_{B,N_1}}
 \ll \frac{X\mathcal L^{38}}{R_0\nu}.
$$

二进制块只有 $O(\mathcal L^2)$ 个。合并所有盒后，(5.26) 左边为 $O(X B_*^2\mathcal L^{40}W^{-24})=o(X)$。这里估计的是原素数乘积盒在高行上的质量，后面用于剥离中等素因子的矩形和只需在低行上估计。

### 5.10 低行上的矩形和

令

$$
 E=\mathfrak F\cap\mathfrak R\setminus\mathfrak H .
$$

这是一个在加 $1/W$ 下不变的集合。对上节任一块，设 $|a_u|\le C_1\mathcal L,\ |b_p|\le1$。则

$$
 \int_E\left|\sum_{B\le u<2B}a_u\sum_{p\in\mathscr P}b_p e(up\alpha)\right|^2d\alpha
 \le 2\left(\sum_u|a_u|^2\right)\beta^{-1}\nu N_1
 \ll_{C_1} X\mathcal L^2\nu/\beta .
 \tag{5.28}
$$

证明这一点要同时使用 $E$ 上的两个限制。置 $w_t=(1-|t|/(2B))_+$ 和

$$
 K(y)=\sum_{|t|<2B}w_t e(ty)
     =\frac1{2B}\left|\sum_{0\le v<2B}e(vy)\right|^2\ge0 .
$$

考虑 $f_t(\alpha)=\sqrt{w_t}\sum_{p\in\mathscr P}b_p e((t+B)p\alpha)$。所求矩形和可写为这些 $f_t$ 的线性组合，系数在 $0\le t<B$ 上为 $a_{B+t}/\sqrt{w_t}$，其余为零，系数平方和至多为 $2\sum|a_u|^2$。展开 Gram 核并利用 $K$ 的非负性，有

$$
 \left|\sum_t f_t(\alpha)\overline{f_t(y)}\right|
 \le \sum_{p\in\mathscr P}\sum_{N_1\le n<2N_1}K(n\alpha-py).
$$

这里先展开两个素数的和，再把和 $\alpha$ 相乘的那个素数放宽到整个整数段。由于 $y\in E$ 时 $1\le\beta^{-1}|A_S(y)|^2$，核的绝对值对 $y\in E$ 的积分至多为

$$
 \begin{aligned}
 &\beta^{-1}\int_{\mathbb T}|A_S(y)|^2
       \sum_{p\in\mathscr P}\sum_{N_1\le n<2N_1}K(n\alpha-py)\,dy\\
 &\qquad\le\beta^{-1}\left(\frac{N_1|\mathscr P|}{|S|}
       +\sum_{\substack{p\in\mathscr P\\0<|t|<2B}}
         \omega(pt)|L_{N_1}(t,\alpha)|\right).
 \end{aligned}
$$

上述展开使用了 $|A_S|^2$ 的第 $m$ 个傅里叶系数为 $\omega(m)$，特别是 $\omega(0)=1/|S|$。由 $s<\kappa$，最终 $4|\mathscr P|\le4X^s\le\nu|S|$。又 $\alpha\in E$ 排除了 (5.25) 的高行，故整个行积分至多 $\beta^{-1}\nu N_1$。核的绝对值对称，列积分有同一上界。具体地，对任意 $g_1\in L^2(E)$，把 $\sum_t|\int_E\overline{g_1}f_t|^2$ 展开成二重积分，以 $(|g_1(\alpha)|^2+|g_1(y)|^2)/2$ 控制两个函数值的乘积，便得上界 $\beta^{-1}\nu N_1\|g_1\|_E^2$。再对系数用柯西和对偶性，即得 (5.28)。

还需允许 $p$ 的求和区间随 $u$ 变化。若 $T(u)$ 为非负整数且 $T(u)<2^k$，则对非负整数 $p$ 有

$$
 \mathbf1_{p<T(u)}=
 \sum_{j=0}^{k-1}
 \mathbf1_{\{\lfloor p/2^j\rfloor\text{ 为偶数},
        \ \lfloor T(u)/2^j\rfloor=\lfloor p/2^j\rfloor+1\}} .
$$

当 $p<T(u)$ 时唯一的一项来自两者二进制写法中最高的不同位。固定 $j$，给每个偶数 $b$ 独立符号 $\epsilon_b=\pm1$，等概率选取。把 $p$ 的系数乘以 $\epsilon_{\lfloor p/2^j\rfloor}$，奇数下标取零。把 $u$ 的系数乘以 $\epsilon_{\lfloor T(u)/2^j\rfloor-1}$，无效下标取零。对符号求期望就实现该项。由平方凸性，(5.28) 的界对每一项仍成立。因此，若每行 $p$ 限制于端点可随 $u$ 变化的区间，端点为 $O(X)$，将每一行的区间改写成两个非负整数截点的前缀之差，再取 $k=O(\mathcal L)$，平方积分至多增加一个 $O(\mathcal L^2)$ 因子。空区间的行可先将 $a_u$ 置零。

### 5.11 从乘积盒改写成整除条件

只剩下估计 $W\|\Pi_a(A_S\widehat R)\|_E^2$。下面把 $\mathcal L f_X$ 展开为若干带整除条件的和。所有替换都在同一个 $E$ 上进行。记

$$
 I=\left[\left\lfloor\frac{X-1}{5}\right\rfloor+1,
             \left\lfloor\frac{15X}{8}\right\rfloor\right]\cap\mathbb Z .
$$

对一列 $c$，让 $\mathscr D_c$ 遍历这样的素数列 $(p_1,\ldots,p_{n_c})$，即 $Z<p_i\le X^2$，其编号严格递增且左端点向量在 $R_c$ 中。记 $m(\mathbf p)=\prod_i p_i$，并置

$$
 F_*(n)=1+\sum_{c\in\mathcal C}\alpha_c
      \sum_{\mathbf p\in\mathscr D_c}\mathbf1_{m(\mathbf p)\mid n},
 \qquad
 R_y(n)=\mathcal L\mathbf1_I(n)F_*(n)
             \mathbf1_{\{\forall p\mid n,\ p>y\}}
 \quad (1\le n\le2X).
 \tag{5.29}
$$

区间外延拓为零。$|F_*(n)|\ll1$ 在 $[1,2X]$ 一致成立，因为其中大于 $Z$ 的素因子计重至多有九个。每个标记乘积满足 $m(\mathbf p)\le 2 X^{23/36}$，由短列条件或 (2.7) 及箱宽即得。因此对 $n\in I$，被标记的因子永远不能用尽 $n$ 的全部素因子。这正好实现了 $M_c$ 中 $n_c<k$ 的约束。

**同箱误差**　若 $n\in I$ 有不超过 $Z$ 的素因子，$R(n)$ 和 $R_Z(n)$ 都为零。若所有素因子都大于 $Z$，且计重列出的素因子编号互异，每个被选中的标记子列都唯一对应于 (5.29) 的一个整除项，故 $R(n)=R_Z(n)$。余下的情形必有整数 $p,q'$ 满足

$$
 Z<p\le q'\le(1+\vartheta)p,\qquad pq'\mid n .
$$

此处计数可以放宽到所有整数，包括 $p=q'$。只在 $n\equiv a\bmod W$ 的类中计数。写 $n=pq'm$，固定 $p,m$ 后，若 $(pm,W)>1$ 则无解，否则 $q'$ 处在一个指定的剩余类中，可能数至多为 $1+\vartheta p/W\ll\vartheta p/W$，因为 $\vartheta Z\ge2W$。将 $m\le2X/p^2$ 和 $p\le\sqrt{2X}$ 求和，得到至多 $O(X\vartheta\mathcal L/W)$ 个坏点。另据 (5.13)，$I$ 外的两条边带在此类中至多有 $O(1+X\vartheta/W)$ 个点。$R$ 与 $R_Z$ 在这些位置都为 $O(\mathcal L)$。因 $A_S$ 可与 $\Pi_a$ 交换，对任意有限支撑序列 $f$ 有

$$
 W\|\Pi_a(A_S\widehat f)\|_E^2
 \le W\|\Pi_a\widehat f\|^2
 =W\sum_{n\equiv a\bmod W}|f(n)|^2 .
 \tag{5.30}
$$

应用于 $f=R-R_Z$，代价为 $O((X\vartheta\mathcal L+W)\mathcal L^2)=o(X)$。先限制到指定剩余类，是这里能用 $\mathcal L^{-11}$ 的箱宽而无需进一步细分的原因。

**剥离中等素因子**　$R_z-R_Z$ 恰对应最小素因子 $p$ 满足 $z<p\le Z$ 的整数。写 $n=up$，则 $p\le P^-(u)$，其中 $P^-(u)$ 表示最小素因子。在此范围里 $u>1$。由于所有标记素数都大于 $Z$，有 $F_*(up)=F_*(u)$，故

$$
 \widehat{R_z-R_Z}(\alpha)
 =\sum_{\substack{z<p\le Z\\up\in I,\ p\le P^-(u)}}
             \mathcal L F_*(u)e(up\alpha).
$$

每个 $n$ 只计一次，包括最小素因子重现的情形。按 $B\le u<2B,\ N_1\le p<2N_1$ 切成二进制块，非空块满足 $BN_1\le2X$。每行的附加条件是

$$
 \left\lfloor\frac{X-1}{5u}\right\rfloor+1\le p
 \le\min\left(\left\lfloor\frac{15X}{8u}\right\rfloor,P^-(u)\right).
$$

适用 (5.28) 及其区间推广。合并 $O(\mathcal L^2)$ 块，平方积分至多为 $O(X\mathcal L^8\nu/\beta)$。由于 $E$ 在加 $1/W$ 下不变，投影在 $E$ 上收缩，再用 $|A_S|\le1$ 得

$$
 W\|\Pi_a(A_S\widehat{R_z-R_Z})\|_E^2\ll
        X\mathcal L^8W^{-16}=o(X).
 \tag{5.31}
$$

### 5.12 截断小素数的容斥和

现在只须处理 $R_z$。写 $\mathcal P_z=\prod_{p\le z}p$，用

$$
 L_Q(n)=\sum_{\substack{q\mid \mathcal P_z\\q\le Q}}\mu(q)\mathbf1_{q\mid n},
 \qquad R^\circ(n)=\mathcal L\mathbf1_I(n)F_*(n)L_Q(n)
$$

近似小素数筛。对每个 $n$ 有

$$
 \left|L_Q(n)-\mathbf1_{(n,\mathcal P_z)=1}\right|
 \le\sum_{\substack{q\mid \mathcal P_z,\ q\mid n\\Q<q\le Qz}}1.
 \tag{5.32}
$$

若没有小素因子，两边都为零。否则固定一个小素因子 $p\mid n$，把不含它的平方自由因子 $q$ 与 $pq$ 配对。截断使它们不能相消时必有 $q\le Q<pq\le Qz$，由 $pq$ 唯一恢复 $q$，即得 (5.32)。

取 $\theta=40\log\mathcal L/(\lambda\mathcal L)$。由 $\log W\ll\mathcal L/(\log\mathcal L)^2$，最终 $z^\theta\le2$，且 $Q^\theta\gg\mathcal L^{40}$。这里的轮模上界来自 (2.9) 的平凡特征估计。又 $(Qz)^2W\le X$。展开 (5.32) 右边的平方，若两个因子为 $q,q'$，则 $[q,q']$ 的倍数落在指定单位类中至多有 $4X/(W[q,q'])$ 个。确实，若与 $W$ 有公因子则没有解，否则直接按间距 $W[q,q']$ 计数。利用 $q>Q$ 时 $Q^\theta\le q^\theta\le2^{\#\{p:p\mid q\}}$，有

$$
 \begin{aligned}
 W\sum_{\substack{1\le n\le2X\\ n\equiv a\bmod W}}
     |L_Q(n)-\mathbf1_{(n,\mathcal P_z)=1}|^2
 &\le \frac{4X}{Q^\theta}
 \sum_{q,q'\mid \mathcal P_z}\frac{2^{\#\{p:p\mid q\}}}{[q,q']}\\
 &=\frac{4X}{Q^\theta}\prod_{p\le z}(1+5/p)
 \ll X\mathcal L^{-35}.
 \end{aligned}
$$

每个局部因子中只在第一边、只在第二边、同时在两边的贡献分别为 $2/p,1/p,2/p$。末步用了素数倒数和及 $\log z\ll\mathcal L$。于是 (5.30) 给出 $W\|\Pi_a(A_S\widehat{R_z-R^\circ})\|_E^2=o(X)$。

至此仅需控制 $R^\circ$。展开 $L_Q,F_*$，因 $q$ 的素因子至多为 $z$，标记乘积的素因子全部大于 $Z$，两个整除条件合并为 $qm(\mathbf p)\mid n$。再按标记的编号向量分组。对固定的 $q$、列及编号，所得的基本和为

$$
 \sum_{\mathbf p}\ \sum_{\substack{n\in I\\qm(\mathbf p)\mid n}}e(n\alpha).
 \tag{5.33}
$$

每个标记素数在它指定的箱内独立变化。只取 $Z<p\le X^2$，如有必要可在末箱截短。空标记给出单独一项 $\sum_{n\in I,\ q\mid n}e(n\alpha)$。每列的编号组至多有 $O(\mathcal L^{60})$ 个，列族固定。最后取三角不等式合并，平方积分至多损失 $Q^2\mathcal L^{O(1)}$，已包括 (5.29) 的 $\mathcal L$ 及各列的价格。下面给出足以支付这一损耗的两个估计。

### 5.13 短列的条带计数

固定 (5.33) 中的一组编号。若它来自短列，置

$$
 D_*=\left\lceil 2Q X^{(10/9-\delta)/2}\right\rceil .
$$

由箱宽及 $2w+\delta\le10/9$，模数 $d=qm(\mathbf p)$ 至多为 $D_*$。编号严格递增，素因子分解唯一，故固定 $q$ 时每个模数至多出现一次。空标记也在这个上界内。于是只要估计

$$
 T_*(\alpha)=\sum_{1\le d\le D_*}b_d T_d(\alpha),\qquad
 |b_d|\le1,\qquad T_d(\alpha)=\sum_{n\in I,\ d\mid n}e(n\alpha).
$$

这里不需要素数分布定理。置 $M_*=MW$。对 $\alpha\in\mathfrak F$，每个 $1\le a'\le U$ 都满足 $M_*|1-e(a'\alpha)|\ge4$。引入非负函数

$$
 \mathcal P(\alpha)=
 \sum_{\substack{1\le a'\le D_*\\ L=2^j,\ j\ge0,\ a'L\le Y\\
                          a'\le U\ \Rightarrow\ L\le M_*}}
           |D_L(a'\alpha)|^2 .
 \tag{5.34}
$$

下面证逐点界

$$
 |T_*(\alpha)|^2\ll \mathcal L^2
       \left(D_*^2+1+\mathcal P(\alpha)\right)
       \qquad(\alpha\in\mathfrak F).
 \tag{5.35}
$$

选 $\alpha$ 的实数代表。由等比数列求和，$d|T_d|\le Y$ 且 $|T_d|\,|1-e(d\alpha)|\le 4$。又 $4\|x\|_{\mathbb R/\mathbb Z}\le |1-e(x)|$。故对任意整数 $N_2\ge1$，$|T_d|\ge N_2$ 的模数都落入条带

$$
 \mathcal D=\{1\le d\le D_*:dN_2\le Y,\quad
                 \exists k_d\in\mathbb Z,\quad |d\alpha-k_d|\le1/N_2\}.
$$

若非空，取最小元素 $a'$，为每个 $d$ 选一个 $k_d$，记 $e_d=d\alpha-k_d$。按整数行列式

$$
 t_d=d k_{a'}-a' k_d=a'e_d-de_{a'}
$$

分组，最大一组的元素数记为 $B_0$。同组中 $i<j$ 满足 $a'(e_j-e_i)=(j-i)e_{a'}$。若 $j-i<a'$，则 $j-i$ 以 $k_j-k_i$ 为近似整数，也属于条带，矛盾。所以同组间距至少 $a'$。由最大一组的两个端点及首项至少为 $a'$，有

$$
 a' B_0\le D_*,\qquad a'B_0N_2\le Y,\qquad
 B_0N_2 |e_{a'}|\le3 .
$$

第三式是把 $(B_0-1)a'\le j-i$ 代入同组等式，再加上 $N_2|e_{a'}|\le1$。行列式满足 $|t_d|\le a'/N_2+D_*|e_{a'}|$，每一个值出现至多 $B_0$ 次。因此

$$
 N_2|\mathcal D|\le N_2 B_0+2a'B_0+2D_*B_0N_2|e_{a'}|
                  \le N_2 B_0+8D_* .
 \tag{5.36}
$$

令 $h_*=N_2B_0$，则 $h_*|1-e(a'\alpha)|\le24$。若 $a'\le U$，远弧条件还给出 $h_*\le6M_*$。若 $h_*\ge64$，取二进制数 $h_*/128<L\le h_*/64$。此时 $a'L\le Y$ 且 $a'\le U$ 时 $L\le M_*$，所以这一项在 (5.34) 中。对 $0\le i<L$ 有 $|1-e(ia'\alpha)|\le24L/h_*\le3/8$，从而 $|D_L(a'\alpha)|\ge L/2$。连同 $h_*<64$ 的情形，得到

$$
 N_2|\mathcal D|\le 8D_*+64+256\sqrt{\mathcal P(\alpha)}.
$$

最后对 $N_2=1,2,4,\ldots\le Y$ 求和，每个 $|T_d|$ 由 $1+\sum_{N_2\le |T_d|}2N_2$ 控制，便得 (5.35)。

估计 (5.34) 时再引入 $A_S$。定义
$H_S(a')=\#\{(d,e')\in S^2:a'\mid d-e'\}$。展开并按次数正交，对每个 $d,e'$ 以及 $0\le i<L$，方程 $d+a'i=e'+a'j$ 至多有一个 $0\le j<L$，故

$$
 \int_{\mathbb T}|A_S|^2|D_L(a'\alpha)|^2
 \le L H_S(a')/|S|^2.
$$

固定 $L$，可选 $a'$ 的个数至多 $Y/L$。对角 $d=e'$ 的总费用因此为 $Y/|S|$。非对角时 $0<|d-e'|\le2X$，可选 $a'$ 至多为 $\tau(|d-e'|)\le X^\lambda$，而只要该层非空，就有 $L\le M_*+Y/U$。将所有层合在一起，

$$
 \int_{\mathbb T}|A_S|^2\mathcal P
 \ll \mathcal L\left(\frac Y{|S|}+(M_*+Y/U)X^\lambda\right).
$$

与 (5.11)、(5.35) 合用，得到

$$
 \|A_S T_*\|_{\mathfrak F}^2
 \ll \mathcal L^3\left(
       \frac{D_*^2+Y}{|S|}+(MW+Y/U)X^\lambda\right)
 \ll X^{1-8\lambda}.
 \tag{5.37}
$$

末步的第一项中，$D_*^2/|S|$ 的指数至多 $2\lambda+10/9-\delta-\kappa<1+2\lambda-\delta/2$。另两项 $MWX^\lambda$、$YX^\lambda/U$ 的指数分别为 $1-99\lambda+o(1)$ 和 $1-9\lambda+o(1)$，故有足够余量。这说明短列的分界 $2w+\delta\le10/9$ 来自何处。

### 5.14 长列及合并

若 (5.33) 的编号来自长列，设 $t$ 为 (2.7) 给出的固定位置集。令 $y_m=x_{i_m}$ 为第 $m$ 个标记位置的左端点，取 $w=\sum_m y_m$、$v=\sum_{m\in t}y_m$、$u=w-v$。把 $t$ 以外的素因子相乘得到 $r$，把 $t$ 内的素因子相乘得到 $\ell$，所得集合分别记为 $R',L'$。由于各素数所处的箱互不相交，选定 $r$ 或 $\ell$ 后其对应的各位置都唯一确定，两组的任何选择都能拼回原标记列。因此 (5.33) 等于

$$
 \sum_{n\in I}e(n\alpha)
     \sum_{r\in R',\ \ell\in L'}\mathbf1_{qr\ell\mid n}.
$$

(2.7) 蕴涵 (5.1)。箱宽说明 $R'\subset[X^u,2X^u]$，$L'\subset[X^v,2X^v]$。所有素因子都大于 $Z>X^{\kappa_0}$，$L'$ 无平方因子，且由 $y_m\ge h+\delta$ 对 $m\in t$ 成立及箱的左端开，第二组的每个素因子都严格大于 $X^{h+\delta}$。又 $q\le Q\le X^\sigma$，$I$ 满足 (5.2) 的窗口假设。故可以取 $b_r=c_\ell=1$ 应用（LT）。这里将列上的判别条件施于固定的左端点，避免了对整个素数乘积微调指数时跨过线性边界的问题。

写 $C_0=\sum_{r,\ell}1/(r\ell)$。两个区间均在一个二倍区间内，故 $|C_0|\le4$。由平移后的支集包含于 $[-6X,6X]$ 及 Parseval，减去 $C_0\sum_{n\in I,\ q\mid n}e(n\alpha)$ 后乘 $A_S$，其全圆平方积分由 (5.2) 控制在 $X^{1-\sigma}$ 以内。对减去的项，因 $q\le U$，在 $\mathfrak F$ 上有 $MW|1-e(q\alpha)|\ge4$。等比数列求和及 (5.23) 便给出 $O(MW)$ 的平方积分。因而长列的 (5.33) 乘 $A_S$ 后在 $\mathfrak F$ 上的平方积分至多为

$$
 \ll X^{1-\sigma}+Q^2MW\ll X^{1-8\lambda}.
 \tag{5.38}
$$

这里保留了宽松的 $Q^2$，它也能由对任意有界的 $q$ 周期函数平移 $q$ 后相减直接得到。

最后由 (5.37)、(5.38)，利用 $E\subset\mathfrak F$ 上的投影收缩和 (5.33) 后的项数估计，

$$
 W\|\Pi_a(A_S\widehat{R^\circ})\|_E^2
 \ll W Q^2\mathcal L^{O(1)}X^{1-8\lambda}
 =X^{1-6\lambda+o(1)}=o(X).
$$

由 (5.32)、(5.31) 和同箱误差依次换回 $R_z,R_Z,R$。再加上 (5.26) 的高行、(5.24) 后的低乘子部分和 (5.22) 的近弧与连续项，就得到 (5.21)。第 5.7 节遂给出 (2.3)。连同 (5.6)、(5.7)、(5.9)，固定的 $\kappa,s,C,\eta,\gamma,\xi$ 都满足定义 2.1。对任意给定精度，只需让 $X$ 大到上述一致误差同时足够小。整个论证对 $D$ 只使用了 $D\le X^{1-\xi}$，所以也适用于另有 $DW^{10000}\le X$ 限制的情形。

形式化证明中，（LT）对应 `LongInput` 中的 `Long.Translation`，合并结论为 `Ord.ordinary_of_twist`。单窗口积分见 `BatchOrdQuantile`、`BatchOrdMean`，乘积盒与等差窗见 `BatchOrdMellin`、`BatchOrdClass`、`BatchOrdShift`。局部密度及行和估计见 `OrdSeed`、`BatchOrdRestore`、`BatchOrdGram`，整数筛权的改写与总误差见 `BatchOrdProfile`、`BatchOrdCollision`、`BatchOrdLong`、`BatchOrdEnergy` 和 `OrdClose`。

<a id="sec-6"></a>

## 6. 从平移方差到 Kloosterman 和

本节证明第 5 节的长列平移估计（LT）。先把其中需要的模数平均单独列出，随后在第 7 节及以后证明这个平均。以下各节 $P,V$ 是长度参数，与第 2 节的两个函数由上下文区分。

### 6.1 要估计的有限和

写 $e_c(t)=e(t/c)$。对于整数 $a,b$ 和正整数 $c$，定义

$$
 S(a,b;c)=\sum_{x\in(\mathbb Z/c\mathbb Z)^\times}
                      e_c(ax+b\bar x).
$$

这里 $\bar x$ 表示模逆元。取 (5.1) 中的 $u,v$，记

$$
 P=X^u,\quad V=X^v,\quad R_*=PV,\quad
 w=u+v,\quad j=2w-1,\quad h=v-j.
$$

**引理 6.1（模数平均）**　给定 $\delta>0$，存在 $0<\kappa_0<1/9$。取 $\kappa_0<\kappa<1/9$ 和 $0<\xi<1/9-\kappa$ 后，存在 $\epsilon,\sigma_0>0$ 和整数 $K$，使以下估计对充分大的 $X$ 一致成立。

取 $X^j\le J\le X^{j+\epsilon}$。集合 $L\subset[V,2V]$ 由无平方因子的整数构成，每个素因子都大于 $\max(X^{\kappa_0},X^{h+\delta})$。对正整数 $f$ 和非零整数 $m$ 取有限支集，要求

$$
 \begin{gathered}
 f\le X^{1-\xi/2},\quad 0<|m|\le VX^\epsilon,\quad
 |\omega_f|\le X^{-\kappa},\quad \sum_f|\omega_f|\le1,\\
 |a_m|\le1,\qquad |c_{\ell\ell'}|\le1 .
 \end{gathered}
$$

所有系数都允许取复数，$c_{\ell\ell'}$ 按有序对给定。对每对互素的 $\ell,\ell'\in L$，分别选三个复值 $C^K$ 函数 $w_1,w_2,\psi$，支集依次在 $[-2,2],[-2,2],[1/4,64]$ 中，$0\le b\le K$ 阶导数的模均不超过 $X^{\epsilon(b+1)}$。下式中省略它们对 $\ell,\ell'$ 的依赖。置 $D_{i,i'}=i\ell'-i'\ell$，$c=r\ell\ell'$。则

$$
\begin{aligned}
 \mathcal G={}&
 \sum_{\substack{\ell,\ell'\in L\\(\ell,\ell')=1}}c_{\ell\ell'}
 \sum_{(f,\ell\ell')=1}\omega_f\sum_m a_m\\[-2pt]
 &\ \cdot\sum_{\substack{|i|,|i'|\le2J\\D_{i,i'}\ne0}}
  w_1(i/J) w_2(i'/J)
  \sum_{1\le r\le64P}
        \frac{S(m,fD_{i,i'};c)}{c}\,
                \psi\!\left(\frac{c}{PV^2}\right),\\
 &\hspace{38mm} |\mathcal G|\le PV^2X^{-\sigma_0}.
\end{aligned}
 \tag{6.1}
$$

特别要保留 $i=0$ 或 $i'=0$ 的单轴项。另一个重要限制是 $a_m$ 和 $\omega_f$ 在各对 $\ell,\ell'$ 之间共用。若让这些系数随模数随意变化，后面的均方估计就失去了依据。

### 6.2 展开平方，按平移差归并

以下先假设引理 6.1。选 $\theta>0$ 足够小，使

$$
 10000\theta\le\min(1/100,\delta,\kappa_0,\epsilon,\sigma_0,\xi),
 \qquad (1+100K)\theta\le\epsilon .
$$

记 $Y=X^\theta$，取 $J=(R_*^2/X)Y^{20}$。由 (5.1) 逐项比较指数得到

$$
 \begin{gathered}
 P,V\ge Y^{10000},\qquad X\le R_*^2,\qquad
 R_*^2 Y^{10000}\le XV,\\
 R_* VY^{10000}\le X,\qquad
 R_*^3Y^{10000}\le X^2 .
 \tag{6.2}
 \end{gathered}
$$

例如 $2w-v=1-h\le1-\delta$ 给出第一行最后一式。第二行可用 $w+v\le 34/36-2\delta$ 和 $3w\le23/12-3\delta$。以后反复用到

$$
 JY^{2000}\le\min(P,V,\sqrt{R_*}),\qquad
 R_*P Y^{1000}\le X .
 \tag{6.3}
$$

取整数 $k>300/\theta$。当 $X$ 足够大时，固定阶光滑截断所需的常数以及 $k$ 本身均小于 $Y$。对所有 $1\le n\le X^{10}$ 亦有 $\tau(n)\le Y$。

取 (LT) 中 $q\le Y$。将两堆相乘，记

$$
 \mathcal D=\{r\ell:r\in R,\ \ell\in L\},\qquad
 A_d=\sum_{r\ell=d} b_r c_\ell,\qquad
 A(n)=\sum_{d\in\mathcal D} A_d
                      \big(\mathbf1_{d\mid n}-1/d\big).
$$

则 $R_*\le d\le4R_*$，$|A_d|\le625^2\tau(d)\le Y^2$。设 $I_0=\{n:qn\in I\}$。误差函数只在 $q$ 的倍数上非零，且 $E_I(qn)=\mathbf1_{I_0}(n)A(n)$。所以平方和中两项的平移之差必须是 $q$ 的倍数。取

$$
 \omega_f=\frac{\#\{(d_1,d_2)\in S^2:d_2-d_1=qf\}}{|S|^2}
 \quad(f>0).
$$

每个 $d_1$ 至多有一个匹配的 $d_2$，故 $\omega_f\le |S|^{-1}\le X^{-\kappa}$，$\sum_f\omega_f\le1$。又 $f\le2X^{1-\xi}/q\le X^{1-\xi/2}$。由 $I$ 和 $S$ 的范围，扩大或缩回 (5.2) 中的外层求和区间均不截断支集。于是左端恰为

$$
 \frac1{|S|}\sum_{n\in I_0}A(n)^2
 +2\sum_{f>0}\omega_f
              \sum_{n\in I_0\cap(I_0+f)} A(n)A(n-f).
 \tag{6.4}
$$

区间内以及下文用到的短延伸上，$n,n-f$ 均为正数，且 $|A(n)|,|A(n-f)|\ll Y^3$。由此第一项为 $O(XY^6/|S|)$。用固定区间 $I_0$ 替换交集的代价为 $O(X^{1-\xi}Y^6)$。两者都是 $o(X/Y)$。

### 6.3 清除公因子与区间平滑

写 $B_0=Y^{20}$。由粗数条件，$\mathcal D$ 中各元素的素因子都大于 $B_0$。展开内层相关和，可以用

$$
 \sum_{n\in I_0}
 \sum_{\substack{d,e\in\mathcal D\\(df,e)=1}}
 A_dA_e
 \left(\mathbf1_{d\mid n}\mathbf1_{e\mid n-f}
                    -\frac1{de}\right)
 \tag{6.5}
$$

替代它。为核对这一点，先用每个剩余类在区间内的计数误差至多为一，去掉展开式中两个线性误差，代价 $\le32R_*Y^4$。若两个整除条件都成立而 $(df,e)>1$，则有 $p>B_0$ 同时整除 $n$ 和 $f$。由 $p\mid f$ 可选的素数至多 $Y$ 个。对于被删掉的常数项，固定 $d$，枚举 $df$ 的素因子并估计区间内的倍数个数即可。故总误差不超过

$$
 32R_*Y^4+2Y^7\left(|I_0|/B_0+1\right)
               +16|I_0|Y^5/B_0=o(X/Y).
$$

让区间指标同长度 $B_1=\lfloor X/Y^{15}\rfloor$ 的均匀整数窗作 $k$ 次卷积，得权 $\beta(n)$。可取每次把区间向右平移 $0,\ldots,B_1-1$ 后平均。这样 $0\le\beta\le1$，$\sum\beta=|I_0|$，支集张成的区间长度至多 $6X$。因 (6.5) 的内和绝对值 $\ll Y^6$，改动至多 $O(kB_1Y^6)=o(X/Y)$。这个操作还给出

$$
 \left|\sum_n\beta(n)e(nt)\right|
 \le |I_0|\min\!\left(1,\frac{1}{2B_1\|t\|_{\mathbb R/\mathbb Z}}\right)^k ,
 \tag{6.6}
$$

在 $t\in\mathbb Z$ 时取右边为 $|I_0|$。这是有限几何级数的直接结果。

### 6.4 先把一个因子留在平方里面

简记

$$
 \begin{aligned}
 D_\ell&=\sum_n\beta(n)\mathbf1_{d\mid n}\mathbf1_{r\ell\mid n-f},
 &D_\ell^0&=\frac{\sum_n\beta(n)}{dr\ell},
 &\Delta_\ell&=D_\ell-D_\ell^0,\\
 L_{d,r,f}&=\{\ell\in L:(d,r\ell)=1,\ (f,\ell)=1\},
 &T_{d,r,f}&=\sum_{\ell\in L_{d,r,f}}c_\ell\Delta_\ell .
 \end{aligned}
$$

代回 $e=r\ell$，(6.5) 平滑后的值为
$\sum_{d\in\mathcal D}A_d\sum_{r\in R}b_r\mathbf1_{(df,r)=1}T_{d,r,f}$。
令 $b_0$ 是介于 $0$ 和 $1$ 之间、在 $[1,4]$ 上等于一且支集在 $[1/2,5]$ 中的光滑函数。取

$$
 \Omega(d,r)=b_0(d/R_*)b_0(r/P)(d/R_*)^2(r/P)^2,
 \qquad
 \mathcal E_f=\sum_{d,r\ge1}\Omega(d,r)T_{d,r,f}^2.
$$

原盒上 $\Omega\ge1$。对 $f$ 用加权 Cauchy 不等式，再对 $d,r$ 用一次，可知整个加权和的平方至多为

$$
 |\mathcal D|\,|R|\,(625Y^2)^2\sum_f\omega_f\mathcal E_f .
 \tag{6.7}
$$

到这里为止，任意系数 $A_d,b_r$ 和外面的限制 $(df,r)=1$ 都消去了。平方内部的两个 $\ell$ 却仍共用同一组 $d,r,f$。

为展开 $\mathcal E_f$，令

$$
 \begin{aligned}
 U_f&=\sum_{d,r}\Omega(d,r)
      \sum_{\substack{\ell,\ell'\in L_{d,r,f}\\(\ell,\ell')=1}}
 c_\ell c_{\ell'}(D_\ell D_{\ell'}-D_\ell^0 D_{\ell'}^0),\\
 V_f&=\sum_{d,r}\Omega(d,r)T_{d,r,f}
                    \sum_{\ell'\in L} c_{\ell'}D_{\ell'}^0 .
 \end{aligned}
$$

于是

$$
 \mathcal E_f\le U_f-2V_f+\frac{X^2}{PR_*Y^{400}} .
 \tag{6.8}
$$

下面说明误差。设 $B=X^{h+\delta}$。若 $p\mid(\ell,\ell')$，且 $n,n'$ 分别给两个 $D$ 项作出贡献，则 $d\mid n-n'$，$rp\mid n-n'$，还知道 $(d,rp)=1$。由于

$$
 drp\ge \frac{R_*^2 B}{4V}
       =\frac{X^{1+\delta}}4>6X,
$$

必有 $n=n'$。固定这个 $n$，$d\mid n$ 且 $r,\ell,\ell'$ 全是 $n-f$ 的因子。这类相遇总共至多 $6XY^4$ 次，连同权也为 $O(XY^4)$。

另一方面 $D_\ell^0\le\mu_0=24X/R_*^2$。固定 $d,r,\ell$ 且 $(d,r)=1$，当把 $\ell'$ 的范围扩充到全体 $L$ 时，被新加入的 $\ell'$ 都与 $df\ell$ 有公素因子，故至多有 $4YV/B$ 个。其总期望不超过 $4YV\mu_0/B\le1$。用这个界乘以各行的绝对和，含 $D_\ell$ 的部分由 $d\mid n,\ r,\ell\mid n-f$ 得 $O(XY^3)$，含 $D_\ell^0$ 的部分为 $O(R_*PV\mu_0)=O(X)$。把
$\Delta_\ell\Delta_{\ell'}$ 写成
$D_\ell D_{\ell'}-D_\ell^0D_{\ell'}^0-\Delta_\ell D_{\ell'}^0-D_\ell^0\Delta_{\ell'}$
再用对称性，得到 (6.8)，其中用到了 (6.3)。

### 6.5 两次有限 Fourier 展开

先固定 $(d,r\ell)=1$。整数 $n$ 满足 $d\mid n$ 和 $r\ell\mid n-f$，等价于它落在模 $dr\ell$ 的一个指定剩余类中。利用特征正交性得

$$
 dr\ell D_\ell
  =\sum_{i\bmod dr\ell}
      \sum_n\beta(n)e\!\left(-\frac{ni}{dr\ell}\right)
                 e_{r\ell}(fi\bar d).
 \tag{6.9}
$$

取居中的剩余系。零频是 $\sum\beta$。用支集在 $[-2,2]$、在 $[-1,1]$ 为一的光滑函数 $\chi$ 乘入 $\chi(i/J)$，由 (6.6)、$B_1\ge X/Y^{16}$ 和 $dr\ell\ll R_*^2$，每次 (6.9) 的截断误差至多 $X^{-100}$。这里 $B_1J/R_*^2\ge Y^4$，足以抵消所有固定次数的求和损耗。

在 $U_f$ 中将第二个实数因子写成其复共轭。两条相位的逆元部分合成
$e_{r\ell\ell'}(fD_{i,i'}\bar d)$。互素性和 $2J<V$ 保证 $D_{i,i'}=0$ 当且仅当 $i=i'=0$，这项恰好被 $D_\ell^0D_{\ell'}^0$ 抵消。$\Omega$ 中的平方消去了分母中的 $d^2r^2$，留下

$$
 \frac{c_\ell c_{\ell'}}{R_*^2 P^2\ell\ell'}
 =\frac{625^2}{R_*^4}
   \left(\frac{c_\ell}{625}\frac{c_{\ell'}}{625}
                 \frac{V}{\ell}\frac{V}{\ell'}\right).
 \tag{6.10}
$$

括号内正是可供 (6.1) 使用的系数。对 $V_f$ 也有相同的缩放，只是第二个因子仅保留零频。

第二次展开用如下恒等式。对任意有限支集函数 $g$，

$$
 \sum_{(d,c)=1}g(d)e_c(b\bar d)
 =\sum_{m\bmod c}\frac{S(m,b;c)}{c}
                           \sum_d g(d)e_c(-dm).
 \tag{6.11}
$$

把 $S$ 展开，先求 $m$ 的和，它迫使单位 $x\equiv d\bmod c$，即证。应用于 $U_f$ 时，$c=r\ell\ell'$，$b=fD_{i,i'}$，$g(d)$ 除了 $b_0(d/R_*)$ 还有相位
$e((n'\ell i'-n\ell'i)/(dc))$。应用于 $V_f$ 时，$c=r\ell$，$b=fi$，相位为 $e(-ni/(dc))$。

两种情形下，将 $d$ 以 $R_*$ 为单位缩放后，相位中乘在倒数前的系数的绝对值都 $\ll XJ/R_*^2\ll Y^{30}$。对内层 $d$ 和作 $k$ 次有限差分。利用
$|1-e(-m/c)|\ge4|m|/c$（$|m|\le c/2$）和每次差分带来的 $O_k(Y^{30}/R_*)$，可分别只留

$$
 |m|\le VY^{60}\quad\text{及}\quad |m|\le Y^{60}.
$$

舍去部分每个完整模数和的误差至多 $X^{-100}$。具体地，求和的上界为常数乘 $cR_*(Y^{30}c/(R_*|m_{\min}|))^k$，其中 $m_{\min}$ 是被舍去的首个正频，且两处的 $c$ 分别为 $O(R_*V)$ 和 $O(R_*)$。

### 6.6 零频与单列

对任意 $b\ne0$ 及正整数 $l$，Ramanujan 和的界 $|S(0,b;c)|\le(c,b)$ 给出

$$
 \sum_{P/2\le r\le5P}\frac{|S(0,b;rl)|}{rl}
 \ll \tau(|b|)\frac{(l,b)}l .
$$

这是因为 $(rl,b)\le(r,b)(l,b)$，且将 $(r,b)$ 按公因子展开可得 $\sum_{r\le5P}(r,b)\le5P\tau(|b|)$。在双列中用 $l=\ell\ell'$。令 $g_\ell(i)=(\ell,|i|)$ 当 $i\ne0$，并约定 $g_\ell(0)=0$。由 $(f,\ell\ell')=(\ell,\ell')=1$ 以及 $D_{i,i'}\ne0$，有

$$
 \frac{(\ell\ell',fD_{i,i'})}{\ell\ell'}
 \le \frac{g_\ell(i)+g_{\ell'}(i')}{V}.
$$

这里当一个坐标为零时使用另一个坐标。再用 $\sum_{|i|\le2J}g_\ell(i)\le4J\tau(\ell)$，固定 $n,n',f,\ell,\ell'$ 后，双列 $m=0$ 项连同 $d$ 和至多为 $O(R_*Y^2 J^2/V)$。对两列求和后，由 (6.3)，这比 $R_*^2V/Y^{500}$ 小。

单列中 $i\ne0$，每个 $i$ 的零频贡献 $\ll R_*Y$。对 $m\ne0$ 使用所引模块中的 Weil 界

$$
 |S(m,b;c)|\le \tau(c)(m,b,c)^{1/2}c^{1/2}.
 \tag{6.12}
$$

固定 $r,i,\ell$，取 $M=Y^{60}$，则这些频率连同 $d$ 和的总贡献
$\ll R_*YM^2/\sqrt{R_*}$。对 $r,i$ 求和，连同上面的零频，固定 $\ell,f,n$ 时总计

$$
 \ll J R_*Y + PJ R_* Y^{121}/\sqrt{R_*}
 \le R_*^2/(VY^{500})
$$

对充分大的 $X$ 成立。最后用 (6.3) 中 $J/P$ 和 $J/\sqrt{R_*}$ 的界。由此 $V_f$ 中还需相加的 $\ell,\ell'$ 只带来 $O(V^2)$ 的损失。

### 6.7 双列非零频中的相位分离

这里还有一个实质问题。给定 $n,n',d$，(6.11) 引入的相位是

$$
 e\!\left(\frac{t}{dc}\right),\qquad
 t=n'\ell i'-n\ell'i-d^2m,\qquad c=r\ell\ell'.
$$

它同时含有 $m$ 和 $\ell,\ell',r$。若把它直接当作 $a_m$，就违反了 (6.1) 的独立性要求。为分开变量，取

$$
 U=\left\lceil R_*^2 VY^{70}\right\rceil,\qquad
 N=Y^{100},\qquad z=(dc)^{-1}.
$$

由 $|m|\le VY^{60}$、$|i|,|i'|\le2J$、$|n|,|n'|\le6X$ 可知 $|t|\le U$，且 $8U|z|\le N/8$。将整数序列 $\chi(b/U)e(bz)$ 看作周期 $8U$ 上的函数，取居中代表。记

$$
 B_a(z)=\frac1{8U}\sum_{b\bmod 8U}
               \chi(b/U)e\big(b(z-a/(8U))\big).
$$

Fourier 反演给出

$$
 e(tz)=\sum_{|a|\le N}B_a(z)e(at/(8U))+O(X^{-100}).
 \tag{6.13}
$$

事实上，当 $N<|a|\le4U$ 时，$z-a/(8U)$ 离整数至少为常数乘 $|a|/U$。对 $\chi(b/U)$ 作 $k$ 次差分，尾项总计 $\ll_k U(48/N)^k$。

固定 $a$ 后，三条线性相位分别进入 $w_1,w_2,a_m$，其中

$$
 \begin{aligned}
 w_1(y)&=\chi(y)e(-an\ell'Jy/(8U)),\\
 w_2(y)&=\chi(y)e(an'\ell Jy/(8U)),\\
 a_m&=e(-ad^2m/(8U)),\\
 \psi(x)&=b_0\!\left(\frac{V^2}{\ell\ell'}x\right)
                   B_a\!\left(\frac1{dPV^2 x}\right).
 \end{aligned}
$$

$\psi$ 在远离其支集处延拓为零。由 $1/4\le V^2/(\ell\ell')\le1$ 可知 $\psi$ 的支集包含在 $[1/4,64]$ 中。求 $b$ 阶导数时，前两式的线性系数为 $O(N)$，末式由 $U/(dPV^2)\ll Y^{70}$ 同样给出 $O_K(N^b)$ 的界。由 $\theta$ 的选择，均符合 (6.1)。特别地，$a_m$ 此时只用到已固定的 $a,d$。

引理 6.1 把每个模式的和压到 $R_*V/Y^{1000}$ 以下。求和 $|a|\le N$，加上截断误差，得到 $R_*V/Y^{800}$ 的界。随后求和 $d$，并加回第 6.6 节分析过的零频，就得到 $R_*^2V/Y^{500}$ 的界。以上均是固定 $n,n'$ 后的估计。权 $\beta(n)\beta(n')$ 的总质量至多 $36X^2$，再乘 (6.10) 的公因子并用 $R_*=PV$，遂有

$$
 \left|\sum_f\omega_f U_f\right|,
 \quad\left|\sum_f\omega_f V_f\right|
 \le\frac{X^2}{PR_*Y^{400}} .
 \tag{6.14}
$$

由 (6.7)、(6.8)、(6.14)，加权后的平滑相关和绝对值至多 $X/Y^{20}$。还原 (6.5) 和 (6.4)，总计至多 $X/Y=X^{1-\theta}$。同一 $\theta$ 也允许 $q\le Y$，故 (LT) 以 $\sigma=\theta$ 成立。$\square$

余下任务是证明引理 6.1。上面的推导解释了它的三个特殊结构为何同时出现，即共同的 $f$ 权、行列式 $i\ell'-i'\ell$ 和按 $r\ell\ell'$ 求和的模数。

<a id="sec-7"></a>

## 7. 换位、分块与九次根指数

本节把 (6.1) 化成一个在所有模数对上取绝对值后仍有效的估计，并先算清它为什么能给出严格节省。第 8 节以后的任务就是证明这个估计。

### 7.1 换位恒等式

把 $m$ 按正负号和 $M\le |m|<2M$ 分组，$M$ 取二的幂。负号组同时反转 $i,i'$，利用 $S(-a,-b;l)=S(a,b;l)$ 即回到正号组。以下将原来的 $f$ 写成 $F$，记 $n=i\ell'-i'\ell\ne0$。

对任意正模数 $l$，

$$
 S(m,Fn;l)=
 \sum_{d\mid(F,n,l)}\mu(d)d
 \sum_{e\mid(m,n/d,l/d)}e\,
 S\!\left(\frac Fd,\frac{mn}{de^2};\frac l{de}\right).
 \tag{7.1}
$$

$\mu$ 是 Möbius 函数。尤其不需要 $(F,l)=1$。为证此式，先用 Selberg 恒等式

$$
 S(a,b;l)=\sum_{t\mid(a,b,l)}t\,S(1,ab/t^2;l/t).
 \tag{7.2}
$$

在 $l=p^k$ 上，若 $p^z=(a,b,l)<l$，左端同时除去 $p^z$ 后得到 $p^z$ 倍模 $p^{k-z}$ 的和，其中一个新指标可逆。换元即得右端 $t=p^z$ 的项。$t=p^j$ 且 $j<z$ 时，新模数指数至少是二，第二指标被 $p$ 整除，把单位变量平移 $p^{k-j-1}$ 即知其和为零。若 $z=k\ge1$，余下两项给出 $p^k-p^{k-1}$。再对互素模数用中国剩余定理。若 $l=l_1l_2$ 且 $t=t_1t_2$，则第一局部因子中的逆元满足
$\overline{l_2/t_2}^{\,2}\overline{t_2}^{\,2}=\overline{l_2}^{\,2}$，正好与左端把两个指标都乘 $\overline{l_2}$ 一致，故 (7.2) 成立。

对 (7.1) 两端的 Kloosterman 和都用 (7.2)，按总除数 $t$ 分组，每项的共同部分为 $t S(1,mFn/t^2;l/t)$。固定素数 $p$，令 $\alpha,\beta,\gamma$ 分别为 $m,F,|n|$ 的 $p$ 进赋值。引入 Laurent 多项式

$$
 U_j(T)=T^j+T^{j-2}+\cdots+T^{-j}\quad(j\ge0),\qquad U_{-1}=0 .
$$

逐幂计数得到
$U_i U_j=\sum_{a=0}^{\min(i,j)}U_{i+j-2a}$，
$U_{\beta+\gamma}=U_\beta U_\gamma-U_{\beta-1}U_{\gamma-1}$。
这些 $U_j$（$j\ge0$）线性无关。若 $v_p(t)=z$，左端系数为 $U_\alpha U_{\beta+\gamma}$ 中 $U_{\alpha+\beta+\gamma-2z}$ 的系数，负下标无贡献。右端则来自

$$
 \sum_{b=0,1}(-1)^b(U_\alpha U_{\gamma-b})U_{\beta-b}.
$$

依次降低下标所用的三个数就是 $v_p(d),v_p(e)$ 和最后一次 (7.2) 的除数赋值。它们的和为 $z\le v_p(l)$，故各级模数的整除限制自动满足。两个多项式相等，逐素数相乘即得 (7.1)。

### 7.2 级和长度的改变

在 (6.1) 中原模数为 $r_{\rm old}\ell_1\ell_2$，其中 $\ell_1=\ell,\ell_2=\ell'$。应用 (7.1)，分母中的 $de$ 与分子相消。固定

$$
 E_i=(e,\ell_i),\quad E=E_1E_2,\quad
 q_i=\ell_i/E_i,\quad q=q_1q_2,\quad d_0=de/E .
$$

原 $\ell_1\ell_2$ 无平方因子，且 $(F,\ell_1\ell_2)=1$。故 $E\mid e$，$(d_0,q)=1$，$de\mid r_{\rm old}\ell_1\ell_2$ 等价于 $d_0\mid r_{\rm old}$。每一块只取满足 $(d,\ell_1\ell_2)=1$ 和 $(e,\ell_i)=E_i$ 的原模数对，因任一非零项都有 $d\mid F$。写 $r_{\rm old}=d_0t$ 后，新模数为 $tq$，窗为 $\psi(tq/C)$，其中 $C=PV^2/(de)$。窗非零时 $d_0t\le64PV^2/(\ell_1\ell_2)\le64P$，因此可把 $t$ 扩充到全部正整数。由 $de\mid n$ 知 $E_1\mid i,\ E_2\mid i'$，以 $i_1=i/E_1,\ i_2=i'/E_2$ 作新坐标，置

$$
 D=i_1q_2-i_2q_1,\quad
 f=F/d,\quad m_1=m/e,\qquad
 \frac{mn}{de^2}=m_1\frac{D}{d_0}.
$$

现在的限制是 $D\ne0,\ d_0\mid D$。对 $f$ 的限制 $(f,E)=1$ 可以事先放进共同系数，另保留随 $q$ 变化的 $(f,q)=1$。以下在固定块内把 $m_1$ 简记为 $m$，$a_{em}$ 和 $\omega_{df}$ 的新系数也简写成 $a_m$ 和 $\omega_f$。若 $em\notin[M,2M)$，则相应系数置零，负号组用 $a_{-em}$ 和 $w_i(-\,\cdot\,)$。定义

$$
 \begin{array}{lll}
 T_1=J/E_1,& T_2=J/E_2,& H=V/J,\\
 Q=V^2/E,& U=M/e,& B=JV/(de),\\
 C=PV^2/(de),& s=\sqrt{UB},& r=C/s,\\
 Y=r^2=\dfrac{P^2V^3}{dMJ},&
 N=UB/H=\dfrac{MJ^2}{de^2},&
 G=UE/B=\dfrac{dME}{JV}.
 \end{array}
 \tag{7.3}
$$

从本节起 $Y$ 表示新的平方尺度。$q$ 是整数级，$Q\le q\le4Q$ 是它的大小范围。$B$ 控制 $D/d_0$ 的长度，$C$ 控制新模数的长度。非空块上 $e\le2M$、$de\le |n|\le8JV$，因而 $U\ge1/2,\ B\ge1/8$。

### 7.3 分块估计的准确陈述

对固定块写

$$
 \begin{aligned}
 \mathcal K_q(f,b)&=\sum_{\substack{l\ge1\\q\mid l}}
       \frac{S(f,b;l)}{l}\psi(l/C),\\
 \mathcal V(q_1,q_2)
   &=\sum_{(f,q)=1}\omega_f\sum_{U\le m\le2U} a_m
     \sum_{\substack{i_1,i_2\in\mathbb Z\\D\ne0,\ d_0\mid D}}
       w_1(i_1/T_1)w_2(i_2/T_2)
                \mathcal K_q(f,mD/d_0),\\
 \mathfrak m&=\sum_f|\omega_f|,\qquad
 \mathfrak e=\sum_f|\omega_f|^2,\\
 \mathcal L&=(1+Y/Q^2)(1+E/J+G),\\
 \mathcal O&=\frac{\sqrt Y}{Q}
                   \left(\frac1\rho+\frac E J+G\sqrt V\right).
 \end{aligned}
 \tag{7.4}
$$

求和都按实际有限支集取。三个光滑窗可随 $(q_1,q_2)$ 改变。下面把 $X$ 当成沿任意序列趋于无穷的实参数。称 $A$ 为缓增量，意指最终 $A\ge1$，且对每个固定 $\nu>0$ 最终 $A\le X^\nu$。记 $X^{o(1)}$ 时都按此一致上界理解。

**定理 7.1（分块估计）**　给定缓增量 $A$、最终 $\rho\ge1$ 和趋于无穷的整数阶数 $k$，存在缓增量 $Z$，使下述估计对充分大的 $X$ 以及下列全部数据同时成立。

- $1\le P,V,M\le X$，$M\le AV$，$1\le J\le V/8$，$1\le d\le X$，$1\le e\le2M$，$E_i$ 为正整数，$E\mid e$，$B\ge1/8$。
- $1\le f\le\min(X,Y)$，$|a_m|\le1$。$w_1,w_2,\psi$ 的支集如引理 6.1，至 $k$ 阶的导数绝对值均至多 $A$，包括零阶。
- 取任意集合 $\mathcal Q$，其元素为正整数对 $(q_1,q_2)$，满足 $V\le q_i E_i\le2V$，$q=q_1q_2$ 无平方因子，$(q,d_0)=1$，且每个 $p\mid q$ 都满足 $p\ge\rho$ 和 $p>ZH$。

结论为

$$
 \boxed{\displaystyle
 \sum_{(q_1,q_2)\in\mathcal Q}|\mathcal V(q_1,q_2)|
 \le Z\left[
 \mathfrak m(U+UB)
 +Q\sqrt N\left(\sqrt{\mathfrak e\mathcal L}
                         +\mathfrak m\sqrt{\mathcal O}\right)\right].}
 \tag{7.5}
$$

同一个 $Z$ 同时限制粗糙度和最终损失。这个量可以依赖三条给定序列，不能再依赖某一个求和块。下一节开始证明这条定理。先说明它怎样结束 (6.1) 的证明。

### 7.4 从分块估计读出严格节省

取 $\kappa_0=1/9-\min(\delta,1/9)/10$，$\rho=X^{\kappa_0}$。当 (5.1) 可满足时，$\delta\le1/9$。暂时假设
$X^j\le J\le A X^j$、$M\le AV$，且定理 7.1 的其他条件都满足。仍用 $F$ 表示原来的正平移差，定义

$$
 m_d=\sum_{d\mid F}|\omega_F|,\qquad
 L_d=m_d+\sqrt{m_d/d},\qquad S_*=X^{-\delta/10},\quad R_0=X^{-\kappa}.
$$

和式中 $d$ 固定，对 $F$ 求和。去掉掩码只能增大绝对质量，故
$\mathfrak m\le m_d$，
$\mathfrak e\le\min(R_0m_d,m_d^2)$。
我们证明每块除以 $PV^2/e$ 后至多为 $100ZA^4 S_* L_d$。

令 $K_1=MJ^2/P^2$，$K_2=VJ/P^2$。参数区间给出

$$
 \begin{gathered}
 1/(PV)\le S_*,\qquad J/P\le AS_*,\qquad R_0\le S_*^2,\\
 K_1R_0\le A^3S_*^2,\qquad K_1/\rho^2\le A^3S_*^4,\qquad
 K_2\le AS_*^4 .
 \tag{7.6}
 \end{gathered}
$$

关键是 $K_1\le A^3 X^{j+3v-1}$，而 $j+3v-1\le1/9-\delta$，因此即使 $\kappa$ 从下方接近 $1/9$，第一种能量项仍有固定节省。另有 $K_2\le A X^{3v-1}$，由 $v\le11/36-\delta$ 也有严格节省。

直接项除以 $PV^2/e$ 后不超过
$\mathfrak m (M/V)(1/(PV)+J/(Pde))$。对其余两项先平方。公因子为

$$
 T=\frac{e^2 Q^2 N}{P^2V^4}=\frac{K_1}{dE^2}.
$$

主项恰好展开成六项

$$
 \begin{aligned}
 T\mathcal L={}&
 \frac{K_1}{dE^2}+\frac{K_1}{dEJ}
 +\left(\frac MV\right)^2\frac{K_2}{E}\\
 &+\frac{J/V}{d^2}+\frac{E/V}{d^2}
                   +\frac{(M/V)(E/V)}d .
 \end{aligned}
 \tag{7.7}
$$

第一、二项用 $\mathfrak e\le R_0m_d$，第三项用 $\mathfrak e\le m_d^2$，后三项再用第一种界。利用 $E\le2M\le2AV$、$m_d/d\le L_d^2$、$m_d\le L_d$ 和 (7.6)，得
$T\mathcal L\mathfrak e\le8A^4S_*^2L_d^2$。

设 $T_1'=T\sqrt Y/Q$。交叉项分成三项，对每一项再平方有

$$
 \begin{aligned}
 (T_1'/\rho)^2&=\frac{K_1}{\rho^2}\frac{J/V}{d^3E^2},\\
 (T_1'E/J)^2&=\frac MV\,\frac{K_2}{Vd^3},\\
 (T_1'G\sqrt V)^2&=\left(\frac MV\right)^3\frac{K_2}d .
 \end{aligned}
 \tag{7.8}
$$

故 $T\mathcal O\le3A^2 S_*^2$。取回各平方根，所需的每块上界成立。注意若在 (7.7) 的第三项也一律使用 $R_0m_d$，就会丢掉对 $d$ 求和所需的衰减。

### 7.5 求和顺序与固定阶数

由除数界和 Cauchy 不等式，

$$
 \sum_{d\le X}m_d=\sum_F|\omega_F|\tau(F)\le X^{o(1)},\qquad
 \sum_{d\le X}\sqrt{m_d/d}
 \le\left(\sum_dm_d\sum_{d\le X}1/d\right)^{1/2}\le X^{o(1)}.
$$

这里第一个等式用了 $F\le X$。非空块有 $e\mid m$，而 $|m|\le VX^\epsilon\le X$ 对下文所取 $\epsilon\le1/4$ 成立。每个 $e\le X$ 的 $E_1,E_2$ 至多有 $\tau(e)^2$ 种选择，故 $\sum_{e\le X}\tau(e)^2/e\le X^{o(1)}$。按 $m$ 的正负和二进段分组也只花 $O(\log X)$。于是总计为 $PV^2 X^{-\delta/10+o(1)}$。

最后解释这个序列论证如何给出引理 6.1 所需的**固定** $\epsilon,K$。若取 $\sigma_0=\delta/20$ 仍不存在合适的二者，就能对每个整数 $i\ge1$ 取一个 $X_i\ge i$，使
$K=i,\ \epsilon=1/(i+1)^2$ 时引理失败。沿此序列取 $A_i=X_i^{1/(i+1)}$。所有阶数不超过 $i$ 的导数均受 $A_i$ 控制，且 $A_i$ 缓增。定理 7.1 给出同样缓增的 $Z_i$。

由 $h\ge\delta$，最终 $8J\le V$。因 $H\le X^h$ 且 $Z\le X^\delta$，粗数条件保证 $p>ZH$。原来 $F\le X^{1-\xi/2}$，而

$$
 MJ\le A^2 V X^j,\qquad
 F M J\le P^2V^3
$$

最终成立，第二式使用 $A^2\le X^{\xi/2}$ 和 $1+j=2u+2v$。故 $f=F/d\le Y$。其余范围从第 7.2 节可知。所有非空块都满足定理 7.1，求和后至多 $PV^2X^{-\delta/20}$，与所选失败序列矛盾。这就从 (7.5) 推出了引理 6.1。$\square$

<a id="sec-8"></a>

## 8. 逐轨道的射影大筛

本节估计整数矩阵作用下的折叠二次型。在一条轨道上，两个矩阵底行的行列式同时给出两个量。一方面，它记录两行在各个模数下是否代表同一射影点。另一方面，在合适的支集上，它等于两个高度与角坐标之差的绝对值之积，再乘一个公共尺度。利用第一种描述可以构造一族半正定矩阵，利用第二种描述可以在两个互补除数之间换序。下面给出这两步以及高度误差的处理。

### 8.1 大筛的形式和支集条件

记 $\Gamma=SL_2(\mathbb Z)$。将 $x=(v,w)\in\mathbb R^2\times\mathbb R^2$ 看成以 $v,w$ 为两列的矩阵，写 $\Delta(x)=v_1w_2-v_2w_1$，$\gamma x=(\gamma v,\gamma w)$。积分用四维勒贝格测度 $dx$。称 $f$ 为种子函数，若 $f$ 可测，且有 $B\ge1$ 使得 $f(x)\ne0$ 时

$$
\Delta(x)\ge1,\qquad |v_i|,|w_i|,|f(x)|\le B\quad (i=1,2).
$$

对实权 $\omega$ 和复值种子函数 $f,g$，记

$$
P_\omega g(x)=\sum_{\gamma\in\Gamma}\omega(|\gamma_{21}|)g(\gamma x),
\qquad
\mathcal B_\omega(f,g)=\Re\int f(x)\overline{P_\omega g(x)}\,dx .
$$

特别地，$t_q(m)=1_{\{q\mid m\}}$，$P_{t_q}g$ 就是沿 $\Gamma_0(q)=\{\gamma\in\Gamma:q\mid\gamma_{21}\}$ 的折叠和。在任一有界区域上，和式中只有有限多个矩阵可能贡献。事实上，如果 $x$ 的各坐标绝对值至多为 $B'$，$B$ 是 $g$ 的上述界，且 $g(\gamma x)\ne0$，则 $\Delta(x)=\Delta(\gamma x)\ge1$，由 $\gamma=(\gamma x)x^{-1}$ 知 $\gamma$ 的各项绝对值至多 $2BB'$。因此 $P_\omega g$ 可测且局部有界，二次型中的被积函数绝对可积。

令 $D,s$ 为正整数，对 $m\ge0$ 定义

$$
r_D(s)=\frac1s\prod_{p\mid s,\ p\nmid D}\frac p{p+1},
\qquad
C_{D,s}(m)=r_D(s)\sum_{e\mid s}\mu(s/e)\frac{t_{De}(m)}{r_D(e)} .
$$

乘积中的 $p$ 总取素数。$C_{D,s}$ 给出相对于基准模数 $D$ 的第 $s$ 层。绝对分层取基准模数 $1$。

对每个 $x$ 考察有限集 $\mathcal V_x=\{\gamma\in\Gamma:f(\gamma x)\ne0\}$。两矩阵的底行行列式记为

$$
[\gamma,\lambda]=\gamma_{21}\lambda_{22}-\gamma_{22}\lambda_{21}
=(\gamma\lambda^{-1})_{21}.
$$

称 $f$ 满足尺度 $A\ge0$ 的轨道条件，若对每个 $x$，可以为 $\mathcal V_x$ 中各矩阵选取坐标 $t_\gamma\in[0,1]$ 和高度 $1\le u_\gamma\le1+1/4096$，满足

$$
|[\gamma,\lambda]|=A u_\gamma u_\lambda|t_\gamma-t_\lambda|,
\qquad [\gamma,\lambda]\ne0\quad(\gamma\ne\lambda).
$$

坐标和高度只须在各自轨道上存在，不要求它们依赖于 $x$ 的方式可测。

**定理 8.1**　任给 $\varepsilon>0$，对充分大的整数 $X$，下述结论同时成立。设 $0\le A\le X$，$D\ge1$ 为整数，$1\le R\le X$，$J$ 为 $[R,2R]$ 内的正整数集，且每个 $s\in J$ 都与 $D$ 互素。若种子函数 $f$ 满足尺度 $A$ 的轨道条件，则

$$
\sum_{s\in J}\mathcal B_{C_{1,Ds}}(f,f)
\le X^\varepsilon\left(R+\frac{A}{DR}\right)\int |f(x)|^2\,dx .
\tag{8.1}
$$

单独一个模数的完整折叠满足

$$
\mathcal B_{t_D}(f,f)\le X^\varepsilon\left(1+\frac AD\right)\int |f(x)|^2\,dx .
\tag{8.2}
$$

在 (8.1) 左边把 $C_{1,Ds}$ 换成 $C_{D,s}$ 后，可以撤去 $(s,D)=1$ 的条件。这里 $D$ 无需上界，$J$ 可任取子集。各项二次型非负。

实际应用中可以用以下支集限制验证轨道条件。若存在 $r,C>0,\ b\in\mathbb R$，使 $f(x)\ne0$ 时

$$
v_2>0,\qquad 0\le v_1/v_2<1,\qquad
1\le\frac{v_2}{r\sqrt{\Delta(x)}}\le1+\frac1{4096},
\qquad b\le\frac{w_2}{v_2}\le b+C ,
\tag{8.3}
$$

则可取 $A=r^2 C$。事实上，对 $x_\gamma=\gamma x=(v_\gamma,w_\gamma)$，置

$$
u_\gamma=\frac{(v_\gamma)_2}{r\sqrt{\Delta(x)}},\qquad
t_\gamma=\frac{(w_\gamma)_2/(v_\gamma)_2-b}{C}.
$$

两底行作用在同一 $x$ 上，故

$$
[\gamma,\lambda]\Delta(x)
=(v_\gamma)_2(w_\lambda)_2-(w_\gamma)_2(v_\lambda)_2 ,
$$

给出所需分解。若 $[\gamma,\lambda]=0$，则 $\gamma\lambda^{-1}$ 是整数上三角矩阵，两个对角元同为 $1$ 或同为 $-1$。第二坐标正迫使它们同为 $1$，此时 $v_1/v_2$ 改变一个整数。两个比值都在同一半开区间 $[0,1)$，故该整数为零，$\gamma=\lambda$。这说明 (8.3) 中的正号和半开边界都用来保证不重复。

### 8.2 射影分层的正性

固定任意有限矩阵族 $\gamma_i\in\Gamma$，令 $m_{ij}=|[\gamma_i,\gamma_j]|$。记

$$
T_q=(t_q(m_{ij}))_{ij},\qquad M_{D,s}=(C_{D,s}(m_{ij}))_{ij}.
$$

对实对称矩阵 $M$，记 $M[y]=\sum_{i,j}y_iM_{ij}y_j$，并以 $M\succeq N$ 表示 $M-N$ 半正定。逐项积记为 $\circ$，全 $1$ 矩阵记为 $\mathbf J$。两个半正定矩阵的逐项积半正定，因为若分别写成两组向量的格拉姆矩阵，逐项积就是对应张量积向量的格拉姆矩阵。

条件 $q\mid [\gamma_i,\gamma_j]$ 给出一个等价关系，这可由 $\gamma_i\gamma_j^{-1}\in\Gamma_0(q)$ 看出。因此 $T_q[y]$ 是各个等价类内系数之和的平方和。进一步，对任意素数 $p$，

$$
T_{qp}-r_q(p)T_q\succeq0 .
\tag{8.4}
$$

证明只需说明每个模 $q$ 的类至多分成 $1/r_q(p)$ 个模 $qp$ 的类，再对这些子类的和用柯西不等式。

若 $p\nmid q$，底行在模 $p$ 下非零，按它在射影直线上的方向再分为至多 $p+1$ 类。两个方向一致等价于底行行列式被 $p$ 整除，故分出的正是模 $qp$ 的类。若 $p\mid q$，在每个模 $q$ 的类内固定代表 $\lambda$，将其中各矩阵右乘 $\lambda^{-1}$，底行变为 $(qa_i,b_i)$，其中 $p\nmid b_i$。共同右乘保持底行行列式，而

$$
qp\mid q(a_i b_j-b_i a_j)
\quad\Longleftrightarrow\quad
a_i/b_i=a_j/b_j\pmod p .
$$

故至多分为 $p$ 类。两种情形中 $r_q(p)$ 分别为 $1/(p+1)$ 和 $1/p$，从而 (8.4) 成立。

从定义直接得到

$$
r_D(ab)=r_D(a)r_{Da}(b),\qquad
t_{Dn}(m)=\sum_{s\mid n} C_{D,s}(m)r_{Ds}(n/s).
\tag{8.5}
$$

第二式是第一式与莫比乌斯反演的结果。对每个固定 $m$，若 $D\nmid m$，所有 $C_{D,s}(m)$ 都为零。若 $D\mid m$，则 $s\mapsto t_{Ds}(m)$ 是积性函数，$r_D$ 也积性，因此对 $(a,b)=1$ 有
$M_{D,ab}=M_{D,a}\circ M_{D,b}$。又

$$
M_{D,1}=T_D,\qquad
M_{D,p^{j+1}}=T_{Dp^{j+1}}-r_{Dp^j}(p)T_{Dp^j} .
$$

由 (8.4) 和逐项积的正性得到 $M_{D,s}\succeq0$。从 (8.5) 还得到 $T_D\succeq M_{1,D}$。当 $(s,D)=1$ 时，$r_D(e)=r_1(e)$ 对 $e\mid s$ 成立，并有

$$
M_{D,s}=T_D\circ M_{1,s}\succeq M_{1,D}\circ M_{1,s}=M_{1,Ds}.
\tag{8.6}
$$

这就是从相对分层转到绝对分层时需要的互素条件。

下文先证明离散形式。假设上述矩阵族满足

$$
m_{ij}=A u_i u_j|t_i-t_j|,\qquad 0\le t_i\le1,\qquad
1\le u_i\le1+1/4096,\qquad m_{ij}>0\quad(i\ne j).
\tag{8.7}
$$

目标是对任意实向量 $y$ 和任意 $J\subseteq[R,2R]\cap\mathbb N$ 证明

$$
\sum_{s\in J} M_{D,s}[y]\le X^\varepsilon\left(R+\frac A{DR}\right)\sum_i y_i^2 .
\tag{8.8}
$$

证明将使用完整的模数和来控制目标区间内的非负部分。为此要在每个非对角元处安排一次精确相消，同时在整个模数范围内保留非负的二次型下界。

### 8.3 离散权与两个互补除数

以下无下限说明的整数级数都从 $1$ 开始。对 $x\ge0$ 置

$$
g(x)=\frac{x}{(1+x)^2},\qquad
W_0(x)=\sum_{n\ge1}\frac1{n^2}g(x/n).
$$

对正整数 $S$ 令

$$
F_S(v)=\sum_{k\ge1}r_S(k)W_0(kv),\qquad
G_S(w)=\sum_{k\ge1}r_S(k)W_0(w/k).
\tag{8.9}
$$

当 $x>0$ 时 $g(1/x)=g(x)$。对 $0<\beta<1$，有 $g(x)\le\min(x,x^{-\beta})$，故

$$
g(x)\le W_0(x)\le\min(\zeta(2)x,\zeta(2-\beta)x^{-\beta}).
$$

由于 $r_S(k)\le1/k$，对 $v>0,w\ge0$ 得

$$
g(v)\le F_S(v)\le\zeta(1+\beta)\zeta(2-\beta)v^{-\beta},\qquad
0\le G_S(w)\le\zeta(2)^2 w .
\tag{8.10}
$$

固定 $m>0,\ a>0$，令 $z=m/(Da)$。有精确恒等式

$$
\sum_{s\ge1} C_{D,s}(m)
\left(F_{Ds}(s/a)-G_{Ds}(z/s)\right)=0 .
\tag{8.11}
$$

确实，$e\mid s$ 时有 $r_D(s)/r_D(e)=r_{De}(s/e)\le e/s$。在 $C_{D,s}(m)$ 的和中，有贡献的 $e$ 都满足 $e\le m$，故

$$
|C_{D,s}(m)|\le (m+1)^2/s .
\tag{8.12}
$$

结合 (8.10) 知 (8.11) 两个级数分别绝对收敛，而且展开 (8.9) 后的二重和仍绝对收敛。按 $n=sk$ 合并再用 (8.5)，两项分别成为

$$
\sum_{n\ge1}t_{Dn}(m)W_0(n/a),\qquad
\sum_{n\ge1}t_{Dn}(m)W_0(z/n).
$$

若 $D\nmid m$，两者均为零。若 $m=Dh$，则 $n$ 走遍 $h$ 的正除数，第二个和中的自变量是 $(h/n)/a$。互换两个除数 $n$ 与 $h/n$ 即给出 (8.11)。在这个换序中，两处出现的分层指标始终是同一个 $s$，两权内也都用 $r_{Ds}$。

### 8.4 距离核的正性和两权的差

接下来解释 (8.9) 中 $n^{-2}$ 的作用。置

$$
D_0(x)=1-\sum_{n\ge1}\frac{x}{(x+n)^2}
=\sum_{n\ge1}\frac{n}{(x+n)^2(x+n+1)}\qquad(x\ge0).
\tag{8.13}
$$

后一等式来自两级数的第 $n$ 项相加等于 $(x+1)((x+n)^{-1}-(x+n+1)^{-1})$。有

$$
\frac1{2x+1}\le D_0(x)\le\frac1{x+1}.
\tag{8.14}
$$

上界用第二个级数中的 $n\le x+n$。下界用

$$
\frac{x}{(x+n)^2}
\le \frac{x}{x+n-1/2}-\frac{x}{x+n+1/2}
$$

求和后从 $1$ 减去。

对 $t_i\in[0,1]$ 及 $z\ge0$，

$$
\big(D_0(z|t_i-t_j|)\big)_{ij}\succeq D_0(z)\mathbf J .
\tag{8.15}
$$

先注意 $1-|t_i-t_j|=\min(t_i,t_j)+\min(1-t_i,1-t_j)$ 给出半正定矩阵，因为 $\min(a,b)=\int_0^1 1_{\{u\le a\}}1_{\{u\le b\}}\,du$ 对 $a,b\in[0,1]$ 成立。对 $\lambda>0$ 展开

$$
\frac1{\lambda+z|t_i-t_j|}
=\frac1{\lambda+z}\sum_{k\ge0}
\left(\frac z{\lambda+z}\right)^k(1-|t_i-t_j|)^k .
$$

右边去掉常数项后仍为半正定矩阵，因为每个正次幂都是半正定矩阵的逐项积。若两个矩阵分别以 $a\mathbf J,b\mathbf J$ 为半正定意义的下界，$a,b\ge0$，则逐项积以 $ab\mathbf J$ 为下界。对 (8.13) 最后一式的三个分母因子应用这一事实，再逐项求和便得 (8.15)。

令 $\chi_S(p)=-1_{\{p\nmid S\}}/(p+1)$，定义两个算术函数

$$
c_S(h)=\frac{\mu^2(h)}h\prod_{p\mid h}\chi_S(p),\qquad
d_S(h)=\frac1{h^2}\prod_{p\mid h}(1+p\chi_S(p)).
$$

当 $j=1,2$ 时记 $a_j(n)=n^{-j}$，用 $*$ 表示狄利克雷卷积。展开素因子乘积得

$$
r_S=c_S*a_1,\qquad d_S=c_S*a_2,\qquad
|c_S(h)|\le h^{-2},\qquad d_S(h)\ge0,\quad d_S(1)=1 .
\tag{8.16}
$$

置 $B_S=\zeta(2)\sum_h c_S(h)$。将 (8.16) 代入 (8.9)，用

$$
\sum_{j\ge1}\frac1j g(x/j)=1-D_0(x)
$$

可得

$$
B_S-F_S(v)=\sum_{h,n\ge1}\frac{c_S(h)}{n^2}D_0\left(\frac n{hv}\right),
\qquad
B_S-G_S(w)=\sum_{h\ge1}d_S(h)D_0(w/h).
\tag{8.17}
$$

具体地，写 $k=hj$。第一式中 $g(hjv/n)=g(n/(hvj))$，故对 $j$ 求和得到 $1-D_0(n/(hv))$。第二式中对 $j$ 求和得到 $1-D_0(w/(hn))$，再合并 $hn$，系数即 $d_S$。这些换序均由 $\sum_{h,n}|c_S(h)|/n^2<\infty$ 及 $0\le1-D_0\le1$ 保证。

由第二式、(8.14) 和 (8.15)，

$$
B_S-G_S(w)\ge\frac1{2w+1},\qquad
G_S(w)\mathbf J-\big(G_S(w|t_i-t_j|)\big)_{ij}\succeq0 .
\tag{8.18}
$$

为控制第一式中的带符号系数，记

$$
E_S(v)=\sum_{h,n\ge1}\frac{|c_S(h)|}{n^2}D_0\left(\frac n{hv}\right),\qquad
K_\beta=\zeta(2-\beta)\zeta(2).
$$

由 $D_0(n/(hv))\le\min(1,hv/n)\le(hv)^\beta$ 有

$$
|B_S-F_S(v)|\le E_S(v)\le K_\beta v^\beta .
\tag{8.19}
$$

固定 $0<\beta<1$ 和 $d>0$，取参数 $Q\ge1,\ L\ge0$ 满足

$$
4K_\beta d^\beta\le1,\qquad
8K_\beta\frac LQ Q^{1-\beta}\le1,\qquad
2\zeta(2)^2\frac LQ(1+1/d)^2\le1 .
\tag{8.20}
$$

设 $v\ge1/Q,\ w\ge0,\ vw\le L/Q$，令 $b_S(v,w)=F_S(v)-G_S(w)$。有以下两个范围的下界。

$$
E_S(v)\le\frac1{2(2w+1)}\le b_S(v,w)\quad(v\le d),
\qquad
F_S(v)/2\le b_S(v,w)\quad(v\ge d).
\tag{8.21}
$$

第一式用 $2K_\beta v^\beta+4K_\beta wv^\beta\le1$，其中 $wv^\beta=(wv)v^{-(1-\beta)}\le (L/Q)Q^{1-\beta}$，再用 (8.18) 至 (8.19)。第二式用

$$
2G_S(w)\le2\zeta(2)^2 w\le\frac{v}{(v+1)^2}\le F_S(v),
$$

中间的不等式正是 (8.20) 第三项与 $v\ge d$ 的结果。特别地，$b_S(v,w)$ 在这两种范围均非负。

### 8.5 同时吸收所有高度误差

在 (8.11) 中要用 $a=Q u_i u_j$，这样 (8.7) 才能把 $z=m_{ij}/(Da)$ 化成只含角坐标的距离。为把 $F_S(v/(u_i u_j))$ 与 $F_S(v)$ 比较，需要保留系数之间的相消。记

$$
\theta_{ij}=u_i u_j-1,\qquad
\mathcal E(M)=\sum_{k\ge0}\left|\sum_{i,j}M_{ij}(2\theta_{ij})^k\right|.
$$

这里 $M$ 可为任一实矩阵。由 (8.7) 有 $|2\theta_{ij}|<1$。

先证明在 (8.20) 至 (8.21) 的条件下

$$
\left|\sum_{i,j}M_{ij}
\left(F_S\left(\frac v{1+\theta_{ij}}\right)-F_S(v)\right)\right|
\le 64 b_S(v,w)\mathcal E(M\circ\theta).
\tag{8.22}
$$

若函数 $h(\theta)$ 是至多三个形如 $1+a\theta$ 或 $(1+a\theta)^{-1}$ 的因子之积，$0\le a\le1$，则它在 $\theta=0$ 处的幂级数常数项为 $1$，第 $k$ 项系数绝对值至多 $\binom{k+2}{2}\le32\cdot2^{k-1}$，$k\ge1$。所以

$$
\left|\sum_{i,j}M_{ij}(h(\theta_{ij})-1)\right|
\le32\mathcal E(M\circ\theta).
$$

对 $x>0$，

$$
\frac{g(x/(1+\theta))}{g(x)}
=\frac{1+\theta}{(1+\theta/(1+x))^2}.
$$

故用 (8.9) 中的非负系数求和，可将 (8.22) 左边估为 $32F_S(v)\mathcal E(M\circ\theta)$。另一种估计来自 (8.17) 的第一式。把 $v$ 换成 $v/(1+\theta)$，则其中 $D_0(x)$ 变为 $D_0(x(1+\theta))$。在 (8.13) 的最后一个级数中，每项的比值为

$$
\left(1+\frac{x\theta}{x+n}\right)^{-2}
\left(1+\frac{x\theta}{x+n+1}\right)^{-1}.
$$

这给出上界 $32E_S(v)\mathcal E(M\circ\theta)$，常数 $B_S$ 在差中消去。两种估计均由绝对收敛的级数逐项相加而来。在 $v\le d$ 时用后一种，在 $v\ge d$ 时用前一种，(8.21) 即给出 (8.22)。

下面给出将 (8.22) 用于整族矩阵的方法。令 $\mathcal S$ 为任意有限正整数集，写

$$
M_s=M_{D,s},\qquad v_s=s/Q,\qquad w_s=L/s,\qquad b_s=b_{Ds}(v_s,w_s).
$$

这里 $v_sw_s=L/Q$，所以 $b_s\ge0$。定义矩阵

$$
N_s(i,j)=C_{D,s}(m_{ij})
\left(F_{Ds}\left(\frac{s}{Q u_i u_j}\right)
-G_{Ds}\left(\frac{L|t_i-t_j|}{s}\right)\right).
\tag{8.23}
$$

若已知对一切实向量 $y$ 有

$$
\sum_{s\in\mathcal S}N_s[y]\le E_0\sum_i y_i^2,\qquad E_0\ge0,
\tag{8.24}
$$

则要证明

$$
\sum_{s\in\mathcal S}b_s M_s[y]\le2E_0\sum_i y_i^2 .
\tag{8.25}
$$

由 (8.18)，若将 (8.23) 中的 $u_i u_j$ 全部改成 $1$，所得矩阵减去 $b_sM_s$ 后是两个半正定矩阵的逐项积。用 (8.22) 恢复高度，记 $M_s[x,y]_{ij}=x_i M_s(i,j)y_j$，则

$$
b_sM_s[y]\le N_s[y]+64 b_s\mathcal E(M_s[y,y]\circ\theta).
\tag{8.26}
$$

现在固定向量 $y^0$，在盒子 $|y_i|\le |y_i^0|$ 上取

$$
K=\max_y\sum_{s\in\mathcal S}b_sM_s[y].
$$

这是紧集上连续函数的最大值。对于盒内任意 $x,y$，置

$$
T_k(x,y)=\sum_{s\in\mathcal S}b_s
\left|\sum_{i,j}x_i M_s(i,j)y_j(2\theta_{ij})^k\right|.
$$

由半正定性，$T_0(x,y)\le\sum_s b_s(M_s[x]+M_s[y])/2\le K$。令

$$
\alpha_i=4096(u_i-1),\qquad \lambda_i=u_i/2.
$$

二者绝对值均不超过 $1$，且

$$
2\theta_{ij}=\frac{\alpha_i\lambda_j}{1024}+\frac{\alpha_j}{2048}.
$$

因此，向量乘法按坐标进行时，

$$
T_{k+1}(x,y)\le
\frac{T_k(\alpha x,\lambda y)}{1024}
+\frac{T_k(x,\alpha y)}{2048}.
$$

新向量仍在同一盒子内，归纳得 $T_k(x,y)\le K\,512^{-k}$。从而

$$
\sum_{s\in\mathcal S}b_s\mathcal E(M_s[y,y]\circ\theta)
=\frac12\sum_{k\ge1}T_k(y,y)\le\frac K{512}.
\tag{8.27}
$$

取实现 $K$ 的同一个向量 $y$，对 (8.26) 求和并用 (8.24)，得

$$
K\le E_0\sum_i (y_i^0)^2+\frac{64}{512}K .
$$

移项就得到 (8.25)。其中的最大化涵盖所有 $s\in\mathcal S$，特别是稍后为完成除数换序而加进来的区间外模数。这个共同最大值使 (8.27) 的右边不含模数个数。

### 8.6 截断与尺度选择

回到 (8.7)，设 $Y$ 为正整数，$Q\ge1$，且 $4A+1\le Y,\ 4Q\le Y$。置

$$
L=\frac A{DQ},\qquad U=Y^{16},\qquad \mathcal S=\{1,\ldots,U\}.
$$

由 $m_{ij}\le4A|t_i-t_j|$，各 $m_{ij}+1\le Y$。又不同下标对应的 $4At_i$ 相距至少 $1$，所以指标总数至多 $Y$。这个结论也包括 $A=0$ 的情形，此时至多只有一个下标。

先证明 (8.24)，暂不要求 (8.20)。对于 $i\ne j$，取

$$
m=m_{ij},\qquad a=Q u_i u_j,\qquad
z=\frac m{Da}=L|t_i-t_j|.
$$

则 $m>0,\ 1\le a\le4Q\le Y,\ 0\le z\le Y$，由 (8.11) 得 $\sum_{s\ge1}N_s(i,j)=0$。为估计截断的尾部，在 (8.10) 中取 $\beta=1/2$，再用 (8.12) 得

$$
|N_s(i,j)|
\le \frac{(m+1)^2}{s^{3/2}}
\left(\zeta(3/2)^2 a^{1/2}+\zeta(2)^2 z\right).
$$

当 $s>U$，$s^{-3/2}\le U^{-1/4}s^{-5/4}$。因此

$$
\left|\sum_{s=1}^U N_s(i,j)\right|
\le \frac{C_*}{Y},
\qquad C_*=\zeta(5/4)(\zeta(3/2)^2+\zeta(2)^2).
\tag{8.28}
$$

这里截断所得的 $Y^{-4}$ 抵消了 $(m+1)^2$ 和括号中的至多 $Y^3$，余下 $Y^{-1}$ 正好用于指标求和。

对角线上 $m=0$，不使用除数换序。由 $M_{D,s}$ 的半正定性，$C_{D,s}(0)\ge0$。在 (8.5) 中取 $m=0,n=s$，右边各项非负，最后一项系数为 $1$，故 $C_{D,s}(0)\le1$。又 $G_{Ds}(0)=0$。此时用任意 $0<\beta<1$。对 $s\le U$ 有 $s^{-\beta}\le U^{2(1-\beta)}s^{-(2-\beta)}$，故

$$
\sum_{s=1}^U N_s(i,i)
\le 4\zeta(1+\beta)\zeta(2-\beta)^2 Y^{32(1-\beta)}Q .
$$

结合 (8.28) 与 $(\sum_i|y_i|)^2\le Y\sum_i y_i^2$，证明了 (8.24)，其中可取

$$
E_0=C_\beta Y^{32(1-\beta)}Q,\qquad
C_\beta=4\zeta(1+\beta)\zeta(2-\beta)^2+C_* .
\tag{8.29}
$$

现在选择参数。令

$$
\tau=\min(1/8,\varepsilon/200),\qquad
\beta=1-\tau,\qquad Y=X^4,\qquad P=Y^\tau,
$$

$$
B_R=R+\frac{A}{DR},\qquad Q=P B_R,\qquad L=\frac{A}{DQ}.
$$

固定 $d>0$ 足够小使 $4K_\beta d^\beta\le1$。对充分大的 $X$ 同时有

$$
dP\ge2,\qquad
8K_\beta Y^{1-\beta}\le P^2,\qquad
2\zeta(2)^2(1+1/d)^2\le P^2 .
$$

由于 $1\le P\le X,\ R\le B_R\le2X$，有 $4Q\le Y,\ 4A+1\le Y$。此外 $LP=A/(DB_R)\le R$，进而 $LP^2\le Q$。由 $L/Q\le P^{-2}$ 和 $Q\le Y$ 可知 (8.20) 成立，故可以对 (8.29) 应用 (8.25)。

每个 $s\in J$ 满足 $R\le s\le2R\le dQ$ 且 $s\le U$。在 (8.21) 中用 $v=s/Q,\ w=L/s\le L/R\le1$，得到 $b_s\ge1/6$。全部 $b_sM_s$ 都半正定，于是

$$
\sum_{s\in J}M_s[y]\le6\sum_{s=1}^U b_sM_s[y]
\le12 C_\beta Y^{32(1-\beta)}P B_R\sum_i y_i^2 .
$$

最后 $Y^{32(1-\beta)}P=X^{132\tau}$，且 $132\tau<\varepsilon$。由此对充分大 $X$ 得 (8.8)，门槛仅依赖 $\varepsilon$。结合 (8.6) 即得互素情形下的绝对分层估计。在相对估计中令 $R=1,J=\{1\}$，由 $M_{D,1}=T_D$ 得

$$
T_D[y]\le X^\varepsilon(1+A/D)\sum_i y_i^2 .
\tag{8.30}
$$

### 8.7 从单条轨道到折叠二次型

说明为什么上述逐轨道估计可以直接积分。记 $\mathcal F=P_{t_1}$ 为全群折叠。若 $h_1,h_2$ 是实值种子函数，则

$$
\int h_1\,\mathcal F h_2\,dx=\int h_2\,\mathcal F h_1\,dx .
\tag{8.31}
$$

由 第 8.1 节 的有限性，展开后只有有限项非零。每项作变量替换 $x\mapsto\gamma x$，因两列上均作用行列式为 $1$ 的矩阵，四维测度不变。再用 $\gamma\mapsto\gamma^{-1}$ 即得 (8.31)。

若实值种子函数 $h$ 满足 $\mathcal Fh\ge0$，定义

$$
\lambda_h(x)=\frac{|h(x)|}{\mathcal F|h|(x)}
$$

并在分母为零时取零。它是取值在 $[0,1]$ 的种子函数。分母沿轨道不变，故在 $h(x)\ne0$ 处有 $\mathcal F\lambda_h(x)=1$。因此

$$
\int h\,dx=\int h\,\mathcal F\lambda_h\,dx
=\int \lambda_h\,\mathcal Fh\,dx\ge0 .
\tag{8.32}
$$

对两个密度的差使用 (8.32)，就能把全轨道求和后的逐点不等式转成积分不等式。这里积分的两个乘积都含有支集有界的因子，因而避开了同一轨道在全空间内的重复计数。

取任意实权 $\omega$，记 $h_\omega(x)=\Re(f(x)\overline{P_\omega f(x)})$。这也是种子函数。固定 $x$ 并列出 $\mathcal V_x=\{\gamma_i\}$，令 $a_i=\Re f(\gamma_i x)$，$b_i=\Im f(\gamma_i x)$。在 $P_\omega f(\gamma_i x)$ 中令 $\gamma\gamma_i=\gamma_j$，则 $|\gamma_{21}|=|[\gamma_j,\gamma_i]|=m_{ij}$。记 $M_\omega=(\omega(m_{ij}))_{ij}$，有

$$
\mathcal F h_\omega(x)=M_\omega[a]+M_\omega[b],\qquad
\mathcal F(|f|^2)(x)=\sum_i(a_i^2+b_i^2).
\tag{8.33}
$$

若 $\mathcal V_x$ 为空，两式都为零。给定支集条件 (8.7)，对 $a,b$ 分别使用 (8.8)、(8.6)，再由 (8.32) 比较积分，便得到 (8.1) 及其相对版本。对 (8.30) 作同样处理得到 (8.2)。定理 8.1 得证。

还记录后文需要的二次型性质。对任意种子函数，第 8.2 节 的正性和 (8.32) 至 (8.33) 给出 $\mathcal B_\omega(f,f)\ge0$，其中 $\omega=t_q$ 或 $C_{D,s}$，无需 (8.7)。取两个种子函数时可将访问集换成两者的并集，因为补上的坐标值为零。由矩阵对称性或对积分换元可知 $\mathcal B_\omega$ 是对称的实双线性型。把非负性应用于 $f+tg$，$t\in\mathbb R$，即得

$$
|\mathcal B_\omega(f,g)|^2
\le\mathcal B_\omega(f,f)\mathcal B_\omega(g,g).
\tag{8.34}
$$

最后由权的线性性和 (8.5) 得到逐除数复原公式

$$
\mathcal B_{t_{Dn}}(f,g)
=\sum_{s\mid n}r_{Ds}(n/s)\mathcal B_{C_{D,s}}(f,g).
\tag{8.35}
$$

这两个公式允许在两边使用不同的支集尺度，然后分别估计各自的平方项。

**证明索引**　命名空间 `AdjacentPair.Projective` 中，`BatchOrbitKernel.lean` 的 `D₀_psd`、`Layer.reverse_psd`、`Layer.difference_moves`、`absorb` 分别处理距离核、反向权和整族高度误差。`BatchOrbitScale.lean` 的 `frame_pencil`、`switched_hasSum`、`Window.sieve`、`Chart.band`、`Uniform.relative`、`Uniform.absolute`、`Uniform.single` 给出射影分层、互补除数换序和离散估计。`BatchOrbitAction.lean` 的 `Seed.orbit_nonneg`、`orbit_pair`、`Uniform.folded`、`Uniform.full`、`Slice.banded` 对应折叠积分、定理 8.1 及切片条件。

<a id="sec-9"></a>

## 9. 逐素数迹与换尖点

### 9.1 换尖点以后保留的级

沿用第 8 节的种子和二次型。记 $x=(v,w)$，$v=(v_1,v_2)^{\mathsf T}$，$w=(w_1,w_2)^{\mathsf T}$，$\Delta=\det x$。矩阵从左边作用。种子是有界可测函数，非零处有 $\Delta\ge1$ 且四个坐标有界。对正整数 $S$，置

$$
 \begin{aligned}
 \Gamma_S&=\{\gamma\in\Gamma:S\mid\gamma_{21}\},&
 P_S f(x)&=\sum_{\gamma\in\Gamma_S}f(\gamma x),\\
 N_S f(x)&=\sum_{\gamma\in\Gamma}C_{1,S}(|\gamma_{21}|)f(\gamma x),&
 B_S&=\mathcal B_{t_S},\qquad B_S^\circ=\mathcal B_{C_{1,S}} .
 \end{aligned}
$$

$B_S$ 和 $B_S^\circ$ 是**实双线性型**。另记

$$
      \mathscr P_S(f,g)=\int f(x)\overline{P_Sg(x)}\,dx,\qquad
      B_S(f,g)=\operatorname{Re}\mathscr P_S(f,g).
$$

在复配对中，第一项线性，第二项共轭线性。若 $\mathscr P_S(f,g)\ne0$，取 $\zeta=\mathscr P_S(f,g)/|\mathscr P_S(f,g)|$ 即有 $|\mathscr P_S(f,g)|=B_S(f,\zeta g)$，为零时取 $\zeta=1$。同一约定适用于将 $P_S$ 换成 $N_S$ 的配对。在下文的实双线性估计中可先把这样的相位并入第二项。特别地，对任一实权 $w$，$\mathcal B_w(\zeta g,\zeta g)=|\zeta|^2\mathcal B_w(g,g)$。

写

$$
 n(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad
 \Pi f(x)=\sum_{\ell\in\mathbb Z} f(n(\ell)x),\qquad
 \xi(x)=v_1/v_2\quad(v_2\ne0).
$$

若 $\Pi f(n(t)x)=e(mt)\Pi f(x)$ 对一切 $t,x$ 成立，称 $f$ 有水平频率 $m\in\mathbb Z$。以下称其周期和满足窗条件 $(r,A,M)$，是指 $r>0,A\ge1,M\ge0$ 且在 $\Pi f\ne0$ 处

$$
       1\le\Delta\le A,\qquad r/A\le v_2\le Ar,\qquad
       |w_2|\le Ar,\qquad |\Pi f|\le M.
$$

称 $f$ 满足级 $S$ 的频率条件，是指它为有限个单频种子之和，每项具有某组窗参数，频率 $m\ne0$ 且 $(|m|,S)=1$。各项参数可以不同。

以下 $S$ 无平方因子，$D\mid S$。在本节 $D$ 表示换尖点的因子。取

$$
 W_D=\frac1{\sqrt D}
     \begin{pmatrix}Da&b\\Sc&Dd\end{pmatrix},\qquad
 a,b,c,d\in\mathbb Z,\qquad D a d-(S/D)bc=1 .
$$

存在性由 $(D,S/D)=1$ 得到。记

$$
 I(h)=\prod_{p\mid h}(p+1),\qquad
 \mathfrak g(h)=4^{\omega(h)}/\sqrt h,\qquad
 R_j f(v,w)=f(v-jw,w).
$$

这里 $\omega(h)$ 为不同素因子的个数，$I(h)$ 只用于无平方因子的 $h$。当 $h\mid S$ 且 $T=S/h$ 时，$r_T(h)=1/I(h)=I(T)/I(S)$。

**定理 9.1（换尖点与降级）。** 对任一种子 $f$，存在种子 $u$ 满足 $P_Su=(N_S f)\circ W_D$。任意满足此式的种子 $u$ 都有

$$
        B_S^\circ(f,g)= B_S(u,g\circ W_D)                         \tag{9.1}
$$

对所有种子 $g$ 成立。若另有种子 $b$ 满足 $P_S b=P_S(g\circ W_D)$，则右端可以换成 $B_S(u,b)$。

设 $f$ 满足级 $S$ 的频率条件，则对任意 $j\in\mathbb R$ 和种子 $b$ 有

$$
 B_S(R_j u,b)=
       \sum_{h\mid D}\frac{1}{I(h)}
          B_{S/h}^{\circ}(R_j u,b).                               \tag{9.2}
$$

而且对每个 $h\mid S$，记 $T=S/h$，有

$$
 \begin{aligned}
 B_S(R_j u,R_j u)&\le B_S^\circ(f,f),\\
 B_T^\circ(R_j u,R_j u)&\le
           \mathbf1_{h\mid D}\,\mathfrak g(h)\, B_T(f,f).
 \end{aligned}                                                     \tag{9.3}
$$

第一式对任一种子 $f$ 成立。特别地，$T=S$ 时还可用 $B_S^\circ(f,f)$ 控制第二式左端。证明分以下几步。

### 9.2 陪集代表、迹与正交分解

若两个给定有界区域上的矩阵 $x,\gamma x$ 满足 $\Delta\ge1$，则 $\gamma=(\gamma x)x^{-1}$ 的各项有界，故只涉及有限多个 $\gamma\in\Gamma$。下文所有种子的折叠和在有界区域内局部有限。换元 $\gamma\mapsto\gamma^{-1}$ 给出复配对的共轭对称性。于是它在任一侧只取决于该侧的 $P_S$，相同的折叠可互相替换。还可按左水平整数平移分组，故 $\Pi f=\Pi g$ 蕴含所有 $P_S f=P_S g$。

设 $p$ 为素数，$p\nmid q$。选 $b_0,d_0\in\mathbb Z$ 使 $pd_0-qb_0=1$，并取

$$
 K_\infty=1,\qquad
 K_i=\begin{pmatrix}1&i+b_0\\q&qi+pd_0\end{pmatrix}
                 \quad(0\le i<p).
$$

对每个 $r\mid q$，这同一组矩阵是 $\Gamma_{pr}\backslash\Gamma_r$ 的全部代表。事实上 $A,B\in\Gamma_r$ 属于同一个形如 $\Gamma_{pr}K_i$ 的陪集，等价于 $AB^{-1}$ 左下角被 $p$ 整除，也即它们的底行在模 $p$ 后表示同一个射影点。所列底行给出 $(0:1)$ 和全部 $(1:i)$。

置

$$
        \operatorname{Tr}V(x)=\sum_i V(K_i x),\qquad
        L f(x)=\sum_i f(K_i^{-1}x)
$$

并将 $\infty$ 计入指标。分别用 $\Gamma_r=\bigsqcup_i\Gamma_{pr}K_i=\bigsqcup_i K_i^{-1}\Gamma_{pr}$，

$$
      \operatorname{Tr}P_{pr} f=P_r f=P_{pr}Lf,\qquad
      \operatorname{Tr}P_r f=(p+1)P_r f .
$$

在 $B_{pr}(Lf,g)$ 的第 $i$ 项令 $x=K_i y$，便有

$$
 B_{pr}(Lf,g)=B_r(f,g),\qquad B_{pr}(Lf,Lg)=(p+1)B_r(f,g).
$$

因此在 $pr$ 级的折叠上，$V\mapsto \operatorname{Tr}V/(p+1)$ 是到 $r$ 级未伸缩提升的正交投影。确实，该算子固定全部 $r$ 级折叠，且投影前后的差对每个 $Lf$ 正交。这些等式在半正定形式上即可使用。

令 $S=pq$。从 $C_{1,S}$ 的定义按 $p$ 是否整除所求和的除数配对，得到

$$
 N_{pq} f
 =\sum_{r\mid q}\mu(q/r)\frac{I(r)}{I(q)}
              \left(P_{pr} f-\frac{P_r f}{p+1}\right).
$$

同一组 $K_i$ 在所有 $r\mid q$ 上可用，所以 $\operatorname{Tr}N_{pq} f=0$。这说明初现折叠对每个真因子级的未伸缩提升都正交。对一般无平方因子 $S$，由第 8 节的恒等式和非负性，

$$
 B_S(f,g)=\sum_{T\mid S}\frac{I(T)}{I(S)}B_T^\circ(f,g),
       \qquad 0\le B_T^\circ(f,f)\le B_T(f,f).
$$

也可以从逐素数投影看此分解。对 $p\mid S$，把 $P_S f$ 投影到 $S/p$ 级得到 $P_{S/p}f/(p+1)$。更一般地，对 $r\mid S$ 的 $P_r f$，若 $p\nmid r$ 则此投影保持它不变，若 $p\mid r$ 则结果为 $P_{r/p} f/(p+1)$，因为同一组代表也适用于 $r/p\mid S/p$。再对另一个素数 $\ell\mid S/p$ 作投影，可用上面同时适用于各个低级的代表，结果为 $P_{S/(p\ell)}f/((p+1)(\ell+1))$。因而这些投影交换。对 $p\mid S/T$ 取投影，对 $p\mid T$ 取其正交补，乘积施于 $P_Sf$ 得 $I(T)N_T f/I(S)$。$N_T f$ 在 $S$ 级的平方范数带有提升倍数 $I(S)/I(T)$，这解释了分解中的系数只有一重 $I(T)/I(S)$。

由 $P_r f=P_{pr}Lf$ 反复提升级别，每个 $r\mid S$ 的 $P_r f$ 都等于某个种子在 $S$ 级的折叠。有限线性组合仍有这一性质。特别地可取种子 $a$ 使 $P_S a=N_S f$。于是 $B_S(a,g)=B_S^\circ(f,g)$。仅用 Cauchy 不等式即可得

$$
 B_S(a,a)^2=B_S^\circ(a,f)^2
       \le B_S^\circ(a,a)B_S^\circ(f,f)
       \le B_S(a,a)B_S^\circ(f,f).
$$

因此 $B_S(a,a)\le B_S^\circ(f,f)$，包括左端为零的情形。

### 9.3 换尖点矩阵与 Hecke 对应

换尖点矩阵的逆仍有同一形式。两个同型 $W_D$ 相乘属于 $\Gamma_S$，两个因子 $D,E$ 满足 $DE\mid S$ 时，$W_D W_E$ 是 $DE$ 型矩阵。以上结论直接相乘可见，例如同型相乘后分母为 $D$，四个分子均含 $D$，左下角还含 $S$。取 $E=1$ 时可取任意 $\Gamma_S$ 中的矩阵，所以 $W_D$ 共轭保持 $\Gamma_S$。它在折叠上的作用与代表的选取无关，且平方为恒等。若 $D\mid T\mid S$，同一矩阵也可用于 $T$ 级。由换元得

$$
 P_S(g\circ W_D)=(P_Sg)\circ W_D,\qquad
 B_S(a\circ W_D,g\circ W_D)=B_S(a,g).
$$

取 $u=a\circ W_D$ 即得 (9.1)，并由 第 9.2 节 的平方范数估计得到 (9.3) 第一式的 $j=0$ 情形。变换 $(v,w)\mapsto(v-jw,w)$ 保持体积及行列式，且与全部左作用交换，所以对每个权有 $\mathcal B_w(R_j f,R_j g)=\mathcal B_w(f,g)$。

现在回到 $S=pq$，记 $W=W_p$。置

$$
 D_p=\frac1{\sqrt p}\begin{pmatrix}p&0\\0&1\end{pmatrix},\qquad
 H_\infty=D_p,\qquad H_i=\frac1{\sqrt p}\begin{pmatrix}1&i\\0&p\end{pmatrix}
                       =D_p^{-1}n(i).
$$

有 $W=U D_p$，其中 $U=\left(\begin{smallmatrix}a&b\\qc&pd\end{smallmatrix}\right)\in\Gamma_q$。而

$$
 D_p K_i=\begin{pmatrix}p&b_0\\q&d_0\end{pmatrix}H_i
                         \quad(0\le i<p).
$$

故 $WK_i=U_i H_i$，所有 $U_i\in\Gamma_q$，包括 $i=\infty$。定义未作归一化的算子

$$
                       T_p f=\sum_i f\circ H_i^{-1}.
$$

对 $r\mid q$，在 $P_{pr}$ 下 $W,W^{-1}$ 的作用相同。结合 $P_{pr}Lf=P_r f$，

$$
 \operatorname{Tr}((P_r f)\circ W)
       =P_r((Lf)\circ W^{-1})=P_r(T_p f).
$$

末步用 $K_i^{-1}W^{-1}=H_i^{-1}U_i^{-1}$ 和 $U_i\in\Gamma_r$。再用 第 9.2 节 的伴随公式，

$$
 B_q(g,T_p f)=B_{pq}(Lg,(Lf)\circ W^{-1})=B_q(T_p g,f).
$$

中间等式使用了换尖点在折叠上是等距对合。特别地，$T_p$ 关于 $B_q$ 自伴，而且算子本身与 $q$ 无关。

### 9.4 单频配对的几何展开

为估计 $T_p$，先给出下一节还要用的复配对公式。设 $f,g$ 的水平频率分别是 $m,n$。把 $\mathscr P_q$ 中的矩阵按 $c=-\gamma_{21}$ 分组。记 $c=0$ 组为 $\mathscr D(f,g)$，此时矩阵恰为 $\pm n(\ell)$，故

$$
        \mathscr D(f,g)=\int f(x)\,
            \overline{\Pi g(x)+\Pi g(-x)}\,dx.
$$

对 $c\ne0$，置

$$
                    J_c=\begin{pmatrix}0&1/c\\-c&0\end{pmatrix}.
$$

则

$$
 \begin{aligned}
 \mathscr P_q(f,g)
   &=\mathscr D(f,g)+
     \sum_{\substack{0\ne c\in\mathbb Z\\q\mid c}}
       S(\operatorname{sgn}(c)m,\operatorname{sgn}(c)n;|c|)
                   \mathcal A_c(f,g),\\
 \mathcal A_c(f,g)&=\int\Pi f(x)\overline{\Pi g(J_c x)}\,dx .
 \end{aligned}                                                     \tag{9.4}
$$

为证此式，对每个单位 $u\bmod |c|$ 选出它与其逆元的代表 $u,\bar u$。固定 $c$ 的矩阵可唯一写为

$$
 \gamma=\begin{pmatrix}a&(1-ad)/c\\-c&d\end{pmatrix},
 \qquad d=u+c\ell,\quad a=\bar u-ck,\quad k,\ell\in\mathbb Z.
$$

这是因为 $ad\equiv1\bmod |c|$。由

$$
         \gamma n(\ell+u/c)=n(k-\bar u/c)J_c
$$

在第 $(k,\ell)$ 项令 $x=n(\ell+u/c)y$。对 $k,\ell$ 求和恰得 $\Pi f(n(u/c)y)$ 乘以 $\Pi g(n(-\bar u/c)J_c y)$ 的共轭。频率条件给出相位 $e((mu+n\bar u)/c)$，两个指标同号。再对 $u$ 求和即得 (9.4)。换元前只有有限个矩阵能使种子同时非零，因而上述积分与求和的交换不需截断极限。

若 $m\ne n$，则 $\mathscr D(f,g)=0$。事实上 $\pm n(\ell)$ 与 $n(t)$ 交换，同时将两个种子与 $n(t)$ 复合保持 $\mathscr D$。另一方面，$\mathscr D$ 在两侧只取决于周期和，因而同时平移会使它乘以 $e((m-n)t)$。选择该相位不为一的 $t$ 即可。若 $g$ 满足窗条件 $(s,A,N)$，一般也有

$$
                     |\mathscr D(f,g)|\le 2N\int |f|.
$$

设 $f,g$ 分别满足窗条件 $(r,A,M),(s,A,N)$，必要时扩大到相同的 $A$。在 $\mathcal A_c$ 的积分中 $J_c x$ 的底行为 $(-cv_1,-cw_1)$，所以

$$
       |c|\le |c|\Delta
            = |v_2(-cw_1)-w_2(-cv_1)|\le2 A^2rs
$$

是被积函数非零的必要条件。又有

$$
 |v_1|\le As/|c|,\qquad |v_2|,|w_2|\le Ar,\qquad
 |w_1-v_1w_2/v_2|=\Delta/v_2\le A^2/r.
$$

先对 $w_1$ 积分再取其余三个区间的长度，给出

$$
                       |\mathcal A_c(f,g)|\le
                         \frac{16 A^5 M N r s}{|c|}.
$$

使用完整 Kloosterman 和的 Weil 界

$$
                   |S(m,n;l)|\le \tau(l)\sqrt{(l,|m|,|n|)}\sqrt l .
$$

这里采用随附证明所引用的一般模数形式，它由本原奇素数幂和二的幂两种情形归并得到。下文只需左端频率 $m$ 非零。若 $t\mid q$、$(t,|m|)=1$，则

$$
 \begin{aligned}
 \sum_{\substack{0<|c|\le L\\ q\mid c}}
        \frac{\sqrt{(|c|,|m|)}}{\sqrt{|c|}}
 &\le 2\sum_{d\mid |m|}\sqrt d\!
             \sum_{1\le a\le L/(dt)}\frac1{\sqrt{adt}}\\
 &\le \frac{4\sqrt L}{t}\tau(|m|).
 \end{aligned}
$$

第一步用 $\sqrt{(|c|,|m|)}\le\sum_{d\mid (|c|,|m|)}\sqrt d$，且 $d,t$ 互素。故当 $L\ge 2A^2rs$，$Z_L\ge\max_{1\le l\le L}\tau(l)$ 时，

$$
 |\mathscr P_q(f,g)-\mathscr D(f,g)|
 \le16 A^5 M N r s\,Z_L\,\tau(|m|)\frac{4\sqrt L}{t}.
$$

若 $L<1$，相应非零模数和为空。这个估计对右端频率 $n$ 一致。

### 9.5 由矩估计得到 Hecke 界

把 $T_p$ 分成

$$
 \mathcal U_p f=\sum_{i=0}^{p-1} f\circ H_i^{-1},\qquad
 \mathcal V_p f=f\circ D_p^{-1},\qquad T_p=\mathcal U_p+\mathcal V_p .
$$

由于 $H_i^{-1}=n(-i)D_p$ 且 $D_p n(t)=n(pt)D_p$，将整数写作 $p\ell-i$ 可得

$$
 \begin{aligned}
 \Pi(\mathcal U_p f)(x)&=\Pi f(D_p x),\\
 \Pi(\mathcal V_p f)(x)&=\Pi_{1/p} f(D_p^{-1}x),\qquad
 \Pi_{1/p} f(y)=\sum_{\ell\in\mathbb Z} f(n(\ell/p)y)
                =\sum_{i=0}^{p-1}\Pi f(n(-i/p)y).
 \end{aligned}
$$

单频 $m$ 若 $p\nmid m$，最后一和为零。于是 $\Pi(T_p f)=\Pi(\mathcal U_p f)$。前者此时有频率 $pm$，窗尺度由 $r$ 变成 $r\sqrt p$，振幅不变。特别地，若 $p\nmid a$ 且 $f$ 满足级 $pa$ 的频率条件，则 $T_p f$ 满足级 $a$ 的频率条件。

令 $f_k=\mathcal U_p^k f$。由 $\mathcal V_p\mathcal U_p f=\sum_{i=0}^{p-1} f\circ n(-i)$，在任意正级 $q$ 的折叠下有

$$
        P_qT_p f_0=P_q f_1,\qquad
        P_qT_p f_k=P_q f_{k+1}+pP_q f_{k-1}\quad(k\ge1),
$$

其中第一式需要 $\Pi_{1/p} f=0$。这说明连续作用时只有往回一步才出现系数 $p$，且在 $k=0$ 不能往回走。

现在固定 $p\nmid q$，$f$ 满足级 $p$ 的频率条件。对任意 $\epsilon>0$，有只依赖于固定数据及 $\epsilon$ 的常数 $C$，使

$$
                |B_q(f,f_k)|\le C\left(p^{3/4+\epsilon}\right)^k
                         \qquad(k\ge0).
$$

把 $f$ 拆为原来的单频种子后，对每一对分别证即可。右侧种子作用 $\mathcal U_p^k$ 后的周期和等于原周期和与 $D_{p^k}$ 复合，尺度变成 $s\sqrt{p^k}$。在 第 9.4 节 末式取 $t=1$、$L=2A^2rs\sqrt{p^k}$，除数界给出 $Z_L\ll_{\epsilon,A,r,s}(p^k)^\epsilon$。上界的 $rs\sqrt{p^k}$ 与 $\sqrt L$ 合给 $(p^k)^{3/4}$。零模数项由 $2N\int|f|$ 控制，振幅 $N$ 与 $k$ 无关。

写 $a=p^{3/4+\epsilon}$，则 $p\le a^2$。由自伴性及上述两步递推，归纳得

$$
               |B_q(T_p^l f,f_k)|\le C(2a)^l a^k .
$$

事实上 $k\ge1$ 时，移过去的一个 $T_p$ 使右侧的 $a^k$ 变为 $a^{k+1}+p a^{k-1}\le2a^{k+1}$，$k=0$ 时只有第一项。定义

$$
              b_l=B_q(T_p^l f,T_p^l f)=B_q(T_p^{2l} f,f).
$$

则 $0\le b_l\le C(2a)^{2l}$，又由自伴性和 Cauchy 不等式有 $b_{l+1}^2\le b_l b_{l+2}$。若 $b_0=0$ 则 $b_1=0$。若 $b_1>(2a)^2 b_0>0$，则比值 $b_{l+1}/b_l$ 非减，迫使 $b_l\ge b_0(b_1/b_0)^l$，与上界矛盾。故 $b_1\le(2a)^2 b_0$。令 $\epsilon\downarrow0$，得到所需的界

$$
       \frac{B_q(T_p f,T_p f)}{(p+1)^2}
          \le \frac{4p^{3/2}}{(p+1)^2} B_q(f,f)
          \le\frac4{\sqrt p} B_q(f,f).
$$

矩估计中的常数 $C$ 在取极限前已经消去。此证明只用了上面的有限陪集运算、正性和完整和估计。

### 9.6 每降一个素因子的消去

设 $S=pq$。先取 $D=p$，$W=W_p$，并假设 $\Pi_{1/p} f=0$。对每个整数 $i$，

$$
       W^{-1}n(i/p)W=
       \begin{pmatrix}
        1+iqcd&i d^2\\
        -i q^2 c^2&1-iqcd
       \end{pmatrix}\in\Gamma_q,
 \qquad W=p^{-1/2}\begin{pmatrix}pa&b\\pqc&pd\end{pmatrix}.
$$

因此 $W\Gamma_q$ 在左乘 $n(1/p)$ 下不变。将 $\sum_{\gamma\in\Gamma_q} f(W\gamma x)$ 按此无限循环群的轨道分组，每组和为零。矩阵轨道无重复，在每个 $x$ 只有有限项非零，可逐组求和。于是 $P_q(f\circ W)=0$。同一论证对 $r\mid q$ 也成立，故

$$
        \operatorname{Tr}((P_{pr}f)\circ W)=P_r(f\circ W)=0.
$$

结合 第 9.2 节 对 $N_{pq}$ 的展开和 第 9.3 节 对 $P_r$ 的换尖点迹公式，得到

$$
 \operatorname{Tr}N_{pq} f=0,\qquad
 \operatorname{Tr}((N_{pq} f)\circ W_p)
           =-\frac1{p+1}N_q(T_p f).
$$

第二式的负号来自 $-P_r f/(p+1)$。这是降级中余下的唯一项。

回到一般的 $D\mid S$，设 $P_Su=(N_S f)\circ W_D$。

* 若 $p\nmid D$，则 $D\mid q$。在 $S$ 级先把 $u$ 与 $W_D^{-1}$ 复合，再取迹到 $q$ 级，得到 $P_q(u\circ W_D^{-1})=0$。因 $W_D$ 同时归一化 $\Gamma_q$，所以 $P_q u=0$，再向下取迹也一直为零。
* 若 $p\mid D$，写 $D=pE$。在 $S$ 级可用 $W_p W_E$ 代替 $W_D$。以 $u\circ W_E^{-1}$ 取迹，得到
$$
              P_q u=-\frac1{p+1}\bigl(N_q(T_p f)\bigr)\circ W_E.
$$
  此处 $W_E$ 也可用于 $q$ 级。将种子 $u$ 乘以 $-(p+1)$，就得到了同一问题在级 $q$、因子 $E$、第一项 $T_p f$ 上的形式。

对 $h\mid S$ 的每个素因子依次使用这两步，记 $T=S/h$。因 $S$ 无平方因子，第 9.5 节 保证已经处理的素数所引入的频率倍数不妨碍下一个素数的消去。若 $h\nmid D$ 则 $P_Tu=0$。若 $h\mid D$，按取迹的顺序写 $h=p_1\cdots p_l$，则

$$
       P_T u=\frac{\mu(h)}{I(h)}
          \bigl(N_T(T_{p_l}\cdots T_{p_1}f)\bigr)\circ W_{D/h}.
$$

先在级 $T$ 用 (9.3) 已证的第一式和 $B_T^\circ\le B_T$ 的对角不等式，再对最后一个、倒数第二个直至第一个 Hecke 算子用 第 9.5 节 的界。每次都是在同一最终级 $T$ 上估计，因为 $p_i\nmid T$。得到

$$
        B_T^\circ(u,u)\le B_T(u,u)
         \le\left(\prod_{p\mid h}\frac4{\sqrt p}\right)B_T(f,f).
$$

若 $P_Tu=0$，则左端也为零。由剪切不变性得 (9.3) 的第二式。将 $B_S$ 分解为各个 $B_T^\circ$ 后，$h\nmid D$ 的项由 Cauchy 不等式消失，即得 (9.2)。这就证明了定理 9.1。$\square$

为便于引用，对任一种子 $b$，以上结果给出

$$
 \begin{aligned}
 |B_S(R_j u,b)|&\le \sqrt{B_S^\circ(f,f)}\,\sqrt{B_S(b,b)},\\
 |B_S^\circ(R_j u,b)|&\le \sqrt{B_S^\circ(f,f)}\,\sqrt{B_S^\circ(b,b)},\\
 |B_T^\circ(R_j u,b)|&\le
  \mathbf1_{h\mid D}\sqrt{\mathfrak g(h) B_T(f,f)}\,\sqrt{B_T^\circ(b,b)} .
 \end{aligned}
$$

前两式无需频率条件。在最后一式中，若原级 $q$ 已经分解到 $S$ 再到 $T$，两次分解的外因子相乘为 $I(T)/I(q)$。把它均分给两边的平方根，第一侧根号下得到

$$
                 \frac{I(T)}{I(q)}\mathfrak g(h) B_T(f,f).
$$

最上层 $T=S=q$ 时可直接保留 $B_q^\circ(f,f)$。这里没有用到 $W_D$ 保持初现子空间的假设。

### 9.7 第二侧水平零频

零频要在第二次分解之前处理。设 $g$ 为水平频率零的种子，窗条件为 $(s,A,N)$。置

$$
              C_p' g=p^{-1}g\circ D_p^{-1}.
$$

由 第 9.5 节 的周期公式，$\Pi(C_p'g)=(\Pi g)\circ D_p^{-1}$，故它仍为零频，窗尺度变为 $s/\sqrt p$，振幅仍受 $N$ 控制。对于 $S=pq$，

$$
              P_q(C_p'g)=P_{pq}(C_p'g)+P_{pq}(g\circ W_p).
$$

为核对这个等式，在 $P_q=P_{pq}L$ 中分出 $K_\infty$。其余 $K_i=K_0 n(i)$ 满足

$$
      D_p^{-1}K_i^{-1}=n(-i/p)\,W',\qquad
      W'=D_p^{-1}K_0^{-1}=
        p^{-1/2}\begin{pmatrix}pd_0&-b_0\\-pq&p\end{pmatrix}.
$$

$W'$ 是 $p$ 型换尖点矩阵。零频使 $g\circ n(-i/p)$ 与 $g$ 有相同的周期和，因而有相同的 $P_{pq}$。换尖点后仍相同，故每个有限指标贡献 $p^{-1}P_{pq}(g\circ W_p)$。若 $P_q v=0$，由 第 9.2 节 的伴随公式遂得

$$
            B_{pq}(v,g\circ W_p)=-B_{pq}(v,C_p'g).
$$

现在设 $P_Su=(N_S f)\circ W_D$。对 $p\mid D$，用 $W_{D/p}W_p$ 代替 $W_D$，写 $v=u\circ W_p^{-1}$。此时 第 9.6 节 的第一种消去给出 $P_{S/p}v=0$，所以

$$
             B_S(u,g)=B_S(v,g\circ W_p^{-1})=-B_S(v,C_p'g).
$$

每次仍保留 $S$ 级，只减少换尖点因子。反复作用，结合 (9.1)，得到一个零频种子 $z$，窗条件为 $(s/\sqrt D,A,N)$，且

$$
                         |B_S(u,g)|=|B_S^\circ(f,z)|.
$$

若 $f$ 为满足级 $S$ 频率条件的单频种子之和，各项有共同的 $r,A$，频率与振幅分别记作 $m,M_m$，则对 $L\ge 2A^2rs/\sqrt D$ 有

$$
      |B_S(u,g)|\le
       \frac{\tau(S)}{S}\,16A^5N r\,\frac{s}{\sqrt D}\,
       2\bigl(1+\log(1+L)\bigr)\sum_m M_m\tau(|m|).
 \tag{9.5}
$$

事实上，展开 $B_S^\circ$ 的除数 $d\mid S$ 的系数绝对值为 $I(d)/I(S)\le d/S$。每个 $B_d$ 的零模数项由不同水平频率的正交性消失。其余项在 (9.4) 中化成 Ramanujan 和，绝对值至多 $(|m|,|c|)$。此界也可按素数幂直接核对，模 $p^a$ 时其值为 $p^a\mathbf1_{p^a\mid m}-p^{a-1}\mathbf1_{p^{a-1}\mid m}$，再用互素乘法性。由 $(d,|m|)=1$，

$$
  \sum_{\substack{0<|c|\le L\\d\mid c}}\frac{(|m|,|c|)}{|c|}
  \le 2\sum_{a\mid |m|}a\sum_{1\le l\le L/(ad)}\frac1{adl}
  \le \frac{2\tau(|m|)}d\bigl(1+\log(1+L)\bigr).
$$

结合 $\mathcal A_c$ 的体积界后对 $d$ 求和即得 (9.5)。

后文还要将 $u$ 换成 $R_j u$，其中 $j=\pm1$。若前窗每项的周期和在非零处满足

$$
       r\le v_2\le2r,\qquad 0\le w_2\le r/100,\qquad
                       1\le\Delta\le 1+v_2/r ,
$$

则剪切后各项的窗条件可取 $(r,A,M_m)$，其中 $A\ge3$。确实，$r\le v_2-jw_2\le2r$ 及 $0\le w_2\le r/100$ 保证 $r/3\le v_2\le 3r$。$R_j$ 与平移和左作用交换，所以水平频率不变，且 $P_S(R_j u)=(N_S(R_j f))\circ W_D$。因此 (9.5) 也控制 $|B_S(R_j u,g)|$。

### 9.8 第一侧的单级界与平均界

对定理 7.1 的数据，令 $q=q_1q_2$，$Y=r^2$。以下估计同时适用于后文分离变量得到的每一项。令 $F_q$ 为下列形式的种子

$$
 F_q=\sum_{(f,q)=1}\operatorname{note}_{-f}A_f,\qquad
 \operatorname{note}_m A(x)=
 \mathbf1_{\{v_2>0,\ 0\le\xi(x)<1\}}\,e(m\xi(x)) A(x).
$$

其中 $f$ 是第 7 节的正整数频率。$A_f$ 为可测振幅，在全部 $n(t)$ 的左作用下不变，满足 第 9.7 节 末段的前窗限制，且 $|A_f|\le b|\omega_f|/r$，$b\ge1$ 缓增。固定分离项以后，$A_f$ 与 $q$ 无关。记 $\mathfrak m=\sum_f|\omega_f|,\ \mathfrak e=\sum_f|\omega_f|^2$。我们有

$$
 \boxed{\displaystyle
 B_T(F_q,F_q)\ll_{\rm s}
       \mathfrak e+\mathfrak m^2\frac{\sqrt Y}{T}
                    \qquad(T\mid q),}                             \tag{9.6}
$$

以及

$$
 \boxed{\displaystyle
 \sum_{(q_1,q_2)\in\mathcal Q} B_q^\circ(F_q,F_q)
          \ll_{\rm s} Q\mathfrak e\left(1+\frac{Y}{Q^2}\right).}     \tag{9.7}
$$

$\ll_{\rm s}$ 表示允许乘以缓增量。单级界只用各振幅的统一上界，平均界还用到了随 $q$ 变化的条件仅为 $(f,q)=1$。

先说明条带截断的作用。$\xi(n(t)x)=\xi(x)+t$，故每个 $\operatorname{note}_m A$ 的周期和恰为 $e(m\xi)A$。在条带 $v_2>0,\ 0\le\xi<1$ 上，固定 $(v_2,w_2,\Delta)$ 后顶行有界，且整数平移只留恒等项，负号矩阵也不能留在条带内。因而对两个条带种子 $a,b$，$\mathscr D(a,b)=\int a\bar b$，不同频率正交。若各项的周期窗条件为 $(r,A,M_m)$，则

$$
     \int\left|\sum_m \operatorname{note}_m A_m\right|^2
       \le16 A^5 r^2\sum_m M_m^2 .
$$

这是因为固定单频后，$|v_1|,|v_2|,|w_2|\le Ar$ 且 $|w_1-v_1w_2/v_2|\le A^2/r$。取 $A=200$、$M_{-f}=b|\omega_f|/r$，这给出 (9.6) 的对角项。对其余项用 第 9.4 节 末式，级取 $T$，$t=T$，$L=2\cdot200^2Y$。因 $T\mid q$，每个左频率都与 $T$ 互素。对两边的频率求绝对和，$r^2$ 抵消振幅中的 $1/r^2$，$\sqrt L\ll\sqrt Y$，即得 (9.6)。

为证 (9.7)，先令

$$
     F^{[d]}=\mu(d)\sum_{d\mid f}\operatorname{note}_{-f}A_f,
       \qquad F_q=\sum_{d\mid q}F^{[d]}.
$$

这里求和只遍历给定的频率集。令 $\mathcal D$ 为所有实际出现的 $q$ 的除数之并，$\mathcal J$ 为各个不同的乘积 $q$ 所组成的集合。半正定性和 Cauchy 不等式给出

$$
       B_q^\circ(F_q,F_q)\le
        \tau(q)\sum_{d\in\mathcal D}B_q^\circ(F^{[d]},F^{[d]}).
$$

将限制 $d\mid q$ 扩大到 $d\in\mathcal D$ 用了各项非负。每个 $q$ 至多有 $\tau(q)$ 个有序分解。至此只需对固定的 $F^{[d]}$ 估计在 $\mathcal J$ 上的和。

具体说明如何应用定理 8.1。对条带上具有上述支集限制的任一种子 $F$，按整数

$$
                  i=\left\lfloor4096 A^2\frac{v_2}{r\sqrt\Delta}\right\rfloor
$$

分片。有 $4096\le i\le4096 A^3$。取 $r_i=ri/(4096 A^2)$，则

$$
 1\le\frac{v_2}{r_i\sqrt\Delta}\le1+1/4096,\qquad
                 -A^2\le w_2/v_2\le A^2.
$$

由 (8.3) 每片的轨道尺度至多 $2A^2 r_i^2\le2A^4Y$。对各片用 (8.1)，再以 Cauchy 不等式合并，损失至多 $(4096 A^3+1)^2$。此处 $A=200$ 固定。由 (7.3) 以及 $U\ge1/2,\ B\ge1/8$，$r=C/s\le4X^3$，所以在 (8.1) 中可把大参数取为 $\lfloor X^{100}\rfloor$，再令其中的固定小指数逐步趋于零，所有代价仍为缓增量。这里与第 7 节一样，对每个固定小指数先满足其阈值，随后沿序列作对角选择。

若 $\mathcal J$ 非空，令 $R=\max(1,Q)$，则 $Q\le R\le4Q$。把 $\mathcal J\subseteq[Q,4Q]$ 分在 $[R,2R]$ 和 $(2R,4R]$ 上，(8.1) 的基础级取一，得

$$
       \sum_{q\in\mathcal J} B_q^\circ(F^{[d]},F^{[d]})
       \ll_{\rm s}(Q+Y/Q)\int|F^{[d]}|^2.
$$

最后，频率正交性给出

$$
 \sum_{d\in\mathcal D}\int |F^{[d]}|^2
      \le16\cdot200^5 b^2
           \sum_{d\in\mathcal D}\sum_{d\mid f}|\omega_f|^2
      \le16\cdot200^5 b^2\sum_f \tau(f)|\omega_f|^2
      \ll_{\rm s}\mathfrak e.
$$

连同前面的两个除数函数损失即得 (9.7)。由此在完全未降级的部分可用 (9.7)，其余部分可把 (9.6) 代入 (9.3)。例如 $S\mid q,\ T=S/h$ 时，第一侧带两次分解系数的平方范数至多为一个缓增量乘以

$$
           \frac1{\sqrt h}\left(
             \frac{T}{q}\mathfrak e+
                        \frac{\sqrt Y}{q}\mathfrak m^2\right).
$$

这里用了 $I(T)/I(q)\le T/q$ 和 $4^{\omega(h)}=\tau(h)^2$。这两种上界分别保留了对原级求平均的好处和降级时 $h^{-1/2}$ 的节省。

**证明索引**　以下结点在 `AdjacentPair.Projective` 及其子命名空间中。`BatchOrbitAction.lean` 的 `Reps.trace`、`Reps.old`、`Pivot.hecke_trace`、`hecke_adj` 给出代表、迹和自伴性。`BatchOrbitPeriod.lean` 的 `natural_trace`、`natural_pivot`、`AtCusp.next`、`Cycle.descend`、`SmallMoments.bound`、`group_tone` 给出逐素数消去、矩估计及 (9.4)。`BatchOrbitOrthogonal.lean` 的 `pairing_orthogonal`、`kl_weil`、`shell_off` 和 `Packet.full` 给出正交性、完整和界及单级估计。`BatchOrbitChorus.lean` 的 `shell_growth`、`modes_cycle`、`Pivot.aim`、`AtCusp.shear_constant`、`AtCusp.single_bound`、`AtCusp.top_bound`、`AtCusp.all_bound` 与 `BatchOrbitBillingScale.lean` 的 `AtCusp.restrict_form` 完成 (9.1)–(9.5)。`BatchOrbitSlant.lean` 的 `Uniform.broad_folded`、`BatchFrontInput.lean` 的 `head_packet` 和 `BatchFrontSingle.lean` 的 `head_full`、`head_average` 给出 (9.6) 与 (9.7)。

<a id="sec-10"></a>

## 10. 由两扇实矩阵窗还原模数和

现在证明定理 7.1。以下统一用 $\ll_{\rm s}$ 表示右边可乘一个缓增量。定义 (7.3) 中的 $r,s$ 满足 $rs=C$、$r^2=Y$ 和 $s^2=UB$。可将给定的 $A$ 增大到至少 $32$，这只扩大需要证明的范围。若集合 $\mathcal Q$ 为空，或 $\mathfrak m=0$，结论显然。其余情形 $Y\ge1$。

### 10.1 对零行列式的约定

若 $E_1,E_2\le2J$，先把 $D=0$ 加回 (7.4) 的内和，这样两行才有完整的光滑窗。由 $(q_1,q_2)=1$，$D=0$ 意味着 $(i_1,i_2)=t(q_1,q_2)$。又
$2T_i/q_i\le2J/V\le1/4$，所以只需补原点。

对 $(f,q)=1$，由 Ramanujan 和的界，

$$
 \sum_{l\le64C,\ q\mid l}\frac{|S(f,0;l)|}{l}
 \le\frac1q\sum_{a\le64C/q}\frac{(a,f)}a
 \ll_{\rm s}\frac1q.
$$

末步按 $f$ 的因子分组后用调和和。因 $\#\mathcal Q\le4Q$，求和 $m$ 和 $f$ 后，总花费 $\ll_{\rm s}\mathfrak m U$，已含于 (7.5)。若某个 $E_i>2J$，则不补原点，该情形在第 10.5 节单独处理。

### 10.2 几何相位与体积

沿用第 9 节的 $\xi(x)=v_1/v_2$，$x=(v,w)$，$\Delta=\det x$。先固定左、右频率 $f,n$。取

$$
 J_c=\begin{pmatrix}0&1/c\\-c&0\end{pmatrix},
 \qquad y=J_c x,\qquad
 u=v_2/r,\quad t=w_2/r,\quad
 v'=-cv_1/s,\quad w'=-cw_1/s .
$$

暂限 $c\ne0$。在两个底行的第一坐标都非零处，直接代入有

$$
 \begin{aligned}
 \lambda&=\frac{u w'-t v'}{\Delta}=\frac{c}{rs},\\
 f\xi(x)-n\xi(y)
   &=-\frac{f}{r^2}\frac{v'}{u\lambda}
     -\frac{n}{s^2}\frac{u}{v'\lambda}.
 \end{aligned}
 \tag{10.1}
$$

取左窗
$1\le u\le2,\ 0\le t\le1/100,\ 1\le\Delta\le1+u$。
右窗要求 $1\le\Delta\le3$，再乘 $\eta(v')\zeta(w')$。其中 $\eta,\zeta$ 是固定的非负光滑函数，$\eta$ 支于 $[1,2]$ 且积分为一，$\zeta\le1$ 支于 $[1/16,200]$，在 $[1/8,194]$ 上等于一。

左窗的底行斜率不超过 $1/100$，右窗的底行斜率至少为 $1/32$，故 (9.4) 的对角项为零。两窗相交时 $u w'-t v'>0$，只有正 $c$ 可能贡献。又 $\lambda\in[1/4,64]$ 时，
$w'=(\lambda\Delta+t v')/u\in[1/8,194]$，所以在所需支集上可以去掉 $\zeta$。

为抵消 (10.1) 的相位，令

$$
 \mathcal H(\Delta,u,t,v',w',a,b)=
 \psi(\lambda)\,e\!\left(\frac{a v'}{u\lambda}
                            +\frac{b u}{v'\lambda}\right),
 \qquad a=f/r^2,\quad b=n/s^2.
 \tag{10.2}
$$

若 (9.4) 的矩阵积分中乘入这个因子和两个归一化常数 $100/r,1/s$，则剩余的积分可直接计算。先固定 $v_2,w_2,v_1$，积分 $w_1$。因为 $1\le v_1w_2-v_2w_1\le1+u$，长度正好为 $u/v_2=1/r$。再对 $w_2$、$v_2$ 积分，区间长度是 $r/100$ 和 $r$。最后对 $v_1$ 积分，$\eta(-cv_1/s)$ 给出 $s/c$。所以结果恰好是

$$
 \frac{100}{rs}\frac1r\frac r{100}\,r\,\frac sc
                \,\psi(c/(rs))=\frac{\psi(c/C)}{c}.
 \tag{10.3}
$$

这一步同时解释了模数权 $1/c$ 和两个频率尺度 $Y,UB$ 的来源。

### 10.3 可以重复使用的有限插值

还须使 (10.2) 分成左、右两个函数，且左函数对不同的 $q_1,q_2$ 共同。以下给出所用的有限插值原则。

**引理 10.1**　设一个实变量的范围为 $[-R,R]$，$R$ 缓增。若函数在扩大一单位的区间上直至阶数 $k\to\infty$ 的各阶导数绝对值受缓增量控制，则给定常数 $D_*>0$，存在与函数无关的采样点 $t_\alpha$ 和可测权 $\lambda_\alpha(x)$，使

$$
 \sup_{|x|\le R}\left|f(x)-\sum_\alpha\lambda_\alpha(x)f(t_\alpha)\right|
 \le X^{-D_*}.
 \tag{10.4}
$$

样点数和权的上界都是缓增量。对固定个数的变量可以逐坐标应用，所需的是各坐标单独的导数界。

**证明**　把区间分成长度 $1/T$ 的小格。每格以线性缩放后的 $j/(k'+1)$，$0\le j\le k'$ 为节点，取 Lagrange 基函数，格外置零。取 $k'\le k$ 趋于无穷但增长足够慢，使这些基函数的总绝对值上界和所有仅由 $k'$ 决定的常数都缓增。这里用的是对角选择。对每个固定阶数，固定常数最终被 $X^{1/n}$ 控住，依次放大阈值后升阶即可。以格左端的 $k'-1$ 次 Taylor 多项式作比较，插值对多项式精确，故误差至多为缓增量乘 $T^{-k'}$。取 $T=X^{(D_*+2)/k'}$ 便足够。格数为 $O(1+RT)$。多个坐标依次相减，误差乘上前面各坐标的总绝对权，预先多取两次幂的精度即可。$\square$

同一个论证允许逐个固定阶的导数常数不同。只要每个固定阶的上界都缓增，就能先选一个趋于无穷的共同较低阶数，再开始插值。后文两次截频有先后次序，需分别做这一步。

在 (10.2) 中将所有倒数在远离所需支集的区域光滑延拓。例如 $\lambda^{-1}$ 只须在 $[1/4,64]$ 正确。$|f/r^2|\le1$，而 $|D|\le8JV/E$ 及 $m\le2U$ 给出
$|mD/(d_0s^2)|\le16$。故在固定盒上可以对 $(u,t,a)$ 作 (10.4)，得到

$$
 \mathcal H=\sum_\alpha F_\alpha(u,t,a)
                 G_\alpha(\Delta,v',w',b)+O(X^{-D_*}).
 \tag{10.5}
$$

$F_\alpha$ 是三项插值权的乘积，$G_\alpha$ 是将前三个被插值的参数换为节点后的核。$\psi$ 只在 $G_\alpha$ 中出现。因而左边所用的函数及采样规则对所有级共同，右边所需的光滑性也保留了。

### 10.4 配对的精确方向

用 $\operatorname{note}_n g$ 表示 $e(n\xi(x))g(x)$ 限制在 $v_2>0,\ 0\le\xi(x)<1$ 上的函数。未限制前的振幅只依赖面积和底行，故水平周期化后正好恢复原函数。把 (10.5) 的两半乘入上面的窗，记

$$
 \begin{aligned}
 L_{\alpha,f}(x)
   &=\operatorname{note}_f\!
     \left[\frac{100}{r}\mathbf1_{\text{左窗}}
                     F_\alpha(u,t,f/Y)\right](x),\\
 R_{\alpha,n}(y)
   &=\operatorname{note}_n\!
     \left[\mathbf1_{1\le\Delta\le3}\,
       \overline{\eta(v')\zeta(w')G_\alpha(\Delta,v',w',n/s^2)/s}
     \right](y).
 \end{aligned}
$$

这里 $\operatorname{note}$ 的方括号内表示相应变量的函数。右窗内取共轭，是因为 $\mathscr P_q$ 对第二个变量共轭线性。由 (9.4)、(10.1)–(10.5) 得到
$\mathcal K_q(f,n)=\sum_\alpha\mathscr P_q(L_{\alpha,f},R_{\alpha,n})$
至任意指定的负幂精度。具体地，每个 $c$ 的误差至多为 $19200\|\eta\|_\infty X^{-D_*}$，支集迫使 $|c|\le2\cdot200^2 C$。上界来自取 $|S(f,n;c)|\le|c|$，再对两窗绝对值积分。因 $C\le X^3$，即使把所有 $m,i_1,i_2,q_1,q_2$ 都计入，仍只有固定次幂损失。原权按 $\mathfrak m$ 求绝对和，故可以把全部误差限制在 $\mathfrak m U$ 以内。

为便于下一节在右边作有限变换，取整个表达式的共轭。固定 $\alpha$ 后，定义

$$
 \begin{aligned}
 F_q&=\sum_{(f,q)=1}\overline{\omega_f L_{\alpha,f}},\\
 G_q&=\sum_m a_m\sum_{i_1,i_2}^{*}
     w_1(i_1/T_1)w_2(i_2/T_2)\,
             \overline{R_{\alpha,mD/d_0}} .
 \end{aligned}
 \tag{10.6}
$$

星号要求 $d_0\mid D$，并按第 10.1 节的约定决定是否包含原点。于是要估计的量为
$\sum_{(q_1,q_2)\in\mathcal Q}|\mathscr P_q(F_q,G_q)|$，最后再对缓增个 $\alpha$ 求和。左边的水平频率是 $-f$，均非零且与 $q$ 互素。右边的相位为 $e(-mD\,\xi/d_0)$，它的系数是 $a_m w_1 w_2$。处理复配对时可对每个 $q$ 乘一个单位复数把实部变成模长，后续二次型界不变。

### 10.5 一条坐标轴被迫为零

若 $E_1>2J$，则 $i_1=0$，$i_2\ne0$。由 $(d_0,q_1)=1$ 知 $d_0\mid i_2$。交换下标同理。故两种情形中非零行数都不超过 $4J/d_0$。若两轴都被迫为零则没有项。连同 $m$，总条数不超过

$$
 8UJ/d_0=8N E/J .
$$

合并相同的非零频率 $mD/d_0$ 时，给定该频率，$m$ 是它的正因子，固定 $m$ 后坐标唯一。因此合并只花除数函数，系数的平方和 $\ll_{\rm s}NE/J$。

右侧的平方尺度满足 $s^2/Q=(M/V)(J/E)(E/e)^2/d\le A/2$，用到了 $E\le e$ 和 $E>2J$。先用第 9.8 节的条带正交性估计右侧的原始平方积分。条带体积的 $s^2$ 与右窗振幅中的 $1/s^2$ 相消。再把支集切到允许的斜率和底行长度小区间，逐片用 (8.2)，得到 $B_q(G_q,G_q)\ll_{\rm s}NE/J$。切片的细节见第 11.5 节。对左边使用第 9 节的单级界及 Cauchy 不等式，得

$$
 |\mathscr P_q(F_q,G_q)|
 \ll_{\rm s}
 \sqrt{N\frac E J\left(\mathfrak e+\mathfrak m^2\frac{\sqrt Y}Q\right)}
 \le\sqrt N\left(\sqrt{\mathfrak e\mathcal L}
                         +\mathfrak m\sqrt{\mathcal O}\right)
$$

其中最后一个不等式针对中间的根式。因 $\#\mathcal Q\le4Q$，这完全符合 (7.5)。余下设 $E_1,E_2\le2J$。

<a id="sec-11"></a>

## 11. 行列式的两次有限变换

这一节把右侧化为一组可以在变动的级上共用系数的短 Fourier 和。需要说明三件事。第一，换尖点的矩阵可以因中心而异。第二，换元后新相位中恰好消去了游动的级因子。第三，光滑窗对游动级的依赖可以留在求和外面。三者共同保证第 12 节可以先合并同余相位再用大筛。

### 11.1 先沿一行作变换

用第 8 节的复原式把 $q$ 级配对分解到各初现级 $S\mid q$ 上。记

$$
 r_1=q_1/a,\qquad r_2=q_2/b,\qquad S=r_1r_2,
 \qquad a\mid q_1,\quad b\mid q_2 .
$$

该项的系数是 $I(S)/I(q)=1/I(ab)\le1/(ab)$，其中 $I(d)=\prod_{p\mid d}(p+1)$。可设 $a\ge b$。若不然，同时交换两列并把 $(i_1,i_2)$ 改为 $(-i_2,-i_1)$，相应地对调并反转两个窗。行列式 $D$ 保持不变，参数条件、(7.5) 右端和左侧种子也都不变。将两种方向各估计一次即可。

令 $n=D/d_0$，$T=T_1$，以及

$$
 \tau_0=\frac{q_2 E_2}{q_1 E_1},\qquad
 \nu_0=\frac{V}{q_1 E_1}.
$$

方程 $i_1q_2-i_2q_1=d_0n$ 等价于
$i_1\equiv d_0\bar q_2 n\bmod q_1$ 和
$i_2/T_2=\tau_0(i_1/T)-\nu_0(n/B)$。
把第二个窗延拓为零，按 $n$ 合并的权就等于

$$
 \begin{aligned}
 &\frac T{q_1}\sum_{k\bmod q_1}
          W\!\left(\frac{kT}{q_1},\frac nB\right)
                         e_{q_1}(k d_0\bar q_2 n),\\
 &W(z,x)=\frac1T\sum_{|i|\le2T}
       w_1(i/T)w_2(\tau_0 i/T-\nu_0 x)e(-iz/T).
 \end{aligned}
 \tag{11.1}
$$

这是模 $q_1$ 的有限特征正交式。此处 $1/2\le\tau_0\le2$，$1/2\le\nu_0\le1$，$T\ge1/2$，所以 $W$ 在 $|x|>16$ 时为零，固定阶的导数一致缓增。

取居中代表 $-q_1/2<k\le q_1/2$。令 $W_1\ge2$ 是稍后选定的缓增量。只保留
$|k|\le q_1W_1/(2T)$。对原和作 $n_1$ 次差分，如同 (6.11) 后的截断，舍去部分每个 $n$ 的代价为
$\ll_{n_1} T\,C_{n_1}(A)(2/W_1)^{n_1}$，其中固定阶的 $C_{n_1}$ 至多为 $A$ 的固定次多项式。取 $n_1\le\sqrt{\log X}$ 趋于无穷且足够慢，令 $W_1=2X^{1800/n_1}$。此时 $n_1\le W_1$，若有舍去的 $k$，则 $T>W_1$。因此差分后扩大的求和长度仍为 $O(T)$。如需更小误差，可在选参时增大常数 $1800$。由于 $q_1/T\le2H$，非零保留频率满足 $0<|k|\le H W_1$。最后选 $Z\ge W_1$，由 $p\mid q_1\Rightarrow p>ZH$，可知每个这样的 $k$ 均与 $q_1$ 互素。

### 11.2 在有理中心附近局部化

固定第 10 节的一个采样项，将 $W$ 和右窗中其余的光滑因子合并。对固定 $k,m,\Delta$ 和底行，所得函数写作 $F(x)$，其中 $x=n/B$。此处 $n=D/d_0$，故上一节的右频率为 $mn$。具体地，

$$
 F(x)=W(kT/q_1,x)\eta(v')\zeta(w')G_\alpha(\Delta,v',w',(m/U)x).
$$

$1/s$ 与条带、面积示性函数另取在外。$|x|\le16$ 时最后一个参数的绝对值至多 $32$，故第 10 节可统一在这个较大的固定盒上取光滑延拓。函数 $F$ 在 $[-16,16]$ 以外为零，参数还包括 $kT/q_1$ 和 $m/U$。这里 (10.2) 的第二频率参数是 $mn/s^2=(m/U)x$。因 (10.6) 已取共轭，水平和正是

$$
 \mathcal A(y)=\sum_n F(n/B)e(-ny),\qquad
 y=m\xi-\frac{a_0}{q_1},\qquad
 a_0=k d_0\bar q_2\bmod q_1 .
 \tag{11.2}
$$

取光滑递增函数 $\chi_0$，在 $t\le-3/4$ 时为零，在 $t\ge-1/4$ 时为一。设 $\chi(t)=\chi_0(t)-\chi_0(t-1)$，则 $\sum_{j\in\mathbb Z}\chi(t-j)=1$，且 $\chi$ 在 $[-1/4,1/4]$ 上为一，在 $|t|\ge3/4$ 时为零。置 $L_*=\min(B,4W_1)$，定义

$$
 \mathcal A_0(z)=
       \frac1B\chi(z/L_*)\sum_n F(n/B)e(-nz/B).
$$

以 $B\sum_{t\in\mathbb Z}\mathcal A_0(B(y-t))$ 替换 (11.2)。当 $L_*=B$ 时由上述单位分解精确成立。当 $L_*<B$ 且 $B\|y\|_{\mathbb R/\mathbb Z}\le W_1$ 时，最近的一项系数为一，其余为零。在其余位置，$n_1$ 次差分给出
$\ll_{n_1}(1+B+n_1)C'_{n_1}W_1^{-n_1}$ 的误差。因此只需处理

$$
 \xi_0=\frac{tq_1+a_0}{m q_1}\pmod 1,\qquad
 \left|s^2(\xi-\xi_0)\right|\le4W_1 .
 \tag{11.3}
$$

这里 $B(y-t)=(m/U)s^2(\xi-\xi_0)$。每个中心的窗按整数平移周期化，中心本身在模一中只取一次。这一步连同 (11.1) 提出的公因子是
$BT/(q_1s)\le B/(Hs)$。

### 11.3 约分及换尖点

先取 $k\ne0$。因为 $(a_0,q_1)=1$，约分只能来自 $m$。记

$$
 b_0=(tq_1+a_0,m),\quad l=m/b_0,\quad q_*=q_1,\quad
 n_*=q_* l,\quad c=(l,r_2),\quad D_1=r_2/c,\quad z_0=bc .
$$

严格地说，中心为 $r'/n_*$，其中 $(r',n_*)=1$ 且 $b_0 r'\equiv a_0\bmod q_*$。反过来，每个满足这两个条件的剩余类给出唯一的 $t\bmod m$，因为 $t=(b_0r'-a_0)/q_*$。当 $k=0$ 时，改用

$$
 q_*=1,\qquad \xi_0=t/m,\qquad
 b_0=(t,m),\quad l=m/b_0,\quad n_*=l,\quad
 c=(l,S),\quad D_1=S/c,\quad z_0=1.
$$

此时所有约分后的单位分子都允许。两种情形都有
$D_1\mid S,\ S\mid D_1n_*,\ (D_1,n_*)=1$。
这是 $S$ 无平方因子的直接后果。

对每个单位分子 $r'$ 取 $d'\equiv(D_1r')^{-1}\bmod n_*$，并令 $L=\sqrt{D_1}n_*$。矩阵

$$
 \begin{aligned}
 \mathcal W_{r'}
 &=n(r'/n_*)\begin{pmatrix}0&-1/L\\L&0\end{pmatrix}n(d'/n_*)\\
 &=\frac1{\sqrt{D_1}}
  \begin{pmatrix}
   D_1r'&(D_1r'd'-1)/n_*\\ D_1n_*&D_1d'
  \end{pmatrix}
 \end{aligned}
 \tag{11.4}
$$

是第 9 节中 $W_{D_1}$ 的一个代表。式中 $n(t)$ 为上三角幺幂矩阵。对固定的 $c$，所有这些矩阵都代表同一个换尖点作用。把右窗的整数平移并入折叠，便可以在每个中心分别使用 (11.4)。两个代表的差异由 $\Gamma_0(S)$ 中的矩阵给出，逐个左乘只重排折叠求和。这样先抵消平移 $r'/n_*$，余下中间反演和新的平移 $d'/n_*$。左边只须进行**一次**共同的 $W_{D_1}$ 作用，正交分解仍可用第 9 节的结论。

具体地，令 $h_{r'}$ 表示中心 $r'/n_*$ 对应的单个局部窗，暂不乘水平条带的示性函数。条带内的中心贡献为 $\mathbf1_{0\le\xi<1}\Pi h_{r'}$，它与 $h_{r'}$ 的周期和相同，故把它换为 $h_{r'}$ 不改变任意除数级的折叠。固定 $S,D_1$，选共同的种子 $u$ 满足 $P_Su=(N_SF_q)\circ W_{D_1}$。由 $N_SF_q$ 的左 $\Gamma_S$ 不变性，对每个 $r'$ 都有 $P_Su=(N_SF_q)\circ\mathcal W_{r'}$。逐项用 (9.1) 即得

$$
 B_S^\circ(F_q,h_{r'})=B_S(u,h_{r'}\circ\mathcal W_{r'}).
$$

将分子同余乘 $D_1d'$，在 $k\ne0$ 的情形用 $D_1z_0=q_2$，得到

$$
 \boxed{\qquad (d',q_*l)=1,\qquad
       k d_0 d'\equiv b_0 z_0 \pmod{q_*}.\qquad}
 \tag{11.5}
$$

反向乘逆元即可恢复 $r'$，所以 (11.5) 无遗漏也无重数。$k=0$ 时模一的同余自动成立。关键在于右端的 $z_0=bc$ 中已经没有 $D_1$。固定 $q_1,b,c$ 后，变动 $q_2$ 时，新的同余不再改变。

### 11.4 反演后的两个坐标片

把 $b_0$ 分到二进段 $J_0\le b_0<2J_0$ 内，$1\le J_0\le2U$。记

$$
 P_0=
 \begin{cases}
 q_1^2 V/(E_2bcB),& k\ne0,\\
 S/(cB),& k=0,
 \end{cases}
 \quad K=\frac{UP_0}{J_0^2},\quad r_0=\sqrt K,\quad
 \theta=\frac{\sqrt{D_1}\,q_* l}{r_0s}.
 \tag{11.6}
$$

于是 $P_0\le q_*^2D_1/B\le2P_0$，而
$\theta=(lJ_0/U)\sqrt{q_*^2 D_1/(BP_0)}$。
$1/2\le lJ_0/U\le2$，故 $1/4\le|\theta|\le4$。这里也允许把 $\theta$ 改号，以计入中心元 $-1$ 对两列同时翻转的作用。

反演后若第一列的底行坐标接近零，直接使用水平坐标会产生奇性。设反演后自变量在列剪切前的底行为 $(u_0,v_0)$。当 $u_0v_0\ge0$ 取 $\epsilon=1$，否则取 $\epsilon=-1$。在右侧变换两列，把第一列改为第一列加 $\epsilon$ 倍第二列。若新第一坐标为负则同时翻转两列，以保证其为正。该坐标的绝对值是 $|u_0|+|v_0|$，因面积非零，必为正。两个片在边界上的归属也由这个约定确定。相应地，对配对两边都使用第 9 节的 $R_\epsilon$，它保持面积、体积与配对。翻号只作用于右侧种子。因 $-1\in\Gamma_S$，它不改变折叠，正负两部分各计一次。每个剪切片上的单窗还可以换成其水平周期和在基本条带上的限制，这就给出下文 (11.8) 所展开的周期和。

以 $(r_0u,r_0v)$ 表示新底行，$z=K(\xi+d'/n_*)$ 表示平移后的新水平坐标乘以 $K$。直接乘 (11.4) 的中间矩阵，并用面积恢复另一列上端，得到原右窗中的两个底行坐标和中心偏移

$$
 \begin{aligned}
 v'&=\theta\bigl[z(u-\epsilon v)+\epsilon\Delta/u\bigr],\\
 w'&=\theta(zv-\Delta/u),\\
 \delta'&=-\frac{u-\epsilon v}{\theta v'} .
 \end{aligned}
 \tag{11.7}
$$

其中 $\delta'$ 是反演前的 $s^2(\xi-\xi_0)$。在支集上
$|u-\epsilon v|+|v|=u$，$1\le\Delta\le3$，$1\le v'\le2$，$1/16\le w'\le200$，$|\delta'|\le4W_1$。由

$$
 v'v-w'(u-\epsilon v)=\theta\Delta,\qquad
 v'+\epsilon w'=\theta z u
$$

得 $u\ge1/(200R)$、$|z|\le40400R^2$，其中 $R=4$。再由第三式得 $|u-\epsilon v|\le8W_1|\theta|$，代回第一条恒等式即有 $u\le1700W_1R$。故可用共同半径
$A_0=50000W_1R^2$，使 $1/A_0\le u\le A_0,\ |v|,|z|\le A_0$。两片的条件在新坐标中分别是 $0\le v\le u$（$\epsilon=1$）和 $-u<v<0$（$\epsilon=-1$）。将这些条件和 $1\le\Delta\le3,\ 1/A_0\le u\le A_0,\ |v|\le A_0$ 的示性函数提到窗外。它们均与 $z$ 无关。$|z|\le A_0$ 是光滑窗本身的支集结论，无须另加截断。这样对每个固定阶数，剩余光滑函数的导数只损失缓增量。

### 11.5 宽支集的切片

说明如何把定理 8.1 用到上面的窗。设一个已限制在基本水平条带的函数 $g$ 支于

$$
 1\le\Delta\le B_0,\qquad
 r_0/B_0\le v_2\le r_0 B_0,\qquad |w_2|\le r_0 B_0 ,
$$

$B_0\ge1$ 缓增。写 $y=v_2/(r_0\sqrt\Delta)$，则
$B_0^{-2}\le y\le B_0$ 且 $|w_2/v_2|\le B_0^2$。按
$i=\lfloor4096 B_0^2 y\rfloor$ 切片，$4096\le i\le4096 B_0^3$。第 $i$ 片的长度参数取 $r_i=r_0 i/(4096 B_0^2)$，则

$$
 1\le\frac{v_2}{r_i\sqrt\Delta}\le1+\frac1{4096},\qquad
 r_i^2(2B_0^2)\le2 B_0^4 r_0^2 .
$$

这正是 (8.3) 的范围。把各片用正二次型的 Cauchy 不等式合并，代价至多是片数的平方。对面积参数取 $2B_0^4 r_0^2$ 即可。这里 $r_0^2$ 是 $Y$、$s^2$ 或 $K$，均有固定次幂上界。可在定理 8.1 中把环境上界换成 $\lfloor X^{100}\rfloor$，再沿序列取趋于零而下降充分慢的指数，使其损失仍是缓增量。原始条带上的不同整数水平频率正交，因而原始平方积分可以直接按系数平方和估计。

### 11.6 最后一次水平展开

令 $F_0(z)$ 为将 (11.7) 代入 $\mathcal A_0((m/U)\delta')$ 后的局部光滑函数，暂不写其余变量。这里 $1/v'$ 在 $[1,2]$ 外取光滑延拓，$1/\theta$ 在 $|\theta|<1/4$ 延拓，$1/u$ 在 $u<1/A_0$ 延拓。对 (11.10) 可以统一在 $[-A_0-2,A_0+2]^7$ 作插值，覆盖 (11.8) 所需的 $|z|\le A_0+1$。固定阶导数的上界只增加 $A_0$ 的固定次幂及缓增因子。要展开的是 $\sum_{t\in\mathbb Z}F_0(K(y+t))$，$y=\xi+d'/n_*$。取整数网格 $Q_g=\lceil X^{2200}\rceil$。保留 $|i|\le KW_2$ 的频率，$W_2$ 是第二个缓增截断。所用的系数为

$$
 \frac1{Q_g}
 \sum_{|t|\le(A_0+1)Q_g/K}
             F_0(Kt/Q_g)e(-ti/Q_g).
 \tag{11.8}
$$

在 $Q_g$ 的网格点上，取全部居中频率就是精确的有限反演。一般的 $y$ 与某个网格点相差至多 $1/Q_g$，先把这点偏移移入 $F_0$，然后在低频处还原。设至 $n_2$ 阶导数的共同上界为 $D_2$。用差分估计高频，用均值定理比较低频，误差上界为常数乘

$$
 \begin{aligned}
 &\left(2(A_0+1)Q_g/K+2n_2+1\right)D_2 W_2^{-n_2}\\
 &+\frac{2KW_2+1}{Q_g}
     \left(2(A_0+1)Q_g/K+1\right)
     \frac{D_2(K+2\pi K W_2)}{Q_g}.
 \end{aligned}
 \tag{11.9}
$$

由 (7.3)、(11.6)，非空块上 $X^{-10}\le K\le X^{10}$。先用 $n_1,W_1$ 保证第 11.1 和 11.2 节的误差足够小，例如令 $(2/W_1)^{n_1}\le X^{-1800}$，并令这些阶数所需的常数缓增。再为新窗选趋于无穷、足够缓慢的 $n_2$，使 $D_2$ 缓增，取 $W_2$ 满足 $W_2^{-n_2}\le X^{-4500}$ 且仍缓增。此时 $2KW_2<Q_g$，(11.9) 小于 $X^{-1800}$ 的一半。两次选阶须分开，因为第二次求导的常数含有第一次选定的窗宽。

现在对下列七个变量同时用引理 10.1，逐坐标精度取 $X^{-2200}$，

$$
 \frac{kT}{q_1},\quad \frac mU,\quad \frac{lJ_0}{U},\quad
 \Delta,\quad u,\quad v,\quad z .
 \tag{11.10}
$$

$k=0$ 时第一变量恒为零。第七个变量也要插值。它使 (11.8) 变成作用于共同的一维插值基函数的变换。对这样的基函数 $\lambda_\alpha$，将 (11.8) 乘 $K$ 后，系数上界为
$(2A_0+3)\sup|\lambda_\alpha|$。因此巨大的网格点数被归一化因子消去了。先对**光滑的原窗**完成 (11.9) 的估计，之后才在低频系数内作插值，故不要求分格后的基函数光滑。剩余误差由
$(2KW_2+1)(2A_0+3)X^{-2200+o(1)}/K$
控制。

固定每个插值项，前三个变量的权只依赖 $k,b_0,l$ 和已经固定的尺度，后三个几何变量给出共同的底行和面积窗。随 $q_2$ 变化的因子 $\sqrt{q_*^2 D_1/(B P_0)}$ 与原来的 $\psi,w_1,w_2$ 留在节点函数值中，作为每个级自己的有界外系数。这就保留了对 $q_2$ 求平均时需要的共同系数。新相位 $e(iy)=e(i\xi)e_{q_* l}(i d')$ 与所有中心相加，给出

$$
 \mathcal D_i(q_*,l,k,b_0)
 =\sum_{\substack{d'\bmod q_*l\\(d',q_*l)=1\\
                 k d_0d'\equiv b_0 z_0\bmod q_*}}
                       e_{q_*l}(i d').
 \tag{11.11}
$$

归一化 $K^{-1}$ 来自 (11.8)。若将新底行种子按 $1/\sqrt K$ 归一化，外乘的系数便至多为

$$
 \frac{B}{H\sqrt{UBK}} .
 \tag{11.12}
$$

第 12 节把 $i\ne0$ 的能量一起估计，第 13 节另算 $i=0$。这里 $k=0$ 和 $i=0$ 是两次不同变换的零频，二者必须分开处理。

<a id="sec-12"></a>

## 12. 约分中心的能量和级平均

### 12.1 非零水平频率的系数

沿用第 7 节及第 11 节的记号。本节只处理新水平指标 $i\ne0$。第一层指标 $k$ 可以为零，必须分开计费。我们先对同一段内的全部约分因子 $b_0$ 求和，再估计系数平方和。这样，在 $k\ne0$ 时可以利用 $b_0\overline k$ 的剩余类分布。

在 $E_1,E_2\le2J$ 的情形下，固定 $a\mid q_1,\ b\mid q_2,\ b\le a$，令 $S=(q_1/a)(q_2/b)$。先考虑 $k\ne0$。此时 $c\mid q_2/b$，令 $D_1=q_2/(bc)$。第 11 节中作为逆元的 $d'$ 以下改记为 $r$。本节 $d'$ 表示基础级，$T$ 表示降级后的整数级。对 $h\mid D_1$ 记

$$
 \begin{aligned}
 q_*&=q_1,\qquad z_0=bc,\qquad d'=(q_1/a)c,\qquad
     w=D_1/h,\qquad T=S/h=d'w,\\
 I&=\frac V{E_2bch},\qquad I\le w\le2I,\qquad
 P_0=\frac{q_1^2 V}{E_2bcB},\qquad K=\frac{U P_0}{J_0^2}.
 \end{aligned}
 \tag{12.1}
$$

若 $k=0$，则 $c\mid S$，改取 $q_*=z_0=1$、$D_1=S/c$、$P_0=S/(cB)$，$K=UP_0/J_0^2$，只在 $S$ 级估计，记 $h=1$。两种情况下 $J_0$ 都固定在 $1\le J_0\le2U$，$b_0$ 遍历 $[J_0,2J_0)$ 中与 $q_*$ 互素的整数。原变量 $m=b_0l$ 满足 $U\le m\le2U$，故 $U/(2J_0)\le l\le2U/J_0$。约分后的分母为 $n_*=q_* l$。在 $k\ne0$ 时，$q_*^2D_1/B$ 落在 $[P_0,2P_0]$ 中。采用 (12.1) 的公共尺度使 $K$ 在 $w$ 变化时固定。

写 $e_n(t)=e(t/n)$。式 (11.11) 的 $\mathcal D_i(q_*,l,k,b_0)$ 可以写成下面的通式，

$$
 \mathcal D(q_*,l,u,v,i)
  =\sum_{\substack{r\bmod q_*l\\(r,q_*l)=1\\ur\equiv v\bmod q_*}}e_{q_*l}(ir),
 \qquad u=kd_0,\quad v=b_0z_0 .
 \tag{12.2}
$$

当 $q_*=1$ 时同余条件自动成立。$k\ne0$ 时 $(d_0z_0,q_*)=1$，且 $(k,q_*)=1$，因为保留的 $k$ 在 $|k|\le H Z$ 内，而 $q_1$ 的所有素因子都大于 $HZ$。这里 $Z$ 是定理 7.1 中的缓增量。按 (11.5) 的推导，先在同余式中乘以 $q_2=D_1bc$，再约去与 $q_1$ 互素的 $D_1$，即把 $D_1 k d_0\overline{q_2}\,r\equiv b_0$ 化成 (12.2) 的形式。于是模 $q_*$ 的条件与游动的 $w$ 无关。

还需施加 $c\mid l,\ (l/c,D_1)=1$。为免和降级除数 $h$ 混淆，把展开此互素条件的除数记为 $\lambda$。固定一项分离后的权，对每个正整数 $\lambda$ 定义

$$
 \begin{aligned}
 V_\lambda(i)
 &=\sum_{b_0}
   \sum_{\substack{U/(2J_0)\le l\le2U/J_0\\ c\lambda\mid l}}
        \ \sum_{k\in\mathscr K}
      \alpha(b_0,l,k)\,\mathcal D(q_*,l,kd_0,b_0z_0,i),\\
 z_\lambda(i)&=\frac{B}{H\sqrt{UBK}}\,V_\lambda(i).
 \end{aligned}
 \tag{12.3}
$$

这里 $\mathscr K$ 或为截取后的非零指标集，或为 $\{0\}$。$\alpha$ 包含 $a_{b_0l}$，在 $b_0l$ 不合要求时置零。其余依赖 $b_0,l,k$ 的权来自 (11.10) 中前三个变量 $kT_1/q_1,\ b_0l/U,\ lJ_0/U$ 的分离，其中 $T_1=J/E_1$，零指标分支把第一个变量取为零。这些权的上界为缓增量，除去该量可设 $|\alpha|\le1$。重要的是，固定分离指标后，$\alpha$ 对所有 $i$ 和所有游动级共同。只含 $i$ 与空间坐标的权留在种子中，只依赖游动级的采样值也在 (12.3) 之外保留。以下将这些一致的缓增损耗都记为 $X^{o(1)}$。

设 $\mathscr I$ 为保留的非零水平频率集。取缓增量 $\Omega=\max(1,W_1,W_2)$，则 $|i|\le K\Omega$、$|k|\le H\Omega$。我们证明

$$
 \begin{aligned}
 \mathcal D_0
 &=\frac1c\min\left(H,\
       \left(\frac1{J_0}+\frac{q_1}{P_0}\right)
       \left(1+\frac{J_0 H}{q_1}\right)\right)\qquad(k\ne0),\\
 \sum_{i\in\mathscr I}|z_\lambda(i)|^2
 &\le X^{o(1)}\frac{N}{\lambda}
 \begin{cases}
     \mathcal D_0,&k\ne0,\\
     1/(cH),&k=0 .
 \end{cases}
 \end{aligned}
 \tag{12.4}
$$

其中 $N=UB/H$。第二行按整个分支取值。特别地，$k=0$ 时 (12.3) 外面的 $H^{-1}$ 仍是原行展开给出的因子。

### 12.2 约分与整周期正交

先化简 (12.2)。对 $q_*>1$，$u,v$ 都是模 $q_*$ 的单位。把 $(r,l)=1$ 用 Möbius 函数展开，出现的除数记为 $u_0$。若 $(u_0,q_*)>1$，没有合格的 $r$。其余项代入 $r=u_0r'$，令 $w_1=l/u_0$，则 $r'$ 在模 $q_*w_1$ 下遍历一个模 $q_*$ 的类。把 $r'$ 写成这个类的代表加 $q_* j$，$0\le j<w_1$，求和得到

$$
 \mathcal D(q_*,l,u,v,i)=
 \sum_{\substack{u_0\mid l,\ (u_0,q_*)=1\\ w_1=l/u_0,\ w_1\mid i}}
      \mu(u_0) w_1\, e_{q_*}\left(\frac i{w_1}v\overline{uu_0}\right).
 \tag{12.5}
$$

对 $q_*=1$，末因子解作 $1$，所得即 Ramanujan 和的除数展开。这个计算允许 $l$ 与 $q_*$ 有公共素因子。

固定 $i\ne0$，记 $\mathcal A_i$ 为 (12.3)、(12.5) 所许的 $(l,u_0)$。对每个 $w_1\mid |i|$，能选的 $u_0$ 至多有 $2U/(J_0w_1)$ 个。故

$$
 \sum_{(l,u_0)\in\mathcal A_i}w_1\le
                  \frac{2U}{J_0}\tau(|i|).
$$

写

$$
 L_{l,u_0}(j)=\sum_{b_0,k}\alpha(b_0,l,k)
              e_{q_*}\big(j b_0 z_0\overline{k d_0 u_0}\big),
$$

当 $q_*=1$ 时仍将相位取为 $1$。用 $w_1$ 作权应用柯西不等式，再换序并令 $j=i/w_1$，得到

$$
 \sum_{i\in\mathscr I}|V_\lambda(i)|^2
 \le X^{o(1)}\frac U{J_0}
 \sum_{\substack{U/(2J_0)\le l\le2U/J_0\\c\lambda\mid l}}
 \sum_{\substack{u_0\mid l\\(u_0,q_*)=1}}
    w_1\sum_{0<|j|\le K\Omega/w_1}|L_{l,u_0}(j)|^2 .
 \tag{12.6}
$$

所有用到的整数的大小都有固定幂上界。例如 $q_i\le2X,\ U\le X,\ B\ge1/8$，故 $K\le X^{10}$ 对充分大的 $X$ 成立，$|i|,l,b_0|k|$ 均至多为 $X^{100}$。因此非零整数的除数个数可一致地记作 $X^{o(1)}$。在 (12.6) 中，外层 $l$ 有至多 $2U/(J_0c\lambda)$ 个，$u_0$ 的个数至多为 $\tau(l)$。这里没有多出的常数 $1$，因为 $l$ 是正的 $c\lambda$ 倍数。

先用平凡界。$k\ne0$ 时有 $O(J_0H\Omega)$ 对 $(b_0,k)$。因 $j=0$ 已排除，(12.6) 中乘了 $w_1$ 的内和至多为 $O(K\Omega(J_0H\Omega)^2)$。$k=0$ 时改为 $O(K\Omega J_0^2)$。代入 (12.6) 后得到

$$
 \sum_{i\in\mathscr I}|V_\lambda(i)|^2
 \le X^{o(1)}\frac{U^2K}{c\lambda}
          \begin{cases}H^2,&k\ne0,\\1,&k=0.\end{cases}
$$

乘以 $B/(UH^2K)$ 就是 (12.4) 中非零分支的第一界和零分支的整个结论。即使 $K$ 小于 $1$，只要保留 $j\ne0$，上述计数也有效。

再设 $k\ne0$。在固定的 $l,u_0$ 下，两个相位的系数模 $q_1$ 相同，当且仅当 $b_0 k'\equiv b'_0 k\bmod q_1$。设这类碰撞的有序对数为 $\mathcal N$。交叉配对为 $(b_0,k')$ 与 $(b'_0,k)$。先选第一对，至多有 $O(J_0H\Omega)$ 种，给出一个非零整数 $b_0 k'$。与它同余且绝对值至多 $2J_0 H\Omega$ 的整数至多有 $1+4J_0 H\Omega/q_1$ 个。第二个乘积也非零，给定它后，正因子 $b'_0$ 的选择至多是除数个数，$k$ 的符号也已确定。因此

$$
 \mathcal N\le X^{o(1)}J_0H\left(1+\frac{J_0H}{q_1}\right).
 \tag{12.7}
$$

此处只用了算术相位的同余关系。权 $\alpha$ 可以是任意共同的有界复数，不需要分成 $b_0$ 的函数与 $k$ 的函数的乘积。

在一个完整周期内，展开平方并用加法特征正交，得到 $\sum_{j\bmod q_1}|L_{l,u_0}(j)|^2\le q_1\mathcal N$。任一剩余类在 $|j|\le K\Omega/w_1$ 中出现至多 $1+2K\Omega/(q_1 w_1)$ 次。因此

$$
 \begin{aligned}
 w_1\sum_{0<|j|\le K\Omega/w_1}|L_{l,u_0}(j)|^2
 &\le (2K\Omega+q_1w_1)\mathcal N\\
 &\le X^{o(1)}
   \left(K+\frac{Uq_1}{J_0}\right)
      J_0H\left(1+\frac{J_0H}{q_1}\right).
 \end{aligned}
 \tag{12.8}
$$

将此界代回 (12.6)，用 $K=UP_0/J_0^2$ 化简，得到

$$
 \sum_{i\in\mathscr I}|V_\lambda(i)|^2
 \le X^{o(1)}\frac{U^2 K H}{c\lambda}
    \left(\frac1{J_0}+\frac{q_1}{P_0}\right)
    \left(1+\frac{J_0H}{q_1}\right).
$$

恢复 (12.3) 的归一化后便得 (12.4)。式 (12.7) 同时对 $b_0$ 和 $k$ 配对，是取得 $1/J_0$ 这一项的关键。

### 12.3 两个不同的权重上界

沿用第 10 节的记号，$\ll_{\rm s}$ 允许右边乘一个缓增量。以下两个不含额外缓增量的界将分别用于大筛的常数项和长度项，

$$
       \mathcal D_0\le6Ab,\qquad
       \frac{\mathcal D_0}{J_0^2}\le6\sqrt b
                 \qquad(k\ne0).
 \tag{12.9}
$$

由 $V\le q_1E_1,\ E_1\le2J$ 得 $H/q_1\le2$。又 $U=M/e\le AV/e\le A q_1$，因为 $E_1\mid e$。从 $de\ge E_1E_2$ 可得 $BE_2=JVE_2/(de)\le Jq_1$。故

$$
 \frac{q_1}{cP_0}=\frac{BE_2 b}{q_1V}\le\frac bH,\qquad
 \mathcal D_0\le
      3+\frac bH\left(1+J_0\frac H{q_1}\right).
$$

这里常数 $3$ 控制 $1/(cJ_0)+H/(cq_1)$。由 $J_0\le2U,\ H\ge1$，右端至多为 $3+b(1+2A)\le6Ab$。若 $H\le\sqrt b$，用 $\mathcal D_0\le H/c$ 即得第二式。若 $H>\sqrt b$，用 $b/H<\sqrt b$ 和 $1+J_0 H/q_1\le1+2J_0\le3J_0^2$，仍得第二式。后面需要的 $\sqrt b$ 正是从这里产生的。

### 12.4 把共同系数放回各级的种子

固定第 11 节的一个斜率及一段 $J_0$。将完成 (11.10) 插值后的右侧种子中只含 $i\ne0$ 的部分记为 $g_{q_2}$，包含公共外因子 $B/(H\sqrt{UB})$。若实际外因子的模更小，其比值并入下文的采样系数。对于 $k\ne0$ 取 (12.1) 中的 $D_1$，对于 $k=0$ 取 $D_1=S/c$。展开互素条件，

$$
 \mathbf1_{c\mid l}\mathbf1_{(l/c,D_1)=1}
       =\sum_{\lambda\mid D_1}\mu(\lambda)\mathbf1_{c\lambda\mid l}.
$$

左边在 $c\nmid l$ 时解作零。这里 $\lambda$ 是另一重除数，和 $h$ 可以有公因子。沿用 (11.12) 的归一化，分离后种子的精确线性组合为

$$
 \begin{aligned}
 g_{q_2}&=\sum_{\lambda\mid D_1}\mu(\lambda)
                  \sum_{\theta\in\Theta}\sigma_{\theta,q_2} f_{\theta,\lambda},\\
 f_{\theta,\lambda}(x)
   &=\mathbf1_{0\le\xi(x)<1}\frac1{\sqrt K}
         \sum_{i\in\mathscr I} z_{\theta,\lambda}(i)
            A_{\theta,i}(\Delta,v_2,w_2)e(i\xi(x)).
 \end{aligned}
 \tag{12.10}
$$

这里 $x=(v,w)$ 表示两列组成的实矩阵，$\xi=v_1/v_2$。本式中的列向量 $w$ 与级参数 $w$ 由所在位置区分。$z_{\theta,\lambda}$ 是 (12.3) 对分离指标 $\theta$ 给出的系数。分离的七个坐标中，三个进入 $\alpha$，三个为 $\Delta,v_2/\sqrt K,w_2/\sqrt K$，最后一个作水平频率展开。后四者给出 $A_{\theta,i}$，水平展开的归一化 $1/K$ 已分成 (12.3) 和 (12.10) 中的两个 $K^{-1/2}$。$\Theta$ 的大小、$|\sigma_{\theta,q_2}|$ 和 $|A_{\theta,i}|$ 都以缓增量为界。这里 $f_{\theta,\lambda}$ 对每个 $\lambda$ 都按 (12.3) 定义，即使 $\lambda\nmid D_1$ 也有定义。在 $k\ne0$ 的分支，由第 11 节的分离，固定 $q_1,a,b,c,h,J_0$ 后，各级可以有不同的 $\sigma_{\theta,q_2}$，而 $f_{\theta,\lambda}$ 在 $w$ 变化时完全相同。特别是原来的 $m$ 的系数和允许的 $m$ 集合是共同的。$k=0$ 时只对固定的一个 $q_2$ 使用此构造，此时 $K$ 可以随 $S$ 改变。

由窗的支集条件，某个缓增量 $R\ge1$ 使所有这些函数都支撑在

$$
 1\le\Delta\le R,\qquad
 \sqrt K/R\le v_2\le R\sqrt K,\qquad |w_2|\le R\sqrt K,
 \qquad 0\le \xi<1 .
$$

此处及下文的 $R$ 可以统一扩大。换元 $(v_1,w_1)\mapsto(\xi,\Delta)$ 的雅可比绝对值为一，因为 $v_1=\xi v_2$、$w_1=\xi w_2-\Delta/v_2$。对 $\xi$ 积分使不同的 $i$ 两两正交，其余三个坐标的体积至多为 $2R^3K$。故

$$
 \int |f_{\theta,\lambda}|^2\,dx\ll_{\rm s}
       \sum_i |z_{\theta,\lambda}(i)|^2.
$$

这一步消掉了 (12.10) 中 $1/\sqrt K$ 的平方。由第 11.5 节，在这里取 $r_0=\sqrt K,\ B_0=R$，可切成缓增个满足 (8.3) 的片，每一片的轨道尺度至多 $2R^4K$。对切片和用正二次型的柯西不等式，仅增加一个段数因子。因此 (8.1)、(8.2) 均可用于上述公共种子，尺度项可按 $K$ 计并容许缓增损耗。为核对一致性，可在定理 8.1 中取外部整数参数 $\lfloor X^{100}\rfloor$。$2R^4K$ 和后面的平均长度都不超过它，按第 11.5 节沿序列缓慢减小精度指数，损失仍为 $X^{o(1)}$。

下面说明掩码与级平均的交换次序。对某一批级，令 $\mathscr B_{q_2}$ 分别为要用的非负二次型，例如 $B_{d'w}^\circ$。由 (12.10)、柯西不等式和
$\mathscr B_{q_2}(\zeta f,\zeta f)=|\zeta|^2\mathscr B_{q_2}(f,f)$，逐级有

$$
 \mathscr B_{q_2}(g_{q_2},g_{q_2})
 \ll_{\rm s}\sum_{\theta\in\Theta}\sum_{\lambda\mid D_1}
                     \mathscr B_{q_2}(f_{\theta,\lambda},f_{\theta,\lambda}).
$$

这里付出 $\tau(D_1)|\Theta|$ 及采样系数上界的平方。各项非负，可把 $\lambda\mid D_1$ 放宽成 $1\le\lambda\le X^{100}$。若对任意满足上述支集条件的共同种子 $f$ 有 $\sum_{q_2}\mathscr B_{q_2}(f,f)\ll_{\rm s} C_*\int|f|^2$，则固定 $\theta,\lambda$ 后先求级的和，再用 (12.4) 与 $\sum_{\lambda\le X^{100}}\lambda^{-1}\ll\log X$，得到

$$
 \sum_{q_2}\mathscr B_{q_2}(g_{q_2},g_{q_2})
 \ll_{\rm s} C_* N
 \begin{cases}
       \mathcal D_0,& k\ne0,\\
       1/(cH),& k=0 .
 \end{cases}
 \tag{12.11}
$$

零指标分支只在单个 $q_2$ 上使用此式。这里出现两次不同的正交。$i$ 的正交用于单个种子的未折叠平方积分，而模 $q_1$ 的正交已经用于 (12.8)。前者控制应用级平均时的未折叠范数，后者给出 (12.9) 的指数。

### 12.5 初现级平均与单级估计

在 $k\ne0$ 的分支中，仍固定 $q_1,a,b,c,h,J_0$，让 $q_2$ 在允许的集合中变化。每个 $w$ 只能恢复一个 $q_2=bchw$。因 $S$ 无平方因子，$(d',w)=1$。若此组非空，$1/2\le I\le X$。令 $I_+=\max(1,I)$，则所有 $w$ 仍落在 $[I_+,2I_+]$ 内。由 (8.1)，对 (12.11) 中的 $\mathscr B_{q_2}=B_{d'w}^\circ$ 可取

$$
 C_*\ll_{\rm s} I_++\frac K{d'I_+}.
$$

另一方面，$B_{d'w}^\circ(f,f)\le B_{d'w}(f,f)$，在每一级用 (8.2) 再相加，因 $w\ge I$ 且个数至多 $2I$，可取 $C_*\ll_{\rm s}I+K/d'$。当 $I\ge1$ 时，平均界在长度项上多省一个 $I$。当 $1/2\le I<1$ 时，用单级界就够了。取这两个完整上界的较小者，统一得到 $C_*\ll_{\rm s} I(1+K/(d'I\max(1,I)))$。

初现投影的相对权为 $I(T)/I(q_1q_2)$，这里 $I(\cdot)$ 表示第 9 节的群指数 $I(n)=\prod_{p\mid n}(p+1)$。由 $T=q_1q_2/(abh)$ 和无平方因子性，它等于 $1/I(abh)\le1/(abh)$。因此 (12.11) 给出

$$
 \begin{aligned}
 \sum_w\frac{B_{d'w}^\circ(g_{q_2},g_{q_2})}{abh}
 &\ll_{\rm s} N I\,\gamma,\\
 \gamma&=\frac{\mathcal D_0}{abh}
             \left(1+\frac{K}{d'I\max(1,I)}\right).
 \end{aligned}
 \tag{12.12}
$$

求和只包含合格的 $w$，不要求填满该区间。以下在实数运算中保留原来的 $I$，即使 $I<1$ 也不舍去它。

### 12.6 化简权 $\gamma$ 与第一层零指标

由 (12.1) 可直接消去 $a,h,E_2$，

$$
 \frac K{abh\,d'I}=\frac U B\frac{q_1}{bcJ_0^2}.
$$

又 $q_1\le2V/E_1,\ E=E_1E_2$，且 $G=UE/B$。对分母 $\max(1,I)$ 分别用 $I$、$1$ 作下界，有

$$
 \frac U B\frac{q_1}{bc\max(1,I)}
 \le \min\left(\frac U B\frac{q_1E_2h}{V},
                      \frac U B\frac{q_1}{bc}\right)
 \le 2G\min(h,V/b).
$$

故 (12.9) 的第一式和第二式依次用于 $\gamma$ 的两项，得到

$$
 \boxed{\displaystyle
 \gamma\le\frac{6A}{ah}+12G\sqrt b\,\min(h,V/b).}
 \tag{12.13}
$$

第一种汇总对所有 $(a,b,h)$ 使用 $\gamma/(bh)$。第二种仅在 $(a,b,h)\ne(1,1,1)$ 时使用 $\gamma/\sqrt h$。由于 $b\le a$，第二种情形必有 $a>1$ 或 $h>1$，因而 $ah\ge\rho$。利用 $\min(h,V/b)\le h$ 以及 $b\min(h,V/b)^2\le Vh$，得

$$
 \begin{aligned}
 \frac{\gamma}{bh}&\le 12A(1+G),\\
 \frac{\gamma}{\sqrt h}&\le
     12A\left(\frac1\rho+G\sqrt V\right)
       \quad\text{若 }(a,b,h)\ne(1,1,1).
 \end{aligned}
 \tag{12.14}
$$

对 $k=0$，固定 $q_2$ 和 $c\mid S$，不再分解 $S$。此时 $K=US/(cBJ_0^2)$。用 (8.2) 在 $S$ 级估计，(12.11) 给出

$$
 \frac{B_S(g_{q_2},g_{q_2})}{ab}\ll_{\rm s}N\gamma_0,\qquad
 \gamma_0=\frac1{Habc}\left(1+\frac KS\right)
          \le\frac1a+G .
 \tag{12.15}
$$

最后一步用了 $H,b,c,J_0\ge1,\ U/B\le G$。于是 $\gamma_0/b\le1+G$，而 $(a,b)\ne(1,1)$ 时 $a\ge\rho$，从而 $\gamma_0\le1/\rho+G\sqrt V$。这与 (12.14) 取 $h=1$ 所需的两种界一致。至此所有 $i\ne0$ 的右侧平方估计均已得到。式 (12.12) 留下的 $I=V/(E_2bch)$ 应在下一节对 $b,c,h$ 求和时一同使用。

**证明索引**　(12.5) 对应 `WalkDualInput.lean` 中的 `Dual.expansion`。(12.6) 至 (12.8) 及两种能量估计见 `BatchWalkDualPeriod.lean` 中的 `Dual.indexed`、`Dual.fine`、`dual_energy` 与 `dual_energy_trivial`。共同系数与互素条件见 `BatchOrbitStageScale.lean` 的 `Rack.actual_common` 和 `Rack.common_scaled`。种子平方和及变级估计见 `BatchOrbitChorus.lean` 的 `Loom.Fine.aggregate`，以及 `BatchOrbitRackEnergy.lean` 的 `Rack.Access.energy`、`mask_squares`、`Rack.Access.aggregate`、`Rig.Ready.average` 和 `Rig.Ready.single`。权重化简对应 `Stage.Slice.discount`、`Stage.Slice.discount_sq`、`Stage.Part.charge` 与 `Stage.Aligned.resting`。

<a id="sec-13"></a>

## 13. 两侧合并与原定理的证明

### 13.1 新水平频率为零

先处理 (11.11) 中的 $i=0$。这一步在换尖点后、第二次按初现级分解之前进行。令 $H_*=H$ 表示 $k\ne0$ 的情形，$H_*=1$ 表示 $k=0$ 的情形。固定 $J_0$ 和 $c$，相应的 $k$ 有 $\ll_{\rm s}H_*$ 个，$b_0$ 有 $O(J_0)$ 个，$l$ 有 $O(U/J_0)$ 个。每个 $b_0,l,k$ 有至多 $l$ 个允许的单位分子。这是因为 $k\ne0$ 时 $(b_0,q_*)=1$，(11.5) 指定一个模 $q_*$ 的余类，$k=0$ 时 $q_*=1$。因此未归一化的零频系数至多为

$$
 \ll_{\rm s}H_* U^2/J_0 .
$$

将 $1/K$ 和 $BT/(q_1s)$ 计入后，零频种子的振幅上界 $M_0$ 满足

$$
 M_0\ll_{\rm s} \frac{B}{HsK}\frac{H_*U^2}{J_0},
 \qquad
 M_0\frac{\sqrt K}{\sqrt{D_1}}\ll_{\rm s} UB .
 \tag{13.1}
$$

第二式利用 $H_*\le H$ 以及
$U/(J_0\sqrt K s)=1/\sqrt{P_0 B}\le 2$，后者由 (11.6) 得到。这条估计对两种 $k$ 都成立。

左侧满足 (9.5) 后说明的前窗条件，各频率的振幅上界之和为 $\ll_{\rm s}\mathfrak m/r$，插入除数函数也只增加缓增量。以右窗尺度 $\sqrt K$ 在 (9.5) 中代入 (13.1)，得到这部分配对
$\ll_{\rm s}\mathfrak m UB/S$。再乘 $I(S)/I(q)\le S/q$，就有每一对 $(q_1,q_2)$ 上的上界 $\ll_{\rm s}\mathfrak m UB/Q$。固定一对后，$a,b,c$ 只有除数个选择，$J_0$ 只有对数个选择。全部求和得到 $\ll_{\rm s}\mathfrak m UB$。

### 13.2 非零频率的两种权

以下只取 $i\ne0$。在 $k\ne0$ 的部分，对 (9.2) 的每个 $h\mid D_1$，令

$$
 T'=S/h,\qquad
 \lambda=\frac{I(S)}{I(q)}\frac{I(T')}{I(S)}
              =\frac1{I(abh)}\le\frac1{abh}.
$$

在 $k=0$ 部分直接用 $S$ 级的全折叠 Cauchy 不等式，记 $h=1$，$\lambda=I(S)/I(q)$。下文 $\mathcal R$ 分别表示
$B_{T'}^\circ(g_{q_2},g_{q_2})/(abh)$
与
$B_S(g_{q_2},g_{q_2})/(ab)$，$g_{q_2}$ 取第 12 节中已含 (11.12) 归一化的右种子。因此右侧带 $\lambda$ 的能量至多为 $\mathcal R$。

定义

$$
 L_q=B_q^\circ(F_q,F_q)+\mathfrak e,\qquad
 O_q=\mathfrak m^2\sqrt Y/Q,\qquad
 \chi_{a,b,h}=\mathbf1_{\{(a,b,h)\ne(1,1,1)\}} .
$$

当 $a=b=h=1$ 时，由 (9.3) 的第一式以及初现分量受全折叠控制，可直接保留 $B_q^\circ(F_q,F_q)$。对于其余项，由 (9.3) 和 (9.6)，左侧带 $\lambda$ 的能量至多为

$$
 \ll_{\rm s}\frac{1}{abh\sqrt h}
     \left(\mathfrak e+\mathfrak m^2\frac{\sqrt Y}{T'}\right)
 \le \frac{\mathfrak e}{bh}+\frac{O_q}{\sqrt h}
 \quad\text{（忽略缓增因子）}.
$$

这里 $T'=q/(abh)$。若 $k=0$，由 (9.3) 的第一式再用 $B_S^\circ(F_q,F_q)\le B_S(F_q,F_q)$ 即给出相同的结论。用 Cauchy 不等式，整个配对项的模因此至多为缓增量乘

$$
 \sqrt{L_q}\sqrt{\frac{\mathcal R}{bh}}+
 \sqrt{O_q}\sqrt{\frac{\chi_{a,b,h}\mathcal R}{\sqrt h}} .
 \tag{13.2}
$$

这个分配把降级产生的 $\sqrt h$ 放在需要它的交叉项中，并且在未降级项保留平均界。若将三元组全为一的情形也计入第二项，就不能使用下文的 $1/\rho$ 节省。

### 13.3 逐级求和

由 (9.7) 及 $\#\mathcal Q\le4Q$，

$$
 \sum_{\mathcal Q}L_q\ll_{\rm s} Q\mathfrak e(1+Y/Q^2),
 \qquad
 \sum_{\mathcal Q}O_q\ll_{\rm s} Q\mathfrak m^2\sqrt Y/Q .
 \tag{13.3}
$$

固定原来的一对时，(13.2) 的左因子因不同 $a,b,c,h$ 被重复的次数至多是除数函数的固定次幂。因此把 (13.3) 的求和扩到这些参数也成立。

右因子用另一顺序求和。固定 $q_1$、$a\mid q_1$ 及正整数 $b,c,h$，写

$$
 w=\frac{q_2}{bch},\qquad d'=(q_1/a)c,\qquad
 I=\frac{V}{E_2 b c h}.
$$

$w\in[I,2I]$，且 $T'=d'w$。每个 $w$ 至多给出一个 $q_2$。第 12 节给出的级平均及 $\gamma$ 的两条界说明，$k\ne0$ 时，

$$
 \begin{aligned}
 \sum_w\frac{\mathcal R}{bh}
   &\ll_{\rm s} N I(1+G),\\
 \sum_w\frac{\chi_{a,b,h}\mathcal R}{\sqrt h}
   &\ll_{\rm s} N I(1/\rho+G\sqrt V).
 \end{aligned}
 \tag{13.4}
$$

其中第二式只对 $ah\ge\rho$ 的部分有贡献。沿用 $b\le a$，这一条件在 $\chi_{a,b,h}=1$ 时自动成立。对 $b,c,h$ 求和，$I$ 中的 $1/(bch)$ 给出三个调和和，余下的因子为 $V/E_2$。$q_1$ 至多有 $2V/E_1$ 个选择，$a$ 是其除数。因此总费用只比右边将 $I$ 换成 $Q$ 多一个缓增量。

$k=0$ 时按原级对求和，使用第 12 节的单级界。此时 $h=1$，相应权不超过 $1/a+G$，且 $a,b,c$ 都从原级的除数中选。若 $\chi_{a,b,1}=1$ 则 $a\ge\rho$，也得到 (13.4) 求和后的两种界。

对 (13.2) 的两项分别作 Cauchy 不等式，将 (13.3) 与 (13.4) 的总和配对，得到

$$
 \begin{aligned}
 &\ll_{\rm s} Q\sqrt N\left[
 \sqrt{\mathfrak e(1+Y/Q^2)(1+G)}
 +\mathfrak m\sqrt{\frac{\sqrt Y}{Q}(1/\rho+G\sqrt V)}
                          \right]\\
 &\le Q\sqrt N\big(\sqrt{\mathfrak e\mathcal L}
                  +\mathfrak m\sqrt{\mathcal O}\big)
 \quad\text{（同样允许缓增因子）}.
 \end{aligned}
$$

这里两种方向、两个坐标片、$J_0$ 的二进分组及所有插值项都只需缓增代价。加上第 10.5 节的单轴情形、第 10.1 节的原点和第 13.1 节的新零频项，就是 (7.5) 的各个主项。

### 13.4 截断误差与参数的统一

最后核对前述逼近没有破坏一致性。第 10 节先在固定阶数上界内选取趋于无穷的较低阶数，进行三变量插值。随后按第 11.6 节的顺序，先定第一次差分的阶数及 $W_1$，再为 (11.7) 后的七变量函数选阶、插值并选 $W_2$。所有代价只用到给定的 $X,A,k$ 序列。它们不需要事先知道某个 $(q_1,q_2)$，也不需要对 $\rho$ 取上界。

为说明负幂误差的余量，(11.1)–(11.3) 的第一次截断在化回基本条带后可取振幅误差 $\le X^{-1700}$，(11.8)–(11.10) 的第二次截断在每个坐标片合并中心后也可取这一界。确实，第一次的截断界在合并前用 $X^{-1800}$，其余系数和项数由 $O(X^6)$ 的界吸收。第一次截行时固定 $m$ 只须计 $O(B)$ 个 $n$，局部化时只须计 $q_1$ 个 $k$，且 $T/q_1\le1$、$1/s\le4$。第二次对单个中心先达到 $X^{-1800}$，再计入 $k,b_0,l,d'$ 和归一化因子。每个 $k,m$ 的中心只有 $m$ 个，故一对级上共有 $O(q_1U^2)$ 个中心，外因子 $B/(Hs)\le4X^2$。各变量均受 $X$ 的固定低次幂控制，$K$ 及其倒数不超过 $X^{10}$，总损失小于 $X^{100}$。

在配对中，这类支集有界的误差可以直接作绝对估计。具体地，条带上由 $v_1=\xi v_2$ 和 $w_1=\xi w_2-\Delta/v_2$ 控制顶行，故种子及剪切后种子的四个坐标均受固定幂控制。相交的两紧支集上，若 $y=\gamma x$，则 $\gamma=y x^{-1}$，分母 $\Delta\ge1$，所以整数矩阵的个数也有固定幂上界。设 $E'$ 为第二次误差，用 (9.1) 和剪切不变性将换尖点移回，得到

$$
 B_S(R_\epsilon u,E')
 =B_S^\circ\!\left(F_q,(R_{-\epsilon}E')\circ W_{D_1}^{-1}\right).
$$

在 (11.4) 中取分子及逆元的代表在 $[0,n_*)$ 内。因 $n_*\le4X^2$、$D_1\le4X^2$，矩阵各项小于 $X^5$。由 $A_0\le X$、$K^{\pm1/2}\le X^5$ 和条带坐标式，$E'$ 支集的四个坐标绝对值都小于 $X^7$，剪切和换尖点移回后小于 $X^{13}$。第一轮误差也满足后一界。左窗四个坐标绝对值小于 $X^5$，振幅至多 $X\mathfrak m$。相交的 $\gamma=yx^{-1}$ 各项绝对值小于 $X^{19}$，故至多有 $X^{80}$ 个。再用左窗体积小于 $X^{24}$ 以及 $|C_{1,S}|\le\tau(S)\le X^3$，费用至多为 $X^{120}\mathfrak m X^{-1700}<\mathfrak m U/S$。乘回 $I(S)/I(q)$ 后按级求和，仍可并入 $\ll_{\rm s}\mathfrak m U$。

由此可将所有缓增代价、除数界、对数因子和 $W_1$ 一并取上界为某个缓增量 $Z$。提高 $Z$ 只会缩小允许的素因子范围，以上证明仍然适用。定理 7.1 得证。$\square$

### 13.5 回到相邻二元哥德巴赫例外

依次代入各结论。定理 7.1 和第 7.4、7.5 节给出引理 6.1。第 6 节据此证明 (LT)。将它与第 4 节的严格积分证书及 (2.9) 合用，第 5 节得到定义 2.1 的普通列。现在若有任意大的整数 $X$ 使 $|A_X|^9>X$，就可以选到超过第 3 节所有固定阈值的一个 $X$。相应反射路径给出的下界和逐项替换给出的上界在 (3.17) 矛盾。因而这样的 $X$ 只有有限多个。取超过它们的整数 $T$ 即有

$$
 \boxed{\displaystyle
 \forall X\in\mathbb N,\quad X\ge T\ \Longrightarrow\
 \left|\{m\in[X,2X)\cap 2\mathbb N:B(m)\ \land\ B(m+2)\}\right|^9
 \le X .}
$$

这就是定理 1。$\blacksquare$

论证通过充分大阈值、严格积分余量和有限逼近的存在性得到 $T$，没有给出它的数值。结论容许稀疏的相邻例外，不能由此推出所有偶数都可表示为两个素数之和。

<a id="app-a"></a>

## 附录 A　如何核对这份证明

### A.1 形式化入口

对应研究台为 `goldbach`，题号为 `L-goldbach-linnik-adjacent-binary-exception-count`。本文按本仓库中 [Lean 入口](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount.lean) 及其[同名模块目录](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/) 编写。正文重新安排了证明顺序，并把许多带显式常数的估计写成一致的上界。Lean 核验的对象是这些源文件，纸面文字由此另行整理。

入口直接声明 `Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount`。下表从结论往前列出主要依赖，省略共同的 `AdjacentPair` 前缀。

| 纸面位置 | Lean 结论 | 作用 |
|---|---|---|
| 第 1、3 节 | [`Walk.transfer`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/BatchWalkLabels.lean) | 用普通列排除超出九次根界的例外集 |
| 第 2、5 节 | [`Ord.ordinary_of_twist`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/OrdClose.lean) | 由扭曲素数和、长列平移和积分证书构造普通列 |
| 第 4 节 | [`Shares.witness`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesFinal.lean) | 获得有限列族及统一严格余量 |
| 第 6 节 | [`Long.translation_of_geometric`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/BatchWalkPayoff.lean) | 从模数平均推出 (LT) |
| 第 7 节 | [`Long.geometric_of_saving`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/BatchWalkKlBudget.lean) | 从分块估计得到模数平均的幂次节省 |
| 第 8 至 13 节 | [`Projective.Stage.saving`](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/BatchOrbitAssemblyCount.lean) | 证明分块估计 (7.5) |

入口的实质证明如下。此处保留原模块名，便于对照。

```lean
  obtain ⟨K, hK, hT⟩ := Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
  have geometry := AdjacentPair.Long.geometric_of_saving AdjacentPair.Projective.Stage.saving
  have translation := AdjacentPair.Long.translation_of_geometric geometry
  exact AdjacentPair.Walk.transfer
    (AdjacentPair.Ord.ordinary_of_twist hK hT translation AdjacentPair.Shares.witness)
```

入口同时给出了 `transfer` 所需的全部前提。核对时应一起看定理的完整类型和 [`#print axioms` 记录](AuditPackage.txt)。如果一个结论把尚待证明的引理列为参数，仅查看公理表无法发现这一点。这里的最终类型只有第 1 节的自然数命题。入口和七个关键结论的本地公理记录都只含 `propext`、`Classical.choice`、`Quot.sound`。

对应的 Lean 版本为 `4.36.0`，Mathlib 版本为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。相邻例外部分共 120 个 Lean 文件。上游基线为 `fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da`。源码校验值见 [proof-lock.json](../proof-lock.json)。

### A.2 计算部分的核验入口

第 4 节已经给出积分上界的算法。较大的整数表仍保留在 Lean 文件中。手工复核可以从相应根结点向下追溯，再按第 4.9 节的整数规则自底向上求和。

| 对象 | 数据和检查入口 |
|---|---|
| 三因子 | [27 个三角形及其测试](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesThreeData.lean) |
| 四因子 | [四因子覆盖树](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesData4.lean) |
| 五因子 | [字典](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesDictionaries5.lean)、[判别程序](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesProgram5.lean)、[末块与根结点](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesData5A18.lean) |
| 六至八因子 | [字典](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesDictionaries6.lean)、[判别程序](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesProgram6.lean)、[末块与根结点](../lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/SharesData6A8.lean) |

大规模有限计算只用于控制构造筛权时的积分。它没有枚举直到某个上限的偶数来推断渐近结论。第 4.10 节从端点严格余量推得可用的有限列族，第 5 节才把这一连续估计用于整数计数。

### A.3 引用的定理及来源

本文未重新证明外部模块中的全部分析数论结果。以下列出本证明包在 Mathlib 以外直接导入的社区模块。外部定理的证明及其传递依赖，尤其是 (2.9) 使用的解析输入，属于完整核验链。

- [`FrontierTwistedMangoldtPrefix`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/EmberEdisonNumberTheory/FrontierTwistedMangoldtPrefix.lean) 给出 (2.9) 中对模数、特征和实高度一致的 `TwistBound`。该模块的依赖链使用仓库收录的 GRH 形式化工程。本文直接引用其已形式化的估计，不另作 GRH 的纸面证明。
- [`DoubleSieveBoxDyadic`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/EmberEdisonNumberTheory/FrontierPrimeProductVariance/Goldbach/DoubleSieveBoxDyadic.lean) 提供第 5 节有关乘积盒和方差的基础结果。
- [`MertensClassical`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean) 和 [`MertensCore`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/Goldbach/ChenProgressionsNThirtieth/MertensCore.lean) 提供素数乘积及筛估计所用结果。
- [`KloostermanGeneralWeilBound`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da/lean/Conjectures/SieveParity/KloostermanGeneralWeilBound.lean) 提供 (6.12) 所用的完整 Kloosterman 和界。具体接入见 `BatchOrbitOrthogonal.lean` 的 `kl_weil`。

第 5 节若干工具的 Lean 实现按源码中的署名改写自 Michał Wroński 的 [HG-1169-Full，finite1169](https://doi.org/10.5281/zenodo.25476577)，原作与 ChatGPT（Codex，OpenAI）协作完成，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。涉及 Mellin 估计、单位群 Parseval、乘积盒、变差、Gram 矩阵和 Fejér 核。这里调整了因子个数、粗数阈值、切集及整数平移等条件。

部分方差重排、区间计数和除数估计的实现改写自 [Goldbach Frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier)，其中包括 Andrew D. Droll 及合作者的工作。原作者版权年份为 2026，采用 [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0)，见[上游署名说明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE)。各处改写范围及版本记录保留在对应的 Lean 源文件头部。
